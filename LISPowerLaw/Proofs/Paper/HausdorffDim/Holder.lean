module

public import Mathlib
public import LISPowerLaw.Proofs.Brownian.KCGoodSet
public import LISPowerLaw.Proofs.Brownian.KCChaining
public import LISPowerLaw.Proofs.BridgeLaw.BrownianMaxProduct

/-! Hölder estimates for the continuous Brownian unit path. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.HausdorffDim

open LISPowerLaw MeasureTheory ProbabilityTheory Filter Topology Set
open scoped unitInterval ENNReal NNReal

noncomputable section

open Brownian BridgeLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ}

theorem gaussian_moment_scale (v : ℝ≥0) (p : ℝ) (hp : 0 < p) :
    (∫⁻ x, ‖x‖ₑ ^ p ∂gaussianReal 0 v) =
    (∫⁻ x, ‖x‖ₑ ^ p ∂gaussianReal 0 1) * (v : ℝ≥0∞) ^ (p / 2) := by
  have he : (gaussianReal 0 1).map (Real.sqrt v * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt v.coe_nonneg)
  have hm : Measurable (fun x : ℝ => ‖x‖ₑ ^ p) := by fun_prop
  conv_lhs => rw [← he, lintegral_map hm (by fun_prop)]
  have hroot : ‖Real.sqrt v‖ₑ ^ p = (v : ℝ≥0∞) ^ (p / 2) := by
    rw [Real.eNorm_eq_ofReal (by positivity), Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg v.coe_nonneg (by norm_num), ENNReal.ofReal_coe_nnreal,
      ← ENNReal.rpow_mul]
    congr 1
    ring
  simp_rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le, hroot]
  rw [lintegral_const_mul _ hm, mul_comm]

theorem kolmogorov_all_moments (hW : IsPreBrownianReal W P) (hm : ∀ t, Measurable (W t))
    {p : ℝ≥0} (hp : 0 < p) :
    ∃ M : ℝ≥0, IsKolmogorovProcess W P p ((p : ℝ) / 2) M := by
  let m := ∫⁻ x, ‖x‖ₑ ^ (p : ℝ) ∂gaussianReal 0 1
  have hfin : m < ∞ := by
    simpa [m] using lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
      (by positivity : (p : ℝ≥0∞) ≠ 0) ENNReal.coe_ne_top
      (memLp_id_gaussianReal (μ := 0) (v := 1) p).eLpNorm_lt_top
  refine ⟨m.toNNReal, IsKolmogorovProcess.mk_of_secondCountableTopology hm
    (fun s t => ?_) (by positivity) (by positivity)⟩
  let v := nnDist (s : ℝ) (t : ℝ)
  have h := hW.hasLaw_sub s t
  have hi : (∫⁻ ω, edist (W s ω) (W t ω) ^ (p : ℝ) ∂P) =
      ∫⁻ x, ‖x‖ₑ ^ (p : ℝ) ∂gaussianReal 0 v := by
    have he : P.map (W s - W t) = gaussianReal 0 v := h.map_eq
    rw [← he, lintegral_map' (by fun_prop) h.aemeasurable]
    simp [eDist_eq_eNorm_sub]
  rw [hi, gaussian_moment_scale v _ (by positivity), ENNReal.coe_toNNReal hfin.ne,
    eDist_nnDist]
  exact le_rfl

theorem ae_increment_control (hW : IsBrownianReal W P) {r : ℝ≥0} (hr : (r : ℝ) < 1/2) :
    ∀ᵐ ω ∂P, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k < 1 * 2 ^ n,
      dist (W (dyadicPoint n (k+1)) ω) (W (dyadicPoint n k) ω) ≤
        dyadicIncrementThreshold r n := by
  let X := fun t => (hW.aemeasurable t).mk (W t)
  have hX (t) : W t =ᵐ[P] X t := (hW.aemeasurable t).ae_eq_mk
  let p : ℝ≥0 := ⟨2 / (1/2 - (r : ℝ)), by have := sub_pos.mpr hr; positivity⟩
  have hp : 0 < (p : ℝ) := div_pos (by norm_num) (sub_pos.mpr hr)
  have hpr : (r : ℝ) < ((p : ℝ)/2 - 1) / p := by
    rw [lt_div_iff₀ hp]
    have h : (p : ℝ) * (1/2 - r) = 2 := div_mul_cancel₀ _ (sub_pos.mpr hr).ne'
    linarith
  obtain ⟨M,hK⟩ := kolmogorov_all_moments (hW.toIsPreBrownianReal.congr hX)
    (fun t => (hW.aemeasurable t).measurable_mk) (show 0 < p from hp)
  have he : ∀ᵐ ω ∂P, ∀ n k : ℕ, W (dyadicPoint n k) ω = X (dyadicPoint n k) ω :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => hX _
  filter_upwards [ae_mem_goodSet_of_kolmogorov_bounds hK r hpr, he] with ω hω h
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((mem_goodHorizonSet_iff_eventually_not_bad X 1 r ω).mp
    (mem_iInter.mp hω 1))
  refine ⟨m, fun n hn k hk => ?_⟩
  rw [h, h]
  exact le_of_not_ge fun hge => hm n hn (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, hge⟩)


def chainConstant (r : ℝ) : ℝ :=
  1 + 2 * ∑' j : ℕ, dyadicIncrementThreshold r (1+j)

theorem threshold_tail (r : ℝ) (m : ℕ) :
    (∑' j : ℕ, dyadicIncrementThreshold r (m+1+j)) =
      dyadicIncrementThreshold r m * ∑' j : ℕ, dyadicIncrementThreshold r (1+j) := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  unfold dyadicIncrementThreshold
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  push_cast
  ring_nf

theorem chained_mesh {f : ℝ≥0 → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 < r)
    {n₀ m : ℕ} (hinc : ∀ n ≥ n₀, ∀ k < 1 * 2 ^ n,
      dist (f (dyadicPoint n (k+1))) (f (dyadicPoint n k)) ≤ dyadicIncrementThreshold r n)
    (hm : n₀ ≤ m) (x y : Icc (0 : ℝ≥0) (↑(1 : ℕ)))
    (hd : dist x y < 1 / (2 : ℝ)^m) :
    dist (f x) (f y) ≤ chainConstant r * (1 / (2 : ℝ)^m) ^ r := by
  obtain ⟨a, -, ha⟩ := exists_dyadicHorizonGrid_seq_tendsto 1 x
  obtain ⟨b, -, hb⟩ := exists_dyadicHorizonGrid_seq_tendsto 1 y
  have hc : Continuous (fun u : Icc (0 : ℝ≥0) (↑(1 : ℕ)) => f u) :=
    hf.comp continuous_subtypeVal
  apply le_of_tendsto ((hc.continuousAt.tendsto.comp ha).dist
    (hc.continuousAt.tendsto.comp hb))
  filter_upwards [(ha.dist hb).eventually (gt_mem_nhds hd)] with i hi
  have hmid := dist_f_dyadicFloorPoint_pair_le hinc hm
    (a i).1.2.2 (b i).1.2.2 (by
      change dist ((a i).1.1) ((b i).1.1) < 1 / (2 : ℝ)^m at hi
      exact_mod_cast hi)
  have h₁ := dist_f_dyadicFloorPoint_le_tail hr hinc hm (a i)
  have h₂ := dist_f_dyadicFloorPoint_le_tail hr hinc hm (b i)
  rw [threshold_tail, dist_comm] at h₁
  rw [threshold_tail] at h₂
  have he : (1 / (2 : ℝ)^m) ^ r = dyadicIncrementThreshold r m := by
    rw [real_dyadic_mesh, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      dyadicIncrementThreshold]
    ring_nf
  rw [he, chainConstant]
  refine (dist_triangle4 _ (f (dyadicFloorPoint (a i).1 m))
    (f (dyadicFloorPoint (b i).1 m)) _).trans ?_
  exact (add_le_add (add_le_add h₁ hmid) h₂).trans (by ring_nf; exact le_rfl)

theorem holder_of_dist {f : I → ℝ} {r : ℝ≥0} {C : ℝ}
    (h : ∀ x y : I, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) :
    HolderWith C.toNNReal r f := by
  intro x y
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((h x y).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (by positivity)))

theorem holder_of_mesh (f : C(I, ℝ)) {r : ℝ≥0} {K : ℝ} (hK : 0 ≤ K)
    {n₀ : ℕ} (h : ∀ m ≥ n₀, ∀ x y : I, dist x y < 1 / (2 : ℝ)^m →
      dist (f x) (f y) ≤ K * (1 / (2 : ℝ)^m) ^ (r : ℝ)) :
    ∃ C, HolderWith C r f := by
  let δ := (1/2 : ℝ)^n₀ / 2
  let D := Metric.diam (range f)
  refine ⟨_, holder_of_dist (C := max (D / δ ^ (r : ℝ)) (K * 4 ^ (r : ℝ))) ?_⟩
  intro x y
  by_cases he : x = y
  · subst y
    simp only [dist_self]
    exact mul_nonneg (le_max_of_le_right (by positivity)) (by positivity)
  have hd := dist_pos.mpr he
  by_cases hδ : δ ≤ dist x y
  · have hbound := Metric.dist_le_diam_of_mem (isCompact_range f.continuous).isBounded
      (mem_range_self x) (mem_range_self y)
    refine hbound.trans ?_
    calc
      D = D / δ ^ (r : ℝ) * δ ^ (r : ℝ) := by
        dsimp [δ]
        field_simp
      _ ≤ _ := by
        have : 0 ≤ D := Metric.diam_nonneg
        have : 0 < δ := by unfold δ; positivity
        gcongr
        exact le_max_left _ _
  have hsmall : 2 * dist x y ≤ (1/2 : ℝ)^n₀ := by unfold δ at hδ; linarith
  obtain ⟨m, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one (by positivity : 0 < 2 * dist x y)
    (hsmall.trans (pow_le_one₀ (by norm_num) (by norm_num))) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num)
  have hm : n₀ ≤ m := by
    by_contra! hh
    exact hlo.not_ge (hsmall.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hh))
  rw [pow_succ] at hlo
  have hu : 1 / (2 : ℝ)^m ≤ 4 * dist x y := by
    rw [← one_pow m, ← div_pow]
    linarith
  have hv : dist x y < 1 / (2 : ℝ)^m := by
    simpa [one_div] using (show dist x y < (1/2 : ℝ)^m by linarith)
  calc
    _ ≤ _ := h m hm x y hv
    _ ≤ K * (4 * dist x y) ^ (r : ℝ) := by gcongr
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num) dist_nonneg, ← mul_assoc]
      gcongr
      exact le_max_right _ _

theorem ae_holder_unit (hW : IsBrownianReal W P)
    (hc : ∀ ω, Continuous fun t => W t ω) {r : ℝ≥0} (hr : 0 < r)
    (hr' : (r : ℝ) < 1/2) :
    ∀ᵐ ω ∂P, ∃ C, HolderWith C r (brownianUnitPath W hc ω) := by
  filter_upwards [ae_increment_control hW hr'] with ω hω
  obtain ⟨n₀,hinc⟩ := hω
  have hk : 0 ≤ chainConstant r := by
    have hsum : 0 ≤ ∑' j : ℕ, dyadicIncrementThreshold r (1+j) :=
      tsum_nonneg fun j => by unfold dyadicIncrementThreshold; positivity
    unfold chainConstant
    positivity
  apply holder_of_mesh _ hk (n₀ := n₀)
  intro m hm x y hd
  let u : I → Icc (0 : ℝ≥0) (↑(1 : ℕ)) := fun t => ⟨(t : ℝ).toNNReal, bot_le,
    by simpa using Real.toNNReal_le_toNNReal t.2.2⟩
  apply chained_mesh (hc ω) (show 0 < (r : ℝ) from hr) hinc hm (u x) (u y)
  change dist (x : ℝ).toNNReal (y : ℝ).toNNReal < _
  rwa [NNReal.dist_eq, Real.coe_toNNReal _ x.2.1, Real.coe_toNNReal _ y.2.1]

theorem measurableSet_holder (r : ℝ≥0) :
    MeasurableSet {f : C(I, ℝ) | ∃ C, HolderWith C r f} := by
  have he : {f : C(I, ℝ) | ∃ C, HolderWith C r f} =
      ⋃ n : ℕ, ⋂ x : I, ⋂ y : I, {f : C(I, ℝ) |
        edist (f x) (f y) ≤ (n : ℝ≥0∞) * edist x y ^ (r : ℝ)} := by
    ext f
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨C,h⟩
      obtain ⟨n,hn⟩ := exists_nat_gt C
      exact ⟨n, fun x y => (h x y).trans (mul_le_mul_left (by exact_mod_cast hn.le) _)⟩
    · rintro ⟨n,h⟩
      exact ⟨n, by simpa [HolderWith] using h⟩
  rw [he]
  exact MeasurableSet.iUnion fun n => (isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_le ((continuous_eval_const x).edist (continuous_eval_const y))
      continuous_const).measurableSet

end

end LISPowerLaw.Proofs.Paper.HausdorffDim

end
