module

public import LISPowerLaw.Proofs.Paper.Lemma25Exact.Sampling
public import LISPowerLaw.Proofs.Renewal.Blackwell

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Lemma25Exact

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
  LISPowerLaw.Proofs.Lemma25
open scoped unitInterval ENNReal NNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {η : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))} {d : ℝ≥0}
  {a b x k : ℝ}

open Set Renewal

/-- Convert a locally finite potential into a probability by exponential weighting. -/
theorem lap_unique {U V : Measure ℝ}
    (hu : ∀ᵐ z ∂U, 0 ≤ z) (hv : ∀ᵐ z ∂V, 0 ≤ z)
    {c : ℝ} (hc : 0 < c) (hm : lap U 1 = ENNReal.ofReal (1/c))
    (he : ∀ q : ℝ, 0 < q → lap U q = lap V q) : U = V := by
  let f := fun z : ℝ => ENNReal.ofReal c * ENNReal.ofReal (Real.exp (-1*z))
  have hf : Measurable f := by unfold f; fun_prop
  have h0 (x) : f x ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr hc).ne'
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have ht (x) : f x ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hp (m : Measure ℝ) (h : lap m 1 = ENNReal.ofReal (1/c)) :
      IsProbabilityMeasure (m.withDensity f) := by
    constructor
    unfold f
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_const_mul _ (by fun_prop)]
    change ENNReal.ofReal c * lap m 1 = 1
    rw [h, ← ENNReal.ofReal_mul hc.le, mul_one_div, div_self hc.ne', ENNReal.ofReal_one]
  have := hp U hm
  have := hp V ((he 1 zero_lt_one).symm.trans hm)
  have hl (m : Measure ℝ) (q : ℝ) : lap (m.withDensity f) q =
      ENNReal.ofReal c * lap m (1+q) := by
    unfold lap
    rw [lintegral_withDensity_eq_lintegral_mul _ hf (by fun_prop),
      ← lintegral_const_mul _ (by fun_prop)]
    apply lintegral_congr
    intro y
    unfold f
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 3
    ring
  have hEq : U.withDensity f = V.withDensity f := by
    apply measure_eq_of_laplace_eq
    · apply withDensity_absolutelyContinuous _ _
      exact measure_eq_zero_iff_ae_notMem.mpr (hu.mono fun _ hx => not_lt.mpr hx)
    · apply withDensity_absolutelyContinuous _ _
      exact measure_eq_zero_iff_ae_notMem.mpr (hv.mono fun _ hx => not_lt.mpr hx)
    intro q hq
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.exp_nonneg _) (by fun_prop),
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.exp_nonneg _) (by fun_prop)]
    change (lap (U.withDensity f) q).toReal = (lap (V.withDensity f) q).toReal
    rw [hl, hl, he _ (by positivity)]
  have eq := congrArg (fun m : Measure ℝ => m.withDensity (fun z => (f z)⁻¹)) hEq
  simpa only [withDensity_inv_same hf (ae_of_all _ h0) (ae_of_all _ ht)] using eq

theorem renewal_lap [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (hn : ∀ i, 0 ≤ᵐ[P] X i)
    (hk : 0 < k) :
    lap (renewalMeasure P X) k = (1 - lap (P.map (X 0)) k)⁻¹ := by
  let Y := fun i ω => k * X i ω
  have hY (i) : Measurable (Y i) := measurable_const.mul (hm i)
  have hind' : iIndepFun Y P := hind.comp (fun _ x => k * x) (by intro i; fun_prop)
  have hid' (i) : IdentDistrib (Y i) (Y 0) P P :=
    (hid i).comp (measurable_const.mul measurable_id)
  have hi {g : Ω → ℝ} (hg : Measurable g) (hg' : 0 ≤ᵐ[P] g) :
      Integrable (fun ω => Real.exp (-k * g ω)) P := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [hg'] with ω hw
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) hw
  unfold lap renewalMeasure
  rw [lintegral_sum_measure, ← ENNReal.tsum_geometric]
  apply tsum_congr
  intro n
  rw [lintegral_map (by fun_prop) (measurable_renewalSum X hm n),
    lintegral_map (by fun_prop) (hm 0),
    ← ofReal_integral_eq_lintegral_ofReal (hi (measurable_renewalSum X hm n)
      (ae_nonneg_renewalSum P X hn n)) (ae_of_all _ fun _ => Real.exp_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (hi (hm 0) (hn 0)) (ae_of_all _ fun _ => Real.exp_nonneg _),
    ← ENNReal.ofReal_pow (integral_nonneg fun _ => Real.exp_nonneg _)]
  have he := integral_exp_neg_renewalSum_eq_pow P Y hY hind' hid' n
  have hs (ω) : renewalSum Y n ω = k * renewalSum X n ω := by
    simp only [renewalSum, Y, Finset.mul_sum]
  simp_rw [hs] at he
  simpa only [Y, neg_mul] using congrArg ENNReal.ofReal he

theorem renewal_nonneg [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) (hn : ∀ i, 0 ≤ᵐ[P] X i) :
    ∀ᵐ x ∂renewalMeasure P X, 0 ≤ x := by
  unfold renewalMeasure
  apply Measure.ae_sum_iff.mpr
  intro n
  exact (ae_map_iff (measurable_renewalSum X hm n).aemeasurable measurableSet_Ici).mpr
    (ae_nonneg_renewalSum P X hn n)

theorem potential_renewal [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (hn : ∀ i, 0 ≤ᵐ[P] X i)
    {U : Measure ℝ} (hU : ∀ᵐ x ∂U, 0 ≤ x) {φ : ℝ → ℝ}
    (hp : ∀ q, 0 < q → 0 < φ q)
    (hu : ∀ q, 0 < q → lap U q = ENNReal.ofReal (1 / φ q))
    (hf : ∀ q, 0 < q → lap (P.map (X 0)) q = ENNReal.ofReal (1 / (1 + φ q))) :
    Measure.dirac 0 + U = renewalMeasure P X := by
  have hsum (q : ℝ) (hq : 0 < q) :
      lap (Measure.dirac 0 + U) q = ENNReal.ofReal (1 + 1 / φ q) := by
    rw [ENNReal.ofReal_add zero_le_one (by have := hp q hq; positivity), ← hu q hq]
    simp [lap, lintegral_add_measure]
  have h₁ := hp 1 zero_lt_one
  refine lap_unique (ae_add_measure_iff.mpr ⟨by simp,hU⟩) (renewal_nonneg hm hn)
    (c := (1 + 1 / φ 1)⁻¹) (by positivity) (by simpa using hsum 1 zero_lt_one) ?_
  intro q hq
  have hq' := hp q hq
  rw [hsum q hq, renewal_lap hm hind hid hn hq, hf q hq]
  have hl : 0 < 1 - 1 / (1 + φ q) := sub_pos.mpr
    ((div_lt_one (by positivity : 0 < 1 + φ q)).mpr (by linarith))
  have hs : 1 - ENNReal.ofReal (1 / (1 + φ q)) = ENNReal.ofReal (1 - 1 / (1 + φ q)) := by
    rw [ENNReal.ofReal_sub 1 (by positivity : 0 ≤ 1 / (1 + φ q)), ENNReal.ofReal_one]
  rw [hs, ← ENNReal.ofReal_inv_of_pos hl]
  congr 1
  rw [← one_div (1 - 1 / (1 + φ q)), eq_div_iff hl.ne']
  field_simp
  ring

end

end LISPowerLaw.Proofs.Paper.Lemma25Exact

end

