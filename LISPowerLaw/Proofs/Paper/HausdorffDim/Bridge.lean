module

public import LISPowerLaw.Proofs.Paper.HausdorffDim.UnitPath

/-! Conditioning on both signs of the independent terminal Gaussian. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.HausdorffDim

open LISPowerLaw MeasureTheory ProbabilityTheory Filter Topology Set
open scoped unitInterval ENNReal NNReal

noncomputable section

open BridgeLaw Regularity

def drift (f : C(I, ℝ)) (z : ℝ) : C(I, ℝ) :=
  f + z • (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ))

theorem drift_apply (f : C(I, ℝ)) (z : ℝ) (t : I) :
    drift f z t = f t + z * (t : ℝ) := rfl

theorem measurable_drift : Measurable (fun p : C(I, ℝ) × ℝ => drift p.1 p.2) := by
  unfold drift
  fun_prop

/-- Adding a positive slope preserves right minima and a negative slope
preserves left minima. -/
theorem exceptional_subset_drift (f : C(I, ℝ)) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0) :
    exceptional f ⊆ exceptional (drift f a) ∪ exceptional (drift f b) := by
  intro t ht
  by_contra h
  have h₁ : IsRegularPoint (drift f a) t := not_not.mp fun hn => h (Or.inl hn)
  have h₂ : IsRegularPoint (drift f b) t := not_not.mp fun hn => h (Or.inr hn)
  apply ht
  intro ε hε
  obtain ⟨x, hx, hxt, hfx⟩ := (h₂ ε hε).1
  obtain ⟨y, hy, hty, hfy⟩ := (h₁ ε hε).2
  rw [drift_apply, drift_apply] at hfx hfy
  have hxl := mul_le_mul_of_nonpos_left (show (x : ℝ) ≤ t from hxt.le) hb
  have hyr := mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ y from hy.le) ha
  exact ⟨⟨x,hx,hxt,by linarith⟩, ⟨y,hy,hty,by linarith⟩⟩

theorem holder_of_drift {f : C(I, ℝ)} {z : ℝ} {C r : ℝ≥0} (hr : (r : ℝ) ≤ 1)
    (hf : HolderWith C r (drift f z)) :
    ∃ D, HolderWith D r f := by
  refine ⟨_, holder_of_dist (C := (C : ℝ) + |z|) ?_⟩
  intro x y
  by_cases h : x = y
  · subst y
    rw [dist_self, dist_self]
    positivity
  have hd : dist x y ≤ 1 := by
    change |(x : ℝ) - y| ≤ 1
    rw [abs_sub_le_iff]
    constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
  have hp : dist x y ≤ dist x y ^ (r : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr h) hd hr
  have he : f x - f y = (drift f z x - drift f z y) - z * ((x : ℝ) - y) := by
    rw [drift_apply, drift_apply]
    ring
  rw [Real.dist_eq, he, add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · simpa only [Real.dist_eq] using hf.dist_le x y
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)

theorem ae_bridge_estimate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hc : ∀ ω, Continuous fun t => W t ω) {r : ℝ≥0} (hr : 0 < r) (hr' : (r : ℝ) < 1/2) :
    ∀ᵐ f : C(I, ℝ) ∂P.map (bridgePath W hc),
      dimH (exceptional f) ≤ ENNReal.ofNNReal (1 - r) ∧ ∃ C, HolderWith C r f := by
  let μ := P.map (bridgePath W hc)
  let ν := gaussianReal 0 1
  let F := fun p : C(I, ℝ) × ℝ => drift p.1 p.2
  have hpair := hasLaw_bridgePath_terminal_pair hW hc
  have heq : (μ.prod ν).map F = P.map (brownianUnitPath W hc) := by
    change ((P.map (bridgePath W hc)).prod (gaussianReal 0 1)).map F = _
    rw [← hpair.map_eq, AEMeasurable.map_map_of_aemeasurable
      measurable_drift.aemeasurable hpair.aemeasurable]
    exact congrArg (fun g : Ω → C(I, ℝ) => P.map g)
      (funext fun ω => (brownianUnitPath_eq_bridge_add_terminal hc ω).symm)
  have hgood : ∀ᵐ g : C(I, ℝ) ∂(μ.prod ν).map F,
      dimH (exceptional g) ≤ ENNReal.ofNNReal (1 - r) ∧ ∃ C, HolderWith C r g := by
    rw [heq]
    exact (ae_dimH_unit hW hc hr hr').and ((ae_map_iff (unit_meas hW hc)
      (measurableSet_holder r)).mpr (ae_holder_unit hW hc hr hr'))
  have hprod := ae_of_ae_map measurable_drift.aemeasurable hgood
  filter_upwards [Measure.ae_ae_of_ae_prod hprod] with f hf
  have hvol := (gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)).ae_le hf
  obtain ⟨a,ha,had,haC⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioo (0 : ℝ) 1) ≠ 0 by norm_num [Real.volume_Ioo]) (ae_restrict_of_ae hvol)
  obtain ⟨b,hb,hbd,-⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioo (-1 : ℝ) 0) ≠ 0 by norm_num [Real.volume_Ioo]) (ae_restrict_of_ae hvol)
  obtain ⟨C,hC⟩ := haC
  refine ⟨(dimH_mono (exceptional_subset_drift f ha.1.le hb.2.le)).trans ?_,
    holder_of_drift (z := a) (by linarith : (r : ℝ) ≤ 1) hC⟩
  rw [dimH_union]
  exact max_le had hbd

end

end LISPowerLaw.Proofs.Paper.HausdorffDim

end
