module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Frozen.D181_IsAbsorbedPositiveSelfSimilarMarkov

/-! The draft's `example`s (dropped from the frozen split), each in its original context. -/

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

example : IsAbsorbedPositiveSelfSimilarMarkov
    (fun x => Measure.dirac (fun t => (NNReal.sqrt x - t) ^ 2)) (-(1 / 2 : ℝ)) := by
  classical
  let f := fun x t : ℝ≥0 => (NNReal.sqrt x - t) ^ 2
  have hf : Measurable f := Measurable.of_eval fun t =>
    ((NNReal.continuous_sqrt.sub continuous_const).pow 2).measurable
  have hQ := Measure.measurable_measure.mp (Measure.measurable_dirac.comp hf)
  have flow (x s t : ℝ≥0) : f x (s + t) = f (f x s) t := by
    simp only [f, NNReal.sqrt_sq, tsub_add_eq_tsub_tsub]
  refine ⟨fun _ => inferInstance, ?_, ?_, hQ, ?_, ?_⟩
  · intro x
    rw [ae_dirac_iff (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
    simp
  · intro x s t hst
    have hzero (u : ℝ≥0) : MeasurableSet {ω : ℝ≥0 → ℝ≥0 | ω u = 0} :=
      measurableSet_eq_fun (measurable_pi_apply u) measurable_const
    rw [ae_dirac_iff ((hzero s).imp (hzero t))]
    change f x s = 0 → f x t = 0
    intro hs
    rw [← add_tsub_cancel_of_le hst, flow, hs]
    simp [f]
  · intro x s t A hA B hB
    have hAm : MeasurableSet A := by
      obtain ⟨D, hD, rfl⟩ := hA
      exact hD.preimage (Measurable.of_eval fun u => measurable_pi_apply (u : ℝ≥0))
    have hBt (u : ℝ≥0) : MeasurableSet {ω : ℝ≥0 → ℝ≥0 | ω u ∈ B} := (measurable_pi_apply u) hB
    have hK : Measurable (fun ω : ℝ≥0 → ℝ≥0 => Measure.dirac (f (ω s)) {ω' | ω' t ∈ B}) :=
      (hQ _ (hBt t)).comp (measurable_pi_apply s)
    change Measure.dirac (f x) (A ∩ {ω | ω (s + t) ∈ B}) =
      ∫⁻ ω in A, Measure.dirac (f (ω s)) {ω' | ω' t ∈ B} ∂Measure.dirac (f x)
    rw [setLIntegral_dirac' hK hAm, Measure.dirac_apply' _ (hAm.inter (hBt (s + t))),
      Measure.dirac_apply' _ (hBt t)]
    by_cases hx : f x ∈ A <;> simp [Set.indicator, hx, flow]
  · intro x _ r hr
    have hm : Measurable (fun (ω : ℝ≥0 → ℝ≥0) s => r * ω (r ^ (-(1 / 2 : ℝ)) * s)) :=
      Measurable.of_eval fun _ => measurable_const.mul (measurable_pi_apply _)
    rw [Measure.map_dirac' hm]
    apply congrArg Measure.dirac
    funext s
    rw [NNReal.rpow_neg, ← NNReal.sqrt_eq_rpow, NNReal.sqrt_mul]
    conv_lhs => lhs; rw [← NNReal.sq_sqrt r]
    rw [← mul_pow, mul_tsub, mul_inv_cancel_left₀ (NNReal.sqrt_pos.mpr hr).ne']

-- SANITY. Scaling from one to four forces the two lifetimes 4^(-α) and 2 to coincide.

end LISPowerLaw

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

example (α : ℝ) (hα : α ≠ -(1 / 2 : ℝ)) : ¬ IsAbsorbedPositiveSelfSimilarMarkov
    (fun x => Measure.dirac (fun t => (NNReal.sqrt x - t) ^ 2)) α := by
  rintro ⟨_, _, _, _, _, scale⟩
  have h := scale 1 zero_lt_one (2 ^ 2) (by norm_num)
  have hm : Measurable (fun (ω : ℝ≥0 → ℝ≥0) s => 2 ^ 2 * ω ((2 ^ 2 : ℝ≥0) ^ α * s)) :=
    Measurable.of_eval fun _ => measurable_const.mul (measurable_pi_apply _)
  rw [Measure.map_dirac' hm, mul_one] at h
  have lifetime (t : ℝ≥0) : (2 ^ 2 : ℝ≥0) ^ (-α) ≤ t ↔ 2 ≤ t := by
    rw [NNReal.rpow_neg, inv_le_iff_one_le_mul₀' (NNReal.rpow_pos (by norm_num))]
    simpa [tsub_eq_zero_iff_le] using
      dirac_eq_dirac_iff_forall_mem_iff_mem.mp h {ω | ω t = 0}
        (measurableSet_eq_fun (measurable_pi_apply t) measurable_const)
  apply hα
  rw [← neg_eq_iff_eq_neg, ← NNReal.rpow_right_inj (x := (2 ^ 2 : ℝ≥0)) (by norm_num)
    (by norm_num), ← NNReal.sqrt_eq_rpow, NNReal.sqrt_sq]
  exact le_antisymm ((lifetime 2).mpr le_rfl) ((lifetime _).mp le_rfl)

end LISPowerLaw

