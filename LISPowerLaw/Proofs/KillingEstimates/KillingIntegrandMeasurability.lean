module

public import Mathlib

/-! Measurability of a killed power when its three scalar inputs are a.e. measurable. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace LISPowerLaw.Proofs.KillingEstimates

/-- A killed real power is a.e. measurable from a.e. measurable threshold, kill height,
and fragment length inputs, when the exponent is nonnegative. -/
theorem aemeasurable_killed_rpow_of_components
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H : Ω → ℝ) (K : Ω → EReal) (F : Ω → ℝ)
    (hH : AEMeasurable H P) (hK : AEMeasurable K P) (hF : AEMeasurable F P)
    (ζ : ℝ) (hζ : 0 ≤ ζ) :
    AEMeasurable (fun ω => if (H ω : EReal) < K ω then F ω ^ ζ else 0) P := by
  have hHit : AEMeasurable (fun ω => (H ω : EReal)) P :=
    continuous_coe_real_ereal.measurable.comp_aemeasurable hH
  let C : Ω → (EReal × EReal) × ℝ := fun ω => ((H ω, K ω), F ω)
  have hC : AEMeasurable C P := (hHit.prodMk hK).prodMk hF
  let G : (EReal × EReal) × ℝ → ℝ := fun z => if z.1.1 < z.1.2 then z.2 ^ ζ else 0
  have hG : Measurable G := by
    have hcond : MeasurableSet {z : (EReal × EReal) × ℝ | z.1.1 < z.1.2} :=
      measurableSet_lt (measurable_fst.comp measurable_fst)
        (measurable_snd.comp measurable_fst)
    have hpow : Measurable fun z : (EReal × EReal) × ℝ => z.2 ^ ζ :=
      (Real.continuous_rpow_const hζ).measurable.comp measurable_snd
    exact Measurable.ite hcond hpow measurable_const
  have hEq : (fun ω => if (H ω : EReal) < K ω then F ω ^ ζ else 0) = fun ω => G (C ω) := by
    funext ω
    rfl
  rw [hEq]
  exact hG.comp_aemeasurable hC

end LISPowerLaw.Proofs.KillingEstimates

end
