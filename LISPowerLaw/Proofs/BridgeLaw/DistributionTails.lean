module

public import Mathlib.Probability.HasLaw

/-! Probability laws on the real line are determined by their closed upper tails. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace LISPowerLaw.Proofs.BridgeLaw

/-- A measurable real random variable has law `μ` if its closed upper tails agree with `μ`'s. -/
theorem hasLaw_of_Ici_measure_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X P)
    (htail : ∀ a : ℝ, P {ω | a ≤ X ω} = μ (Ici a)) :
    HasLaw X μ P := by
  refine ⟨hX, ?_⟩
  apply Measure.ext_of_Ici
  intro a
  rw [Measure.map_apply_of_aemeasurable hX measurableSet_Ici]
  exact htail a

end LISPowerLaw.Proofs.BridgeLaw

end
