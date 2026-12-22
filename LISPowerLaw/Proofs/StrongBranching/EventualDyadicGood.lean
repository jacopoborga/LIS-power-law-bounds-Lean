module

public import Mathlib
public import LISPowerLaw.Proofs.StrongBranching.DyadicCellMembership

/-! Pointwise eventual validity of the hAJ event along stopping-height dyadic ceilings. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.StrongBranching

/-- At every point of an event satisfying hAJ at a finite nonnegative stopping height, hAJ holds
at all sufficiently fine dyadic ceilings of that stopping height. -/
theorem eventually_stoppingHeight_dyadic_hAJ
    {Ω : Type*} {k : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (U : Fin k → Ω → I)
    (τ : Ω → EReal) (A : Set Ω) (J : Finset (Fin k)) (π : Fin k → Fin k)
    (hAJ : ∀ ω ∈ A, ∃ h : ℝ, τ ω = (h : EReal) ∧ 0 ≤ h ∧
      (∀ i : Fin k, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω) h) ∧
      ∀ i ∈ J, ∀ j ∈ J,
        (U j ω ∈ taggedCell (e ω) (U i ω) h ↔ π i = π j)) :
    ∀ ω ∈ A, ∀ᶠ n : ℕ in atTop,
      (∀ i : Fin k, i ∈ J ↔
        0 < taggedFragmentLength (e ω) (U i ω)
          (dyadicCeiling ((τ ω).toReal) n)) ∧
      ∀ i ∈ J, ∀ j ∈ J,
        (U j ω ∈ taggedCell (e ω) (U i ω)
          (dyadicCeiling ((τ ω).toReal) n) ↔ π i = π j) := by
  intro ω hω
  obtain ⟨h, hτ, hh, hAlive, hPartition⟩ := hAJ ω hω
  have htoReal : (τ ω).toReal = h := by simp [hτ]
  simpa [htoReal] using
    eventually_dyadic_hAJ (e ω) (fun i => U i ω) h hh J π hAlive hPartition

end LISPowerLaw.Proofs.StrongBranching

end
