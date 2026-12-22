module

public import Mathlib

/-! Algebraic identities for reflecting a discrete path after a first crossing time. -/

@[expose] public section

namespace LISPowerLaw.Proofs.BridgeLaw

open MeasureTheory
/-- A finite discrete path has a first index at which it reaches a given level. -/
theorem exists_discrete_first_crossing (N : ℕ) (f : ℕ → ℝ) (x : ℝ)
    (hcross : ∃ k, k ≤ N ∧ x ≤ f k) :
    ∃ τ, τ ≤ N ∧ x ≤ f τ ∧ ∀ k, k < τ → k ≤ N → f k < x := by
  let p : ℕ → Prop := fun k => k ≤ N ∧ x ≤ f k
  have hp : ∃ k, p k := hcross
  let τ := Nat.find hp
  have hτ := Nat.find_spec hp
  refine ⟨τ, hτ.1, hτ.2, ?_⟩
  intro k hk hkn
  have hnot := Nat.find_min hp hk
  exact lt_of_not_ge (fun hx => hnot ⟨hkn, hx⟩)
end LISPowerLaw.Proofs.BridgeLaw

end
