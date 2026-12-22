module

public import Mathlib
public import LISPowerLaw.Frozen.D05_inducedPerm

@[expose] public section

namespace LISPowerLaw.Proofs.ChildLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- Stable sorting gives the same order permutation whenever the two coordinates induce the same
weak order, including the same ties. -/
theorem tupleSort_eq_of_le_iff {n : ℕ} (x y : Fin n → I)
    (hxy : ∀ i j, x i ≤ x j ↔ y i ≤ y j) :
    Tuple.sort x = Tuple.sort y := by
  let p := Tuple.sort x
  have hp : p = Tuple.sort x := rfl
  have hpx : Monotone (x ∘ p) ∧ IsStable x p := by
    apply (Tuple.eq_sort_iff).mp
    exact hp
  have hpyMono : Monotone (y ∘ p) := by
    intro i j hij
    exact (hxy (p i) (p j)).mp (hpx.1 hij)
  have hpyStable : IsStable y p := by
    rw [Tuple.isStable_iff]
    intro i j hij
    have hEq : x i = x j := le_antisymm
      ((hxy i j).mpr (le_of_eq hij))
      ((hxy j i).mpr (le_of_eq hij.symm))
    exact (Tuple.isStable_iff x p).mp hpx.2 hEq
  have hpy : p = Tuple.sort y := by
    apply (Tuple.eq_sort_iff).mpr
    exact ⟨hpyMono, hpyStable⟩
  simpa [p] using hpy

/-- The permutation induced by a finite point configuration is determined by the weak orders of
its two coordinates. -/
theorem inducedPerm_eq_of_pairwise_le_iff {n : ℕ} (z z' : Fin n → I × I)
    (hx : ∀ i j, (z i).1 ≤ (z j).1 ↔ (z' i).1 ≤ (z' j).1)
    (hy : ∀ i j, (z i).2 ≤ (z j).2 ↔ (z' i).2 ≤ (z' j).2) :
    inducedPerm z = inducedPerm z' := by
  unfold inducedPerm
  rw [tupleSort_eq_of_le_iff (fun i => (z i).1) (fun i => (z' i).1) hx]
  rw [tupleSort_eq_of_le_iff (fun i => (z i).2) (fun i => (z' i).2) hy]

/-- Strict comparison equivalence of the vertical coordinate, together with weak-order
equivalence of the horizontal coordinate, suffices to preserve the stable induced permutation. -/
theorem inducedPerm_eq_of_xle_ylt {n : ℕ} (z z' : Fin n → I × I)
    (hx : ∀ i j, (z i).1 ≤ (z j).1 ↔ (z' i).1 ≤ (z' j).1)
    (hy : ∀ i j, (z i).2 < (z j).2 ↔ (z' i).2 < (z' j).2) :
    inducedPerm z = inducedPerm z' := by
  apply inducedPerm_eq_of_pairwise_le_iff z z' hx
  intro i j
  constructor
  · intro hij
    by_contra hnot
    have hlt' : (z' j).2 < (z' i).2 := lt_of_not_ge hnot
    have hlt : (z j).2 < (z i).2 := (hy j i).mpr hlt'
    exact (not_lt_of_ge hij) hlt
  · intro hij
    by_contra hnot
    have hlt : (z j).2 < (z i).2 := lt_of_not_ge hnot
    have hlt' : (z' j).2 < (z' i).2 := (hy j i).mp hlt
    exact (not_lt_of_ge hij) hlt'

/-- The finite LIS is unchanged when the two coordinate orders agree in the sense needed for
child-to-parent transfer. -/
theorem permLIS_inducedPerm_eq_of_xle_ylt {n : ℕ} (z z' : Fin n → I × I)
    (hx : ∀ i j, (z i).1 ≤ (z j).1 ↔ (z' i).1 ≤ (z' j).1)
    (hy : ∀ i j, (z i).2 < (z j).2 ↔ (z' i).2 < (z' j).2) :
    permLIS (inducedPerm z) = permLIS (inducedPerm z') :=
  congrArg permLIS (inducedPerm_eq_of_xle_ylt z z' hx hy)

/-- Membership in any LIS event is preserved under the same coordinate-order hypotheses. -/
theorem permLIS_inducedPerm_mem_iff_of_xle_ylt {n : ℕ} (z z' : Fin n → I × I)
    (hx : ∀ i j, (z i).1 ≤ (z j).1 ↔ (z' i).1 ≤ (z' j).1)
    (hy : ∀ i j, (z i).2 < (z j).2 ↔ (z' i).2 < (z' j).2)
    (B : Set ℕ) :
    (permLIS (inducedPerm z) ∈ B ↔ permLIS (inducedPerm z') ∈ B) := by
  rw [permLIS_inducedPerm_eq_of_xle_ylt z z' hx hy]

end LISPowerLaw.Proofs.ChildLaw

end
