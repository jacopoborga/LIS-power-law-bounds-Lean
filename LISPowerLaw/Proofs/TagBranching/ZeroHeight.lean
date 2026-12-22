module

public import LISPowerLaw.Proofs.TagBranching.CellContinuity

/-! Exact child identification at zero cutoff, the base law for the positive-height limit. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- At zero cutoff, the normalized child and its tag are exactly the original path and tag. -/
theorem childPair_zero_eq_original (e : C(I, ℝ)) (t : I)
    (ht : t ∈ Set.Ioo (0 : I) 1)
    (hpos : ∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < e u) :
    (childPath e t 0, childTag e t 0) = ((e : I → ℝ), t) := by
  obtain ⟨hlo, hhi⟩ := cell_endpoints_zero_eq_unit e t ht hpos
  apply Prod.ext
  · funext u
    simp only [childPath, hlo, hhi]
    have harg : (1 - (u : ℝ)) * 0 + (u : ℝ) * 1 = (u : ℝ) := by ring
    rw [harg]
    have hproj : Set.projIcc 0 1 zero_le_one (u : ℝ) = u :=
      Set.projIcc_of_mem zero_le_one u.property
    rw [hproj]
    simp
  · apply Subtype.ext
    simp only [childTag, hlo, hhi]
    change (Set.projIcc 0 1 zero_le_one
      (((t : ℝ) - 0) / (1 - 0)) : ℝ) = _
    have harg : ((t : ℝ) - 0) / (1 - 0) = (t : ℝ) := by ring
    rw [harg]
    exact congrArg (fun x : I => (x : ℝ))
      (Set.projIcc_of_mem zero_le_one t.property)

/-- At zero cutoff, a positive excursion's outside data have the full interval as their cell and
the zero path as their flattened exterior. -/
theorem outside_zero_eq_fullCell (e : C(I, ℝ)) (t : I)
    (ht : t ∈ Set.Ioo (0 : I) 1)
    (he0 : e 0 = 0) (he1 : e 1 = 0)
    (hpos : ∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < e u) :
    outside e t 0 = (0, 1, fun _ : I => (0 : ℝ)) := by
  obtain ⟨hlo, hhi⟩ := cell_endpoints_zero_eq_unit e t ht hpos
  have hcell := cellOf_zero_eq_Ioo e t ht hpos
  apply Prod.ext
  · exact hlo
  · apply Prod.ext
    · exact hhi
    · funext u
      by_cases hu : u ∈ Set.Ioo (0 : I) 1
      · have hmem : u ∈ cellOf e t 0 := by rw [hcell]; exact hu
        simp [outside, hmem]
      · have hu' : u = 0 ∨ u = 1 := by
          rcases u.property with ⟨hu0, hu1⟩
          rw [Set.mem_Ioo, not_and_or] at hu
          rcases hu with hleft | hright
          · left
            apply Subtype.ext
            exact le_antisymm (not_lt.mp hleft) hu0
          · right
            apply Subtype.ext
            exact le_antisymm hu1 (not_lt.mp hright)
        rcases hu' with rfl | rfl
        · have hmem : (0 : I) ∉ cellOf e t 0 := by rw [hcell]; simp
          simp [outside, hmem, he0]
        · have hmem : (1 : I) ∉ cellOf e t 0 := by rw [hcell]; simp
          simp [outside, hmem, he1]
end LISPowerLaw.Proofs.TagBranching

end
