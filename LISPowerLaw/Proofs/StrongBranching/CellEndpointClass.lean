module

public import Mathlib
public import LISPowerLaw.Proofs.TagBranching.CellIntervals

/-! Two live tags share a cell exactly when their cell endpoint pairs agree. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.StrongBranching

/-- For two live interior tags, membership in the first tag's cell is equivalent to equality of
the two cell endpoint pairs. -/
theorem mem_taggedCell_iff_endpoint_eq
    (f : C(I, ℝ)) (t u : I) (h : ℝ)
    (ht : t ∈ Set.Ioo (0 : I) 1) (hth : h < f t)
    (hu : u ∈ Set.Ioo (0 : I) 1) (huh : h < f u) :
    (u ∈ taggedCell f t h ↔
      sInf (taggedCell f t h) = sInf (taggedCell f u h) ∧
        sSup (taggedCell f t h) = sSup (taggedCell f u h)) := by
  constructor
  · intro hut
    have hcell : TagBranching.cellOf f t h = TagBranching.cellOf f u h := by
      change u ∈ TagBranching.cellOf f t h at hut
      exact connectedComponentIn_eq hut
    have htagCell : taggedCell f t h = taggedCell f u h := by
      simpa [TagBranching.cellOf_eq_taggedCell] using hcell
    exact ⟨congrArg sInf htagCell, congrArg sSup htagCell⟩
  · rintro ⟨hlo, hhi⟩
    have hloEq : TagBranching.cellLo f t h = TagBranching.cellLo f u h := by
      unfold TagBranching.cellLo
      rw [TagBranching.cellOf_eq_taggedCell, TagBranching.cellOf_eq_taggedCell]
      exact congrArg (fun x : I => (x : ℝ)) hlo
    have hhiEq : TagBranching.cellHi f t h = TagBranching.cellHi f u h := by
      unfold TagBranching.cellHi
      rw [TagBranching.cellOf_eq_taggedCell, TagBranching.cellOf_eq_taggedCell]
      exact congrArg (fun x : I => (x : ℝ)) hhi
    have hloT : TagBranching.cellLo f t h < (u : ℝ) := by
      rw [hloEq]
      exact TagBranching.cellLo_lt_tag_of_superlevel hu huh
    have hhiT : (u : ℝ) < TagBranching.cellHi f t h := by
      rw [hhiEq]
      exact TagBranching.tag_lt_cellHi_of_superlevel hu huh
    have hmem := TagBranching.mem_cellOf_between_endpoints ht hth hloT hhiT
    simpa [TagBranching.cellOf_eq_taggedCell] using hmem

end LISPowerLaw.Proofs.StrongBranching

end
