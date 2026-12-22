module

public import LISPowerLaw.Proofs.TagBranching.CellGeometry

/-! Constancy of the child excursion data across one connected level cell. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Branching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- Points in the same active level cell have identical cell endpoints. -/
theorem cellEndpoints_eq_of_mem_cell {e : C(I, ℝ)} {t u : I} {h : ℝ}
    (hu : u ∈ LISPowerLaw.Proofs.TagBranching.cellOf e t h) :
    LISPowerLaw.Proofs.TagBranching.cellLo e t h =
        LISPowerLaw.Proofs.TagBranching.cellLo e u h ∧
      LISPowerLaw.Proofs.TagBranching.cellHi e t h =
        LISPowerLaw.Proofs.TagBranching.cellHi e u h := by
  have hcell : LISPowerLaw.Proofs.TagBranching.cellOf e t h =
      LISPowerLaw.Proofs.TagBranching.cellOf e u h := by
    exact connectedComponentIn_eq hu
  constructor
  · exact congrArg (fun s : Set I => ((sInf s : I) : ℝ)) hcell
  · exact congrArg (fun s : Set I => ((sSup s : I) : ℝ)) hcell
end LISPowerLaw.Proofs.Branching

end
