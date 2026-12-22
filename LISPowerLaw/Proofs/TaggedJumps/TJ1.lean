module

public import LISPowerLaw.Proofs.TaggedJumps.JumpBijection
public import LISPowerLaw.Proofs.TaggedJumps.TaggedLampertiPath

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.TaggedJumps

/-- TJ1: on the regularity event, the unsigned atoms of `𝒩` are exactly the jumps of `ξ`. -/
theorem map_taggedMarkedJumpMeasure_eq_pathJumpMeasure (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (hreg : Regularity.HasStrictDistinctInteriorLocalMinima e)
    (hpos : ∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < e u) (ht : t ∈ Set.Ioo (0 : I) 1)
    (hfin : ∀ u, taggedLampertiXi e t u ≠ ⊤) :
    (taggedMarkedJumpMeasure e s t).map (fun z => (z.1, z.2.1)) =
      Subordinator.pathJumpMeasure (fun u => (taggedLampertiXi e t u).toReal) := by
  exact map_taggedMarkedJumpMeasure_eq_pathJumpMeasure_of_IsLampertiPath e s t hreg hpos
    (taggedFragmentLength_isLampertiPath e t hpos ht) hfin

end LISPowerLaw.Proofs.TaggedJumps

end
