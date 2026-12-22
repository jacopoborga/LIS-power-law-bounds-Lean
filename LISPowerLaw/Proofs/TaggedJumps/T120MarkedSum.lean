module
public import LISPowerLaw.Proofs.TaggedJumps.TJ1
public import LISPowerLaw.Proofs.TaggedJumps.MarkedSumMap

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedJumps

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- TJ1 transports the marked size sum to the jump-size integral of the Lamperti path. -/
theorem taggedMarkedJumpSum_eq_pathJumpSum
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I) (u : ℝ≥0)
    (hreg : Regularity.HasStrictDistinctInteriorLocalMinima e)
    (hpos : ∀ v : I, v ∈ Set.Ioo (0 : I) 1 → 0 < e v)
    (ht : t ∈ Set.Ioo (0 : I) 1)
    (hfin : ∀ v, taggedLampertiXi e t v ≠ ⊤) :
    markedJumpSum (taggedMarkedJumpMeasure e s t) Set.univ u =
      ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ u},
        ENNReal.ofReal (z.2 : ℝ)
        ∂Subordinator.pathJumpMeasure (fun v => (taggedLampertiXi e t v).toReal) := by
  rw [markedJumpSum_eq_lintegral_map_unsigned]
  rw [map_taggedMarkedJumpMeasure_eq_pathJumpMeasure e s t hreg hpos ht hfin]

end LISPowerLaw.Proofs.TaggedJumps

end
