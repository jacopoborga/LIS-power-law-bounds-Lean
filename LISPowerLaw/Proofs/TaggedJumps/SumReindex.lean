module

public import Mathlib
public import LISPowerLaw.Frozen.D94_taggedMarkedJumpMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.TaggedJumps

/-- Reindexing a measure sum along an equivalence does not change the measure. -/
theorem measure_sum_reindex_equiv {α β X : Type*} [MeasurableSpace X]
    (e : α ≃ β) (m : β → Measure X) :
    Measure.sum (fun a => m (e a)) = Measure.sum m := by
  ext s hs
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  exact e.tsum_eq (fun b => m b s)

end LISPowerLaw.Proofs.TaggedJumps

end
