module

public import Mathlib
public import LISPowerLaw.Frozen.D97_markedFirstTime

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- A countable sum of point masses gives nonzero mass to a measurable set exactly when
some indexed atom belongs to that set. -/
theorem measure_sum_dirac_apply_ne_zero_iff {α Ω : Type*}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (a : α → Ω) (S : Set Ω) (hS : MeasurableSet S) :
    (Measure.sum fun i : α => Measure.dirac (a i)) S ≠ 0 ↔ ∃ i, a i ∈ S := by
  classical
  rw [Measure.sum_apply _ hS]
  simp [Measure.dirac_apply]

end LISPowerLaw.Proofs.TaggedPRM

end
