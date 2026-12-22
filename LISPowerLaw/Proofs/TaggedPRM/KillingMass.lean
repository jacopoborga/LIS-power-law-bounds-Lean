module

public import LISPowerLaw.Proofs.TaggedPRM.TailMass
public import LISPowerLaw.Frozen.D66_levyMeasureKilling

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- The total killing intensity is the killing rate used in the first-time law. -/
theorem levyMeasureKilling_univ (p : Set.Ioo (0 : ℝ) 1) :
    levyMeasureKilling p Set.univ =
      ENNReal.ofReal (2 * (1 - p.1) * Real.sqrt (2 / Real.pi)) := by
  rw [levyMeasureKilling, smul_apply]
  rw [Measure.restrict_apply MeasurableSet.univ]
  simp only [Set.univ_inter]
  rw [levyMeasureTagged_Ioi_log_two]
  have hp : 0 ≤ 1 - p.1 := by linarith [p.2.2]
  change ENNReal.ofNNReal (Real.toNNReal (1 - p.1)) *
    ENNReal.ofReal (2 * Real.sqrt (2 / Real.pi)) = _
  rw [ENNReal.ofNNReal_toNNReal]
  rw [← ENNReal.ofReal_mul hp]
  congr 1
  ring

end LISPowerLaw.Proofs.TaggedPRM

end
