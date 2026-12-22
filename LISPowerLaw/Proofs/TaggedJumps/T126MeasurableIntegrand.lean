module

public import LISPowerLaw.Proofs.TaggedJumps.T126PathContinuity
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedJumps

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- Measurability of a compensator integrand that reads the size accumulated in a past measure. -/
theorem measurable_pastSize_compensatorIntegrand
    (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
    Measurable (fun p : ((ℝ≥0 × Set.Ioi (0 : ℝ) × Sign) ×
        Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign)) =>
      g ((∫⁻ w, ENNReal.ofReal (w.2.1 : ℝ) ∂p.2).toReal, (p.1.2.1 : ℝ))) := by
  have hsize : Measurable (fun p : ((ℝ≥0 × Set.Ioi (0 : ℝ) × Sign) ×
      Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign)) =>
      (∫⁻ w, ENNReal.ofReal (w.2.1 : ℝ) ∂p.2).toReal) := by
    exact ENNReal.measurable_toReal.comp
      ((Measure.measurable_lintegral (by fun_prop)).comp measurable_snd)
  have hmark : Measurable (fun p : ((ℝ≥0 × Set.Ioi (0 : ℝ) × Sign) ×
      Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign)) => (p.1.2.1 : ℝ)) := by
    fun_prop
  exact hg.comp (hsize.prodMk hmark)

end LISPowerLaw.Proofs.TaggedJumps

end
