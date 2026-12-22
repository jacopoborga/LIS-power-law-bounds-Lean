module

public import LISPowerLaw.Proofs.TagBranching.BridgeLevelRawSplit
public import LISPowerLaw.Proofs.TagBranching.StoppedRationalHit

/-! Transfer tests of the measurable split of the two stopped pieces through X3. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

/-- The measurable child pair built from two raw stopped paths and their rational hit durations. -/
noncomputable def rationalRawSplit (y : ℝ)
    (z : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) : (I → ℝ) × I :=
  rawStoppedSplitPair y
    ((z.1, z.2), (rationalHitBelowNN z.1 y, rationalHitBelowNN z.2 y))

/-- The rational-clock stopped split is measurable on raw path pairs. -/
theorem measurable_rationalRawSplit (y : ℝ) :
    Measurable (rationalRawSplit y) := by
  have hdata : Measurable
      (fun z : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) =>
        ((z.1, z.2),
          (rationalHitBelowNN z.1 y, rationalHitBelowNN z.2 y))) := by
    exact (measurable_fst.prodMk measurable_snd).prodMk
      (((measurable_rationalHitBelowNN y).comp measurable_fst).prodMk
        ((measurable_rationalHitBelowNN y).comp measurable_snd))
  exact (measurable_rawStoppedSplitPair y).comp hdata
end LISPowerLaw.Proofs.TagBranching

end
