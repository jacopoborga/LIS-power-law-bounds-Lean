module

public import LISPowerLaw.Proofs.PoissonRM.Exists
public import LISPowerLaw.Proofs.P2Mirror.Defs
public import LISPowerLaw.Frozen.D64_levyMeasureTagged
public import LISPowerLaw.Frozen.D68_levyMeasureTagged_sigmaFinite
public import LISPowerLaw.Frozen.D72_lebesgueNNReal
public import LISPowerLaw.Frozen.D73_lebesgueNNReal_sigmaFinite
public import LISPowerLaw.Frozen.D92_IsPoissonRandomMeasure

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem taggedJumpPRM_nonempty :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ))),
      @IsProbabilityMeasure Ω mΩ P ∧
        IsPoissonRandomMeasure N P (lebesgueNNReal.prod levyMeasureTagged) := by
  obtain ⟨Ω, mΩ, P, N, hN, _hNm⟩ :=
    LISPowerLaw.Proofs.PoissonRM.exists_isLaplacePRM
      (LISPowerLaw.Proofs.P2Mirror.lebesgueNNRealM.prod levyMeasureTagged)
  exact ⟨Ω, mΩ, P, N, hN.1, hN⟩

end LISPowerLaw.Proofs.TaggedPRM

end
