module

public import LISPowerLaw.Proofs.TaggedPRM.SelectedPRM
public import LISPowerLaw.Proofs.TaggedPRM.RestrictedPRM
public import LISPowerLaw.Frozen.D69_levyMeasureSelected_sigmaFinite
public import LISPowerLaw.Frozen.D70_levyMeasureKilling_sigmaFinite
public import LISPowerLaw.Frozen.D71_levyMeasureMinus_sigmaFinite

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

set_option linter.style.haveILetI false

def markedTimeSizeProjection :
    ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign) → ℝ≥0 × Set.Ioi (0 : ℝ) :=
  fun z => (z.1, z.2.1)
end LISPowerLaw.Proofs.TaggedPRM

end
