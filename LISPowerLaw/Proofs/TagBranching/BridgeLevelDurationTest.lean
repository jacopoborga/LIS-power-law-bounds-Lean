module

public import LISPowerLaw.Proofs.TagBranching.BridgeLevelTest
public import LISPowerLaw.Proofs.TagBranching.StoppedRationalHit

/-! X3 test identities for the stopped first-hit durations and retained bridge path. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp
end LISPowerLaw.Proofs.TagBranching

end
