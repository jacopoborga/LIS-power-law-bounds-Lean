module

public import LISPowerLaw.Proofs.BridgeDecomp.TwoSided

/-! Recover first-passage durations from the stopped bridge pieces in the two-sided law. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp
end LISPowerLaw.Proofs.TagBranching

end
