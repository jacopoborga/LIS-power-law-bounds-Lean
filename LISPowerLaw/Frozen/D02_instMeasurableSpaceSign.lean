module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign

/-! Frozen anchor `LISPowerLaw.instMeasurableSpaceSign`. Do not edit: hashed in the frozen manifest. -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- Signs carry the discrete σ-algebra. -/
instance instMeasurableSpaceSign : MeasurableSpace Sign := ⊤

end LISPowerLaw

end
