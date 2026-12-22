module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign

/-! Frozen anchor `LISPowerLaw.instDiscreteMeasurableSpaceSign`. Do not edit: hashed in the frozen manifest. -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

instance instDiscreteMeasurableSpaceSign : DiscreteMeasurableSpace Sign := ⟨fun _ => trivial⟩

end LISPowerLaw

end
