module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign
public import LISPowerLaw.Frozen.D04_permLIS
public import LISPowerLaw.Frozen.D05_inducedPerm
public import LISPowerLaw.Frozen.D06_IsPermuton
public import LISPowerLaw.Frozen.D07_IsCondIIDSample
public import LISPowerLaw.Frozen.D08_bridgePath

/-! Frozen anchor `LISPowerLaw.firstArgmin`. Do not edit: hashed in the frozen manifest. -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- The first time at which the continuous path `f` attains its minimum over `[0,1]` (the set of
minimisers is nonempty and closed, so this infimum is itself a minimiser). -/
noncomputable def firstArgmin (f : C(I, ℝ)) : I :=
  sInf {s : I | ∀ u : I, f s ≤ f u}

end LISPowerLaw

end
