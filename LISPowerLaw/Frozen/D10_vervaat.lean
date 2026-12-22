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
public import LISPowerLaw.Frozen.D09_firstArgmin

/-! Frozen anchor `LISPowerLaw.vervaat`. Do not edit: hashed in the frozen manifest. -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- Vervaat transform of a continuous path: cyclic rotation of `f` at its first minimum,
`V f (t) = f(τ + t mod 1) - f(τ)`. -/
noncomputable def vervaat (f : C(I, ℝ)) : I → ℝ :=
  fun t => f (Set.projIcc 0 1 zero_le_one (Int.fract ((firstArgmin f : ℝ) + t))) -
    f (firstArgmin f)

end LISPowerLaw

end
