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
public import LISPowerLaw.Frozen.D10_vervaat
public import LISPowerLaw.Frozen.D11_IsBrownianExcursion
public import LISPowerLaw.Frozen.D12_ratInterval
public import LISPowerLaw.Frozen.D13_IsUniqueMinOn
public import LISPowerLaw.Frozen.D14_MinSign

/-! Frozen anchor `LISPowerLaw.MinBetween`. Do not edit: hashed in the frozen manifest. -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- For `x < y`: `min_{[x,y]} f` is reached at a unique point `m ∈ (x, y)` (hence a strict local
minimum), carrying sign `sg` (L258). -/
def MinBetween (f : I → ℝ) (s : ℕ → Sign) (x y : I) (sg : Sign) : Prop :=
  x < y ∧ ∃ m : I, x < m ∧ m < y ∧ (∀ u : I, x ≤ u → u ≤ y → u ≠ m → f m < f u) ∧
    MinSign f s m sg

end LISPowerLaw

end
