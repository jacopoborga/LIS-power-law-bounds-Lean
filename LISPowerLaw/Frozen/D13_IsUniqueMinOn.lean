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

/-! Frozen anchor `LISPowerLaw.IsUniqueMinOn`. Do not edit: hashed in the frozen manifest. -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- `m` is the unique minimiser of `f` on `[a, b] ∩ [0,1]` and lies in `(a, b)`. -/
def IsUniqueMinOn (f : I → ℝ) (a b : ℝ) (m : I) : Prop :=
  a < m ∧ (m : ℝ) < b ∧ ∀ u : I, a ≤ u → (u : ℝ) ≤ b → u ≠ m → f m < f u

end LISPowerLaw

end
