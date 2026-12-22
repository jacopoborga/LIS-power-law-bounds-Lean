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

/-! Frozen anchor `LISPowerLaw.MinSign`. Do not edit: hashed in the frozen manifest. -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- The sign attached to the local minimum `m` of `f` by the i.i.d. sign sequence `s` (L253–254,
footnote: the sequence is indexed by the local minima): `s j` for the least `j` such that `m` is
the unique minimiser of `f` on the `j`-th rational interval. Distinct strict local minima receive
distinct indices. -/
def MinSign (f : I → ℝ) (s : ℕ → Sign) (m : I) (sg : Sign) : Prop :=
  ∃ j : ℕ, IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m ∧
    (∀ i < j, ¬ IsUniqueMinOn f (ratInterval i).1 (ratInterval i).2 m) ∧ s j = sg

end LISPowerLaw

end
