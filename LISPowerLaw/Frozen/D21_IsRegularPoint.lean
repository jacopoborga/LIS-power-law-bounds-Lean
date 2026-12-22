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
public import LISPowerLaw.Frozen.D15_MinBetween
public import LISPowerLaw.Frozen.D16_ExcPrec
public import LISPowerLaw.Frozen.S17_ordConnected_minBetween_left
public import LISPowerLaw.Frozen.D18_excPsi
public import LISPowerLaw.Frozen.S19_measurable_excPsi_aux
public import LISPowerLaw.Frozen.D20_sepPermuton

/-! Frozen anchor `LISPowerLaw.IsRegularPoint`. Do not edit: hashed in the frozen manifest. -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- `t` is a regular point of `f` (L688–692): `t` is not a one-sided local minimum, i.e. for every
`ε > 0` there are `t₁ ∈ (t - ε, t)` and `t₂ ∈ (t, t + ε)` (in `[0,1]`) with `f t₁ < f t` and
`f t₂ < f t`. The set `ℛ_e` of the source is `{t | IsRegularPoint e t}` (L692). -/
def IsRegularPoint (f : I → ℝ) (t : I) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (∃ t₁ : I, (t : ℝ) - ε < t₁ ∧ t₁ < t ∧ f t₁ < f t) ∧
      (∃ t₂ : I, t < t₂ ∧ (t₂ : ℝ) < t + ε ∧ f t₂ < f t)

end LISPowerLaw

end
