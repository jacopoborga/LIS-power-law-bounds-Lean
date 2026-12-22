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
public import LISPowerLaw.Frozen.D21_IsRegularPoint
public import LISPowerLaw.Frozen.S22_measurableSet_isRegularPoint
public import LISPowerLaw.Frozen.D23_Graphon01

/-! Frozen anchor `LISPowerLaw.cographonRel`. Do not edit: hashed in the frozen manifest. -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- The Brownian cographon `W_p(x, y) = 𝟙_{s(ℓ_{x,y}) = ⊕}` of (1.6) (L414–419): for
`x, y ∈ ℛ_e` (regular points) such that `min_{[x∧y, x∨y]} e` is reached at a unique interior
point `ℓ_{x,y}`, the value is `1` iff the sign of `ℓ_{x,y}` is `⊕`; if `x ∉ ℛ_e` or `y ∉ ℛ_e` the
source sets the sign to `⊕` (L419), and the same value `⊕` is used in the remaining cases where
`ℓ_{x,y}` is not defined (`x = y`, or a non-generic path). -/
def cographonRel (f : C(I, ℝ)) (s : ℕ → Sign) (x y : I) : Prop :=
  ¬ (IsRegularPoint f x ∧ IsRegularPoint f y ∧
      (MinBetween f s x y Sign.minus ∨ MinBetween f s y x Sign.minus))

end LISPowerLaw

end
