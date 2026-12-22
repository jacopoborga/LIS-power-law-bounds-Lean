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

/-! Frozen anchor `LISPowerLaw.excPsi`. Do not edit: hashed in the frozen manifest. -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- `ψ_{e,s,p}(t) = Leb{x ∈ [0,1] : x ◁ t}` (1.2) (L268–270); the set is Borel for every `t`
(`measurableSet_excPrec`), so `volume` is its Lebesgue measure. -/
noncomputable def excPsi (f : I → ℝ) (s : ℕ → Sign) (t : I) : I :=
  ⟨(volume {x : I | ExcPrec f s x t}).toReal, ENNReal.toReal_nonneg, by
    have h : volume {x : I | ExcPrec f s x t} ≤ 1 := prob_le_one
    calc (volume {x : I | ExcPrec f s x t}).toReal ≤ (1 : ENNReal).toReal :=
          ENNReal.toReal_mono ENNReal.one_ne_top h
      _ = 1 := ENNReal.toReal_one⟩

end LISPowerLaw

end
