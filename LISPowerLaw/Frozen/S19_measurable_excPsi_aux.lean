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

/-! Frozen support `LISPowerLaw.measurable_excPsi_aux` ... (verbatim from the approved draft, `private` removed). -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

lemma measurable_excPsi_aux (f : I → ℝ) (s : ℕ → Sign) :
    Measurable fun t : I => (volume {x : I | ExcPrec f s x t}).toReal :=
  (measurable_measure_prodMk_right (μ := (volume : Measure I))
    (measurableSet_excPrec f s)).ennreal_toReal

/-- Faithfulness lemma: `ψ` is Borel measurable. -/
theorem measurable_excPsi (f : I → ℝ) (s : ℕ → Sign) : Measurable (excPsi f s) := by
  unfold excPsi
  exact Measurable.subtype_mk (measurable_excPsi_aux f s)


end LISPowerLaw

end
