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

/-! Frozen anchor `LISPowerLaw.Graphon01`. Do not edit: hashed in the frozen manifest. -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- A graphon representative (L401): a symmetric relation on `[0,1]` whose edge set is Borel, i.e.
a symmetric measurable `W : [0,1]² → {0,1}` (`rel x y` means `W(x, y) = 1`). A graphon is the
equivalence class of such a `W`; we work with representatives. -/
structure Graphon01 where
  /-- `rel x y` means `W(x, y) = 1`. -/
  rel : I → I → Prop
  symm : ∀ x y, rel x y → rel y x
  measurableSet : MeasurableSet {q : I × I | rel q.1 q.2}

end LISPowerLaw

end
