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
public import LISPowerLaw.Frozen.D24_cographonRel
public import LISPowerLaw.Frozen.D25_cographon
public import LISPowerLaw.Frozen.D26_sampledGraph
public import LISPowerLaw.Frozen.D27_homDensity
public import LISPowerLaw.Frozen.D28_instMeasurableSpaceGraphon01
public import LISPowerLaw.Frozen.D29_homogeneousNum

/-! Frozen anchor `LISPowerLaw.PhiS`. Do not edit: hashed in the frozen manifest. -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- `Φ^𝖲(q) = ∫_0^∞ (1 - e^{-qx}) (𝟙_{x ∈ (0, log 2]} + p 𝟙_{x ∈ (log 2, ∞)}) 2eˣ dx / √(2π(eˣ-1)³)`
(Remark 1.2, L379; (3.3), L902–905), for `q > -1/2`. -/
noncomputable def PhiS (p : Set.Ioo (0 : ℝ) 1) (q : Set.Ioi (-(1 / 2 : ℝ))) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-((q : ℝ) * x))) *
    ((Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
      (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x) *
    (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3))

end LISPowerLaw

end
