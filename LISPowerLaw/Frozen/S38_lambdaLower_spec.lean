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
public import LISPowerLaw.Frozen.D30_PhiS
public import LISPowerLaw.Frozen.T31_existsUnique_lambdaLower
public import LISPowerLaw.Frozen.D32_PhiGamma
public import LISPowerLaw.Frozen.T33_existsUnique_kappaStar
public import LISPowerLaw.Frozen.D37_lambdaLower

/-! Frozen support `LISPowerLaw.lambdaLower_spec` ... (verbatim from the approved draft, `private` removed). -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- Characterization of `λ_*(p)` (semantic unit with `lambdaLower`). -/
theorem lambdaLower_spec (p : Set.Ioo (0 : ℝ) 1) :
    ∃ h : 0 < lambdaLower p ∧ lambdaLower p < 1 / 2,
      PhiS p ⟨-lambdaLower p, neg_lt_neg h.2⟩ =
        -(2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)) :=
  ⟨(existsUnique_lambdaLower p).exists.choose.2, (existsUnique_lambdaLower p).exists.choose_spec⟩

/-- Uniqueness half of the characterization of `λ_*(p)`. -/
theorem lambdaLower_unique (p : Set.Ioo (0 : ℝ) 1) (l : ℝ) (hl : 0 < l ∧ l < 1 / 2)
    (h : PhiS p ⟨-l, neg_lt_neg hl.2⟩ = -(2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi))) :
    l = lambdaLower p := by
  have := (existsUnique_lambdaLower p).unique (y₁ := ⟨l, hl⟩) h
    (existsUnique_lambdaLower p).exists.choose_spec
  exact congrArg Subtype.val this


end LISPowerLaw

end
