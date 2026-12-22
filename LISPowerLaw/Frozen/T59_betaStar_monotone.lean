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
public import LISPowerLaw.Frozen.D18_excPsi
public import LISPowerLaw.Frozen.D20_sepPermuton
public import LISPowerLaw.Frozen.D21_IsRegularPoint
public import LISPowerLaw.Frozen.D23_Graphon01
public import LISPowerLaw.Frozen.D24_cographonRel
public import LISPowerLaw.Frozen.D25_cographon
public import LISPowerLaw.Frozen.D26_sampledGraph
public import LISPowerLaw.Frozen.D27_homDensity
public import LISPowerLaw.Frozen.D28_instMeasurableSpaceGraphon01
public import LISPowerLaw.Frozen.D29_homogeneousNum
public import LISPowerLaw.Frozen.D30_PhiS
public import LISPowerLaw.Frozen.D32_PhiGamma
public import LISPowerLaw.Frozen.S17_ordConnected_minBetween_left
public import LISPowerLaw.Frozen.S19_measurable_excPsi_aux
public import LISPowerLaw.Frozen.S22_measurableSet_isRegularPoint
public import LISPowerLaw.Frozen.D37_lambdaLower
public import LISPowerLaw.Frozen.S38_lambdaLower_spec
public import LISPowerLaw.Frozen.D39_alphaStar
public import LISPowerLaw.Frozen.D40_kappaStar
public import LISPowerLaw.Frozen.S41_kappaStar_spec
public import LISPowerLaw.Frozen.D42_expNeg
public import LISPowerLaw.Frozen.D43_lambdaUpper
public import LISPowerLaw.Frozen.S44_lambdaUpper_inner_bddAbove
public import LISPowerLaw.Frozen.D45_betaStar
public import LISPowerLaw.Impl.betaStar_monotone

/-! Frozen anchor `LISPowerLaw.Gates.betaStar_monotone`. Do not edit: hashed in the frozen manifest. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace LISPowerLaw.Gates

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval
open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/--
Added graph node `rem:expr-bounds#beta-monotone` (finding E-1); source formula L385–389 and
L1397–1404; consumer `cor:upper_lower_graphons#max_parameter` (T48 example below, twice). Source
gap: monotonicity is not stated in the paper. Estimate M (monotonicity through the implicit
`κ^*` and nested suprema).
-/
theorem betaStar_monotone (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (p' : I) (hp'0 : 0 < (p' : ℝ)) (hp'1 : (p' : ℝ) < 1) (h : (p : ℝ) ≤ (p' : ℝ)) :
    betaStar ⟨p, hp0, hp1⟩ ≤ betaStar ⟨p', hp'0, hp'1⟩ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LISPowerLaw.Impl.betaStar_monotone p hp0 hp1 p' hp'0 hp'1 h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LISPowerLaw.Gates

end
-- FROZEN_ANCHOR_SUFFIX_END
