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
public import LISPowerLaw.Impl.cor14_max_parameter_assembly

/-! Frozen anchor `LISPowerLaw.Gates.cor14_max_parameter_assembly`. Do not edit: hashed in the frozen manifest. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace LISPowerLaw.Gates

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval
open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/--
Graph node `cor:upper_lower_graphons#max_parameter`; source L483–488 and L748–749; consumer
`cor:upper_lower_graphons` (T48 example below). Given the Theorem 1.3 conclusion on the same space
(`hGraph`, supplied in the example by the frozen `thm_upper_lower_graphons`) and the two
`betaStar_monotone` outputs: `LHS = max(LCL, LIN)`; the lower bound uses the side whose parameter
is `max(p,1-p)`, the upper bound uses both sides with the larger threshold. Estimate M.
-/
theorem cor14_max_parameter_assembly (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (hBetaP : betaStar ⟨p, hp0, hp1⟩ ≤
      betaStar ⟨max (p : ℝ) (1 - p), lt_max_of_lt_left hp0, max_lt hp1 (sub_lt_self 1 hp0)⟩)
    (hBetaFlip : betaStar ⟨1 - (p : ℝ), sub_pos.mpr hp1, sub_lt_self 1 hp0⟩ ≤
      betaStar ⟨max (p : ℝ) (1 - p), lt_max_of_lt_left hp0, max_lt hp1 (sub_lt_self 1 hp0)⟩)
    (hGraph :
      (∀ α < alphaStar ⟨p, hp0, hp1⟩, ∀ β > betaStar ⟨p, hp0, hp1⟩,
        Tendsto (fun n : ℕ => P {ω |
          ¬ ((n : ℝ) ^ α ≤
                ((sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω).cliqueNum : ℝ) ∧
              ((sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω).cliqueNum : ℝ) ≤
                (n : ℝ) ^ β)}) atTop (𝓝 0)) ∧
      (∀ α < alphaStar ⟨1 - (p : ℝ), sub_pos.mpr hp1, sub_lt_self 1 hp0⟩,
        ∀ β > betaStar ⟨1 - (p : ℝ), sub_pos.mpr hp1, sub_lt_self 1 hp0⟩,
        Tendsto (fun n : ℕ => P {ω |
          ¬ ((n : ℝ) ^ α ≤
                ((sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω).indepNum : ℝ) ∧
              ((sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω).indepNum : ℝ) ≤
                (n : ℝ) ^ β)}) atTop (𝓝 0))) :
    ∀ α < alphaStar ⟨max (p : ℝ) (1 - p), lt_max_of_lt_left hp0, max_lt hp1 (sub_lt_self 1 hp0)⟩,
    ∀ β > betaStar ⟨max (p : ℝ) (1 - p), lt_max_of_lt_left hp0, max_lt hp1 (sub_lt_self 1 hp0)⟩,
      Tendsto (fun n : ℕ => P {ω |
        ¬ ((n : ℝ) ^ α ≤
              (homogeneousNum (sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω) : ℝ) ∧
            (homogeneousNum (sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω) : ℝ) ≤
              (n : ℝ) ^ β)}) atTop (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LISPowerLaw.Impl.cor14_max_parameter_assembly p hp0 hp1 P e s U hBetaP hBetaFlip hGraph
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LISPowerLaw.Gates

end
-- FROZEN_ANCHOR_SUFFIX_END
