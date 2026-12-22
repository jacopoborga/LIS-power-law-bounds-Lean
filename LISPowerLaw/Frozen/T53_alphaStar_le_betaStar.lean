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
public import LISPowerLaw.Impl.alphaStar_le_betaStar

/-! Frozen anchor `LISPowerLaw.Gates.alphaStar_le_betaStar`. Do not edit: hashed in the frozen manifest. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace LISPowerLaw.Gates

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval
open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/--
Graph node `thm:upper_lower_perm#alpha_le_beta` (finding E-8, SOURCE_GAP); source L322–331.
Consumer `thm:upper_lower_perm#whp_assembly`. The hypotheses are the conclusions of `prop_lwbound`
and `prop_upbound` on one probability space carrying one sample (the T46 example supplies them on
the root's own space). True for every `P`, `Z`: if `β^* < β < α < α_*`, both events have
probability tending to one, so for large `n` some `ω` has `n^α ≤ LIS ≤ n^β < n^α`. Estimate S–M.
-/
theorem alphaStar_le_betaStar (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → I × I)
    (hl : ∀ α < alphaStar ⟨p, hp0, hp1⟩,
      Tendsto (fun n : ℕ => P {ω | ¬ ((n : ℝ) ^ α ≤
        (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ))}) atTop (𝓝 0))
    (hu : ∀ β > betaStar ⟨p, hp0, hp1⟩,
      Tendsto (fun n : ℕ => P {ω | ¬ ((permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) ≤
        (n : ℝ) ^ β)}) atTop (𝓝 0)) :
    alphaStar ⟨p, hp0, hp1⟩ ≤ betaStar ⟨p, hp0, hp1⟩ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LISPowerLaw.Impl.alphaStar_le_betaStar p hp0 hp1 P Z hl hu
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LISPowerLaw.Gates

end
-- FROZEN_ANCHOR_SUFFIX_END
