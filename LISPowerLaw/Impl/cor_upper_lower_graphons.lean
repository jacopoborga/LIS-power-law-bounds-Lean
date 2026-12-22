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
public import LISPowerLaw.Frozen.S38_lambdaLower_spec
public import LISPowerLaw.Frozen.D39_alphaStar
public import LISPowerLaw.Frozen.D40_kappaStar
public import LISPowerLaw.Frozen.S41_kappaStar_spec
public import LISPowerLaw.Frozen.D42_expNeg
public import LISPowerLaw.Frozen.D43_lambdaUpper
public import LISPowerLaw.Frozen.S44_lambdaUpper_inner_bddAbove
public import LISPowerLaw.Frozen.D45_betaStar
public import LISPowerLaw.Frozen.T47_thm_upper_lower_graphons
public import LISPowerLaw.Frozen.T59_betaStar_monotone
public import LISPowerLaw.Frozen.T60_cor14_max_parameter_assembly

/-! Provider of `LISPowerLaw.cor_upper_lower_graphons` (frozen in `LISPowerLaw/Frozen/T48_cor_upper_lower_graphons.lean`). Proof work goes here; this module must
never import the frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval
open LISPowerLaw.Gates

/-- Provider: the assembly from the gates. -/
theorem cor_upper_lower_graphons (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw (fun ω i => U i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P) :
    ∀ α < alphaStar ⟨max (p : ℝ) (1 - p), lt_max_of_lt_left hp0, max_lt hp1 (sub_lt_self 1 hp0)⟩,
    ∀ β > betaStar ⟨max (p : ℝ) (1 - p), lt_max_of_lt_left hp0, max_lt hp1 (sub_lt_self 1 hp0)⟩,
      Tendsto (fun n : ℕ => P {ω |
        ¬ ((n : ℝ) ^ α ≤
              (homogeneousNum (sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω) : ℝ) ∧
            (homogeneousNum (sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω) : ℝ) ≤
              (n : ℝ) ^ β)}) atTop (𝓝 0) :=
  LISPowerLaw.Gates.cor14_max_parameter_assembly p hp0 hp1 P e s U
    (LISPowerLaw.Gates.betaStar_monotone p hp0 hp1
      ⟨max (p : ℝ) (1 - p), (lt_max_of_lt_left hp0).le, (max_lt hp1 (sub_lt_self 1 hp0)).le⟩
      (lt_max_of_lt_left hp0) (max_lt hp1 (sub_lt_self 1 hp0)) (le_max_left _ _))
    (LISPowerLaw.Gates.betaStar_monotone ⟨1 - (p : ℝ), sub_nonneg.mpr hp1.le, sub_le_self 1 hp0.le⟩
      (sub_pos.mpr hp1) (sub_lt_self 1 hp0)
      ⟨max (p : ℝ) (1 - p), (lt_max_of_lt_left hp0).le, (max_lt hp1 (sub_lt_self 1 hp0)).le⟩
      (lt_max_of_lt_left hp0) (max_lt hp1 (sub_lt_self 1 hp0)) (le_max_right _ _))
    (LISPowerLaw.thm_upper_lower_graphons p hp0 hp1 P e s U he_meas he hs hU hes hU_ind)

end LISPowerLaw.Impl

end
