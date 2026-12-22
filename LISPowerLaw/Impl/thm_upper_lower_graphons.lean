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
public import LISPowerLaw.Frozen.T46_thm_upper_lower_perm
public import LISPowerLaw.Frozen.T55_lemma2_2_pathwise_setup
public import LISPowerLaw.Frozen.T56_lemma2_2_sign_flip
public import LISPowerLaw.Frozen.T57_lemma2_2_clique_pathwise
public import LISPowerLaw.Frozen.T58_lemma2_2_independent_pathwise

/-! Provider of `LISPowerLaw.thm_upper_lower_graphons` (frozen in `LISPowerLaw/Frozen/T47_thm_upper_lower_graphons.lean`). Proof work goes here; this module must
never import the frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval
open LISPowerLaw.Gates

/-- Provider: the assembly from the gates. -/
theorem thm_upper_lower_graphons (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw (fun ω i => U i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P) :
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
              (n : ℝ) ^ β)}) atTop (𝓝 0)) := by
  -- Theorem 1.1 at `p`, for `(e, s)` and the sample `(Uᵢ, excPsi(e,s,Uᵢ))`.
  obtain ⟨M, Z, hM_meas, hM, hZ_meas, hZU, hZ⟩ :=
    LISPowerLaw.Gates.lemma2_2_pathwise_setup p hp0 hp1 P e s U he_meas he hs hU hes hU_ind
  have hT := (LISPowerLaw.thm_upper_lower_perm p hp0 hp1 P e s M Z he_meas he hs hes hM_meas hM
    hZ_meas hZ).2
  -- Theorem 1.1 at `1-p`, for `(e, s')` with the flipped signs `s'`.
  obtain ⟨hs', hes', hU_ind'⟩ := LISPowerLaw.Gates.lemma2_2_sign_flip p hp0 hp1 P e s U hs hes hU_ind
  obtain ⟨M', Z', hM'_meas, hM', hZ'_meas, hZU', hZ'⟩ :=
    LISPowerLaw.Gates.lemma2_2_pathwise_setup ⟨1 - (p : ℝ), sub_nonneg.mpr hp1.le, sub_le_self 1 hp0.le⟩
      (sub_pos.mpr hp1) (sub_lt_self 1 hp0) P e _ U he_meas he hs' hU hes' hU_ind'
  have hT' := (LISPowerLaw.thm_upper_lower_perm ⟨1 - (p : ℝ), sub_nonneg.mpr hp1.le,
    sub_le_self 1 hp0.le⟩ (sub_pos.mpr hp1) (sub_lt_self 1 hp0) P e _ M' Z' he_meas he hs' hes'
    hM'_meas hM' hZ'_meas hZ').2
  -- Transfer: a.e. equal statistics give failure events of equal measure.
  have hclique := LISPowerLaw.Gates.lemma2_2_clique_pathwise p hp0 hp1 P e s U he_meas he hs hU hes hU_ind
  have hindep := LISPowerLaw.Gates.lemma2_2_independent_pathwise p hp0 hp1 P e s U he_meas he hs hU hes hU_ind
  refine ⟨fun α hα β hβ => (hT α hα β hβ).congr fun n => measure_congr ?_,
    fun α hα β hβ => (hT' α hα β hβ).congr fun n => measure_congr ?_⟩
  · filter_upwards [hclique n, ae_all_iff.2 fun i : Fin n => hZU i] with ω hω hZω
    have hz : (fun i : Fin n => Z i ω) = fun i : Fin n => (U i ω, excPsi (e ω) (s ω) (U i ω)) :=
      funext hZω
    rw [hz, hω]
  · filter_upwards [hindep n, ae_all_iff.2 fun i : Fin n => hZU' i] with ω hω hZω
    have hz := funext hZω
    rw [hz, hω]
    rfl

end LISPowerLaw.Impl

end
