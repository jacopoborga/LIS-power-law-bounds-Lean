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
public import LISPowerLaw.Impl.thm_upper_lower_graphons

/-! Frozen anchor `LISPowerLaw.thm_upper_lower_graphons`. Do not edit: hashed in the frozen manifest. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- **Theorem 1.3** (`thm:upper_lower_graphons`, L461–473). The probability space carries a
signed excursion `(e, s, p)` and i.i.d. uniform points `U i` independent of `(e, s)` (L449–453,
L731–734); `Graph(W_p, n)` is the graph on `{0, …, n-1}` sampled from the Brownian cographon `W_p`
built from `(e, s)` at `U 0, …, U (n-1)`. The source asks for independence of `W_p` (L733); `W_p`
is a function of `(e, s)`, and independence of `(e, s)` gives `Graph(W_p, n)` its source law
(sampling from the representative). `LCL = cliqueNum`, `LIN = indepNum`. -/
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
              (n : ℝ) ^ β)}) atTop (𝓝 0)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LISPowerLaw.Impl.thm_upper_lower_graphons p hp0 hp1 P e s U he_meas he hs hU hes hU_ind
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LISPowerLaw

end
-- FROZEN_ANCHOR_SUFFIX_END
