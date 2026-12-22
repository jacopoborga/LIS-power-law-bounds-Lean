module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Frozen.D181_IsAbsorbedPositiveSelfSimilarMarkov
public import LISPowerLaw.Impl.lem2_2_independent_law

/-! Frozen anchor `LISPowerLaw.Paper.lem2_2_independent_law`. Do not edit: hashed in the frozen manifest. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace LISPowerLaw.Paper

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Lemma 2.2, L741–746, independence number at p and LIS at 1 − p. -/
theorem lem2_2_independent_law (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw (fun ω i => U i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (e' : Ω' → C(I, ℝ)) (s' : Ω' → ℕ → Sign) (M' : Ω' → ProbabilityMeasure (I × I))
    (Z' : ℕ → Ω' → I × I)
    (he'_meas : ∀ t : I, Measurable fun ω => e' ω t) (he' : IsBrownianExcursion e' P')
    (hs' : HasLaw s' (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus
      (⟨1 - (p : ℝ), sub_nonneg.mpr hp1.le, sub_le_self 1 hp0.le⟩ : I)) P')
    (hes' : IndepFun (fun ω t => e' ω t) s' P')
    (hM'_meas : Measurable[_, borel _] M')
    (hM' : ∀ᵐ ω ∂P', (M' ω : Measure (I × I)) = sepPermuton (e' ω) (s' ω))
    (hZ'_meas : ∀ i, Measurable (Z' i)) (hZ' : IsCondIIDSample P' M' Z')
    (n : ℕ) :
    IdentDistrib
      (fun ω => (sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω).indepNum)
      (fun ω => permLIS (inducedPerm fun i : Fin n => Z' i ω)) P P' :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LISPowerLaw.Impl.lem2_2_independent_law p hp0 hp1 P e s U he_meas he hs hU hes hU_ind P' e' s' M' Z' he'_meas he' hs' hes' hM'_meas hM' hZ'_meas hZ' n
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LISPowerLaw.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
