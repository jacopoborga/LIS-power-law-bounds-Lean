module

public import Mathlib
public import LISPowerLaw.Frozen.D113_positiveSplitSiblingPiece
public import LISPowerLaw.Frozen.D193_IsSubordinatorWithDriftAndLevyMeasure
public import LISPowerLaw.Frozen.D194_IsNonArithmeticLevyPair
public import LISPowerLaw.Frozen.D195_NotDiscardedAbove
public import LISPowerLaw.Impl.prop5_1_discarding_bound

/-! Frozen anchor `LISPowerLaw.Paper.prop5_1_discarding_bound`. Do not edit: hashed in the frozen manifest. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace LISPowerLaw.Paper

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Proposition 5.1, L1411–1416, for the event of (5.2). -/
theorem prop5_1_discarding_bound (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (η : Ω → I → Set I) (hη : ∀ ω, IsDiscardingRule (e ω) (s ω) (η ω))
    (hη_meas : MeasurableSet[(MeasurableSpace.comap
      (fun ω => ((fun t => e ω t : I → ℝ), s ω)) inferInstance).prod inferInstance]
      {q : Ω × (I × I) | q.2.2 ∈ η q.1 q.2.1}) :
    ∀ ε : Set.Ioo (0 : ℝ) 1,
      P {ω | NotDiscardedAbove (e ω) (s ω) (η ω) (U ω) ε} ≤
        ENNReal.ofReal (3 * (ε : ℝ) ^ lambdaUpper ⟨p, hp0, hp1⟩) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LISPowerLaw.Impl.prop5_1_discarding_bound p hp0 hp1 P e s U he_meas he hs hes hU hU_ind η hη hη_meas
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LISPowerLaw.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
