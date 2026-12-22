module

public import Mathlib
public import LISPowerLaw.Frozen.D113_positiveSplitSiblingPiece
public import LISPowerLaw.Frozen.D193_IsSubordinatorWithDriftAndLevyMeasure
public import LISPowerLaw.Frozen.D194_IsNonArithmeticLevyPair
public import LISPowerLaw.Frozen.D195_NotDiscardedAbove
public import LISPowerLaw.Impl.prop3_1_asymptotics

/-! Frozen anchor `LISPowerLaw.Paper.prop3_1_asymptotics`. Do not edit: hashed in the frozen manifest. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace LISPowerLaw.Paper

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Proposition 3.1, L930–942. The same constant works in every realization at p. -/
theorem prop3_1_asymptotics (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
      (_he_meas : ∀ t : I, Measurable fun ω => e ω t)
      (_he : IsBrownianExcursion e P)
      (_hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
      (_hes : IndepFun (fun ω t => e ω t) s P)
      (_hU : HasLaw U (volume : Measure I) P)
      (_hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P),
      let survival := fun ε : Set.Ioi (0 : ℝ) => P {ω |
        (taggedHittingTime (e ω) (U ω) ε : EReal) < taggedKillingHeight (e ω) (s ω) (U ω)}
      (∀ ε, survival ε ≤ ENNReal.ofReal ((ε : ℝ) ^ lambdaLower ⟨p, hp0, hp1⟩)) ∧
      Asymptotics.IsEquivalent atBot (fun ε => (survival ε).toReal)
        (fun ε => c * (ε : ℝ) ^ lambdaLower ⟨p, hp0, hp1⟩) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LISPowerLaw.Impl.prop3_1_asymptotics p hp0 hp1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LISPowerLaw.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
