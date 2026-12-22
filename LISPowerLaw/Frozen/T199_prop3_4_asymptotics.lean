module

public import Mathlib
public import LISPowerLaw.Frozen.D113_positiveSplitSiblingPiece
public import LISPowerLaw.Frozen.D193_IsSubordinatorWithDriftAndLevyMeasure
public import LISPowerLaw.Frozen.D194_IsNonArithmeticLevyPair
public import LISPowerLaw.Frozen.D195_NotDiscardedAbove
public import LISPowerLaw.Impl.prop3_4_asymptotics

/-! Frozen anchor `LISPowerLaw.Paper.prop3_4_asymptotics`. Do not edit: hashed in the frozen manifest. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace LISPowerLaw.Paper

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Proposition 3.4, L1015–1022. Both tags see the same signed excursion. -/
theorem prop3_4_asymptotics (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
      (_he_meas : ∀ t : I, Measurable fun ω => e ω t)
      (_he : IsBrownianExcursion e P)
      (_hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
      (_hes : IndepFun (fun ω t => e ω t) s P)
      (_hU : HasLaw U (volume : Measure I) P)
      (_hV : HasLaw V (volume : Measure I) P)
      (_hUV : IndepFun U V P)
      (_hUVind : IndepFun (fun ω => (U ω, V ω))
        (fun ω => ((fun t => e ω t), s ω)) P),
      Asymptotics.IsEquivalent atBot
        (fun ε : Set.Ioi (0 : ℝ) => (P {ω |
          (taggedHittingTime (e ω) (U ω) ε : EReal) < taggedKillingHeight (e ω) (s ω) (U ω) ∧
          (taggedHittingTime (e ω) (V ω) ε : EReal) < taggedKillingHeight (e ω) (s ω) (V ω)}).toReal)
        (fun ε => c * (ε : ℝ) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LISPowerLaw.Impl.prop3_4_asymptotics p hp0 hp1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LISPowerLaw.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
