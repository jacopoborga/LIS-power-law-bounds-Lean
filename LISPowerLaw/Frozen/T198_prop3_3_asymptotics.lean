module

public import Mathlib
public import LISPowerLaw.Frozen.D113_positiveSplitSiblingPiece
public import LISPowerLaw.Frozen.D193_IsSubordinatorWithDriftAndLevyMeasure
public import LISPowerLaw.Frozen.D194_IsNonArithmeticLevyPair
public import LISPowerLaw.Frozen.D195_NotDiscardedAbove
public import LISPowerLaw.Impl.prop3_3_asymptotics

/-! Frozen anchor `LISPowerLaw.Paper.prop3_3_asymptotics`. Do not edit: hashed in the frozen manifest. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace LISPowerLaw.Paper

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Proposition 3.3, L978–993, with the printed scope of ζ (E-23). -/
theorem prop3_3_asymptotics (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (ζ : ℝ) (hζ : 0 ≤ ζ) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
      (_he_meas : ∀ t : I, Measurable fun ω => e ω t)
      (_he : IsBrownianExcursion e P)
      (_hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
      (_hes : IndepFun (fun ω t => e ω t) s P)
      (_hU : HasLaw U (volume : Measure I) P)
      (_hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P),
      let Y := fun (ε : Set.Ioi (0 : ℝ)) (ω : Ω) =>
        if (taggedHittingTime (e ω) (U ω) ε : EReal) < taggedKillingHeight (e ω) (s ω) (U ω)
        then taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) ^ ζ else 0
      (∀ ε, Integrable (Y ε) P) ∧
      Asymptotics.IsEquivalent atBot (fun ε => ∫ ω, Y ε ω ∂P)
        (fun ε => c * (ε : ℝ) ^ (ζ + lambdaLower ⟨p, hp0, hp1⟩)) ∧
      (-lambdaLower ⟨p, hp0, hp1⟩ < ζ → ∀ ε,
        (∫ ω, Y ε ω ∂P) ≤ (ε : ℝ) ^ (ζ + lambdaLower ⟨p, hp0, hp1⟩)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LISPowerLaw.Impl.prop3_3_asymptotics p hp0 hp1 ζ hζ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LISPowerLaw.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
