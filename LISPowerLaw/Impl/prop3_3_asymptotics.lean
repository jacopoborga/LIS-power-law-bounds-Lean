module

public import Mathlib
public import LISPowerLaw.Frozen.D113_positiveSplitSiblingPiece
public import LISPowerLaw.Frozen.D193_IsSubordinatorWithDriftAndLevyMeasure
public import LISPowerLaw.Frozen.D194_IsNonArithmeticLevyPair
public import LISPowerLaw.Frozen.D195_NotDiscardedAbove
public import LISPowerLaw.Proofs.Paper.Asymptotics.FirstMoment

/-! Provider of `LISPowerLaw.Paper.prop3_3_asymptotics` (frozen in `LISPowerLaw/Frozen/T198_prop3_3_asymptotics.lean`). This module must never import the
frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

-- The binders occur only in the copied statement, so the unused-variable lint is meaningless here.
set_option linter.unusedVariables false in
/-- Provider: the statement is proved in landed code as `LISPowerLaw.Proofs.Paper.Asymptotics.prop3_3_asymptotics`. -/
theorem prop3_3_asymptotics (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (ζ : ℝ) (hζ : 0 ≤ ζ) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
      (he_meas : ∀ t : I, Measurable fun ω => e ω t)
      (he : IsBrownianExcursion e P)
      (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
      (hes : IndepFun (fun ω t => e ω t) s P)
      (hU : HasLaw U (volume : Measure I) P)
      (hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P),
      let Y := fun (ε : Set.Ioi (0 : ℝ)) (ω : Ω) =>
        if (taggedHittingTime (e ω) (U ω) ε : EReal) < taggedKillingHeight (e ω) (s ω) (U ω)
        then taggedFragmentLength (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) ^ ζ else 0
      (∀ ε, Integrable (Y ε) P) ∧
      Asymptotics.IsEquivalent atBot (fun ε => ∫ ω, Y ε ω ∂P)
        (fun ε => c * (ε : ℝ) ^ (ζ + lambdaLower ⟨p, hp0, hp1⟩)) ∧
      (-lambdaLower ⟨p, hp0, hp1⟩ < ζ → ∀ ε,
        (∫ ω, Y ε ω ∂P) ≤ (ε : ℝ) ^ (ζ + lambdaLower ⟨p, hp0, hp1⟩)) :=

  by apply LISPowerLaw.Proofs.Paper.Asymptotics.prop3_3_asymptotics <;> assumption

end LISPowerLaw.Impl

end
