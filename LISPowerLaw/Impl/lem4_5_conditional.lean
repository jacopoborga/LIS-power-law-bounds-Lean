module

public import Mathlib
public import LISPowerLaw.Frozen.D113_positiveSplitSiblingPiece
public import LISPowerLaw.Frozen.D193_IsSubordinatorWithDriftAndLevyMeasure
public import LISPowerLaw.Frozen.D194_IsNonArithmeticLevyPair
public import LISPowerLaw.Frozen.D195_NotDiscardedAbove
public import LISPowerLaw.Proofs.Paper.Literal.Lem4_5

/-! Provider of `LISPowerLaw.Paper.lem4_5_conditional` (frozen in `LISPowerLaw/Frozen/T200_lem4_5_conditional.lean`). This module must never import the
frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Provider: the statement is proved in landed code as `LISPowerLaw.Proofs.Paper.Literal.lem4_5_conditional`. -/
theorem lem4_5_conditional (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (T : Ω → I) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hT : HasLaw T (volume : Measure I) P)
    (hTind : IndepFun T (fun ω => ((fun t => e ω t : I → ℝ), s ω)) P)
    (hV : HasLaw (fun ω i => V i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hTV : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω, T ω)) (fun ω i => V i ω) P) :
    ∀ δ : Set.Ioi (0 : ℝ),
      let A := {ω | positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤}
      0 < P A → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n →
        1 - c₁ * Real.exp (-c₂ * (n : ℝ)) ≤
          (ProbabilityTheory.cond P A {ω | (δ : ℝ) * (n : ℝ) / 3 ≤ min
            (Set.ncard {i : Fin n | V i ω ∈ positiveSplitTagPiece (e ω) (s ω) (T ω) δ} : ℝ)
            (Set.ncard {i : Fin n | V i ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ} :
              ℝ)}).toReal :=

  by apply LISPowerLaw.Proofs.Paper.Literal.lem4_5_conditional <;> assumption

end LISPowerLaw.Impl

end
