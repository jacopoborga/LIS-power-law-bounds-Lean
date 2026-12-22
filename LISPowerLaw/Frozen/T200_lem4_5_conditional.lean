module

public import Mathlib
public import LISPowerLaw.Frozen.D113_positiveSplitSiblingPiece
public import LISPowerLaw.Frozen.D193_IsSubordinatorWithDriftAndLevyMeasure
public import LISPowerLaw.Frozen.D194_IsNonArithmeticLevyPair
public import LISPowerLaw.Frozen.D195_NotDiscardedAbove
public import LISPowerLaw.Impl.lem4_5_conditional

/-! Frozen anchor `LISPowerLaw.Paper.lem4_5_conditional`. Do not edit: hashed in the frozen manifest. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace LISPowerLaw.Paper

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Lemma 4.5, recommended candidate B (E-18). Condition only when the event has positive probability. -/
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LISPowerLaw.Impl.lem4_5_conditional p hp0 hp1 P e s T V he_meas he hs hes hT hTind hV hTV
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LISPowerLaw.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
