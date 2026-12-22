module

public import Mathlib
public import LISPowerLaw.Frozen.D113_positiveSplitSiblingPiece
public import LISPowerLaw.Frozen.D193_IsSubordinatorWithDriftAndLevyMeasure
public import LISPowerLaw.Frozen.D194_IsNonArithmeticLevyPair
public import LISPowerLaw.Frozen.D195_NotDiscardedAbove
public import LISPowerLaw.Proofs.Paper.Literal.Prop6_1

/-! Provider of `LISPowerLaw.Paper.prop6_1_convergence_in_probability` (frozen in `LISPowerLaw/Frozen/T204_prop6_1_convergence_in_probability.lean`). This module must never import the
frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Provider: the statement is proved in landed code as `LISPowerLaw.Proofs.Paper.Literal.prop6_1_convergence_in_probability`. -/
theorem prop6_1_convergence_in_probability (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (M : Ω → ProbabilityMeasure (I × I))
    (Z : ℕ → Ω → I × I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hM_meas : Measurable[_, borel _] M)
    (hM : ∀ᵐ ω ∂P, (M ω : Measure (I × I)) = sepPermuton (e ω) (s ω))
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ : IsCondIIDSample P M Z) :
    ∀ β > betaStar ⟨p, hp0, hp1⟩,
      TendstoInMeasure P
        (fun (n : ℕ) (ω : Ω) =>
          (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) / (n : ℝ) ^ β)
        atTop (fun _ => (0 : ℝ)) :=

  by apply LISPowerLaw.Proofs.Paper.Literal.prop6_1_convergence_in_probability <;> assumption

end LISPowerLaw.Impl

end
