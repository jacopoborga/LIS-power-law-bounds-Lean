module

public import Mathlib
public import LISPowerLaw.Frozen.D113_positiveSplitSiblingPiece
public import LISPowerLaw.Frozen.D193_IsSubordinatorWithDriftAndLevyMeasure
public import LISPowerLaw.Frozen.D194_IsNonArithmeticLevyPair
public import LISPowerLaw.Frozen.D195_NotDiscardedAbove
public import LISPowerLaw.Proofs.Paper.Literal.Cor5_6

/-! Provider of `LISPowerLaw.Paper.cor5_6_key_estimates` (frozen in `LISPowerLaw/Frozen/T203_cor5_6_key_estimates.lean`). This module must never import the
frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

-- The binders occur only in the copied statement, so the unused-variable lint is meaningless here.
set_option linter.unusedVariables false in
/-- Provider: the statement is proved in landed code as `LISPowerLaw.Proofs.Paper.Literal.cor5_6_key_estimates`. -/
theorem cor5_6_key_estimates (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ r : Set.Ioo (1 / 2 : ℝ) 1, ∃ δ : Set.Ioi (0 : ℝ),
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
      (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
      (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
      (hes : IndepFun (fun ω t => e ω t) s P)
      (hU : HasLaw U (volume : Measure I) P)
      (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
      (η : Ω → I → Set I) (hη : ∀ ω, IsDiscardingRule (e ω) (s ω) (η ω))
      (hη_meas : MeasurableSet[(MeasurableSpace.comap
        (fun ω => ((fun t => e ω t : I → ℝ), s ω)) inferInstance).prod inferInstance]
        {q : Ω × (I × I) | q.2.2 ∈ η q.1 q.2.1}),
      ∀ ε : Set.Ioo (0 : ℝ) 1,
        let m := ⌊(δ : ℝ) * Real.log (1 / (ε : ℝ))⌋₊
        P {ω | NotDiscardedUpTo (e ω) (s ω) (η ω) r (U ω) m} ≤
            ENNReal.ofReal (2 * (ε : ℝ) ^ lambdaUpper ⟨p, hp0, hp1⟩) ∧
          P {ω | (volume (balancedCell (e ω) (s ω) r (U ω) m)).toReal < (ε : ℝ)} ≤
            ENNReal.ofReal (2 * (ε : ℝ) ^ lambdaUpper ⟨p, hp0, hp1⟩) :=

  by apply LISPowerLaw.Proofs.Paper.Literal.cor5_6_key_estimates <;> assumption

end LISPowerLaw.Impl

end
