module

public import Mathlib
public import LISPowerLaw.Frozen.D113_positiveSplitSiblingPiece
public import LISPowerLaw.Frozen.D193_IsSubordinatorWithDriftAndLevyMeasure
public import LISPowerLaw.Frozen.D194_IsNonArithmeticLevyPair
public import LISPowerLaw.Frozen.D195_NotDiscardedAbove
public import LISPowerLaw.Impl.cor5_6_key_estimates

/-! Frozen anchor `LISPowerLaw.Paper.cor5_6_key_estimates`. Do not edit: hashed in the frozen manifest. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace LISPowerLaw.Paper

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Corollary 5.6, L1594–1610. One pair for both bounds, uniform in the rule (E-14, E-15). -/
theorem cor5_6_key_estimates (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ r : Set.Ioo (1 / 2 : ℝ) 1, ∃ δ : Set.Ioi (0 : ℝ),
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
      (_he_meas : ∀ t : I, Measurable fun ω => e ω t) (_he : IsBrownianExcursion e P)
      (_hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
      (_hes : IndepFun (fun ω t => e ω t) s P)
      (_hU : HasLaw U (volume : Measure I) P)
      (_hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
      (η : Ω → I → Set I) (_hη : ∀ ω, IsDiscardingRule (e ω) (s ω) (η ω))
      (_hη_meas : MeasurableSet[(MeasurableSpace.comap
        (fun ω => ((fun t => e ω t : I → ℝ), s ω)) inferInstance).prod inferInstance]
        {q : Ω × (I × I) | q.2.2 ∈ η q.1 q.2.1}),
      ∀ ε : Set.Ioo (0 : ℝ) 1,
        let m := ⌊(δ : ℝ) * Real.log (1 / (ε : ℝ))⌋₊
        P {ω | NotDiscardedUpTo (e ω) (s ω) (η ω) r (U ω) m} ≤
            ENNReal.ofReal (2 * (ε : ℝ) ^ lambdaUpper ⟨p, hp0, hp1⟩) ∧
          P {ω | (volume (balancedCell (e ω) (s ω) r (U ω) m)).toReal < (ε : ℝ)} ≤
            ENNReal.ofReal (2 * (ε : ℝ) ^ lambdaUpper ⟨p, hp0, hp1⟩) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LISPowerLaw.Impl.cor5_6_key_estimates p hp0 hp1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LISPowerLaw.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
