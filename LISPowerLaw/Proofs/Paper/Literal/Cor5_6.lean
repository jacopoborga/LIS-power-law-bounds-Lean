module

public import Mathlib
public import LISPowerLaw.Frozen.T129_sup_delta_beta_attained
public import LISPowerLaw.Frozen.T135_cor_key_estimates_survival
public import LISPowerLaw.Frozen.T136_cor_key_estimates_fragment

/-! Literal export of Corollary 5.6 from the common attaining pair. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Literal

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

set_option linter.unusedVariables false in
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
            ENNReal.ofReal (2 * (ε : ℝ) ^ lambdaUpper ⟨p, hp0, hp1⟩) := by
  obtain ⟨β₀, δ, hatt⟩ := LISPowerLaw.Gates.W3.sup_delta_beta_attained ⟨p, hp0, hp1⟩
  refine ⟨expNeg β₀, δ, ?_⟩
  · intro Ω _ P _ e s U he_meas he hs hes hU hU_ind η hη hη_meas ε
    have hfirst := LISPowerLaw.Gates.W3.cor_key_estimates_survival p hp0 hp1 P e s U
      he_meas he hs hes hU hU_ind η hη hη_meas β₀ δ hatt ε.1 ε.2.1 ε.2.2
    have hsecond := LISPowerLaw.Gates.W3.cor_key_estimates_fragment p hp0 hp1 P e s U
      he_meas he hs hes hU hU_ind β₀ δ hatt ε.1 ε.2.1 ε.2.2
    exact And.intro hfirst hsecond

end LISPowerLaw.Proofs.Paper.Literal

end
