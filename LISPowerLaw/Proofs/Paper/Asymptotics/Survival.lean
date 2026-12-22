module

public import LISPowerLaw.Proofs.KillingEstimates.FirstMomentEstimateBase
public import LISPowerLaw.Proofs.Paper.Asymptotics.JointLaw
public import LISPowerLaw.Proofs.Paper.Asymptotics.SelectedPassage
public import LISPowerLaw.Proofs.GateLemmas.InfrastructureW2
public import LISPowerLaw.Frozen.T153_prop_estimate_killing

/-!
First change the passage level to the negative logarithm of the cutoff.
Compute survival on the space of T36, then transfer the entire survival function
by equality of joint laws. T153 supplies the bound at arbitrary cutoffs.
-/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw

theorem tendsto_neg_log_cutoff :
    Tendsto (fun ε : Set.Ioi (0 : ℝ) => -Real.log ε) atBot atTop := by
  exact tendsto_neg_atBot_atTop.comp
    ((tendsto_comp_coe_Ioi_atBot (f := Real.log)).mpr Real.tendsto_log_nhdsGT_zero)

-- The frozen universal quantifier names the hypotheses used in the proof.
set_option linter.unusedVariables false in
/-- Proposition 3.1, L930–942. The same constant works in every realization at p. -/
theorem prop3_1_asymptotics (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
      (he_meas : ∀ t : I, Measurable fun ω => e ω t)
      (he : IsBrownianExcursion e P)
      (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
      (hes : IndepFun (fun ω t => e ω t) s P)
      (hU : HasLaw U (volume : Measure I) P)
      (hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P),
      let survival := fun ε : Set.Ioi (0 : ℝ) => P {ω |
        (taggedHittingTime (e ω) (U ω) ε : EReal) < taggedKillingHeight (e ω) (s ω) (U ω)}
      (∀ ε, survival ε ≤ ENNReal.ofReal ((ε : ℝ) ^ lambdaLower ⟨p, hp0, hp1⟩)) ∧
      Asymptotics.IsEquivalent atBot (fun ε => (survival ε).toReal)
        (fun ε => c * (ε : ℝ) ^ lambdaLower ⟨p, hp0, hp1⟩) := by
  obtain ⟨Ω₀, m₀, Q, f, r, V, hQ, hm, hf, hr, hV, hi, hj, _⟩ :=
    exists_brownianCographon_setup p hp0 hp1
  obtain ⟨hV₀, hind⟩ := (GateLemmas.sample_marginals Q f r V hV hj).1 0
  obtain ⟨c, hc, hlim⟩ := selectedPassage_isEquivalent Q p hp0 hp1 f r (V 0)
    hm hf hr hi hV₀ hind
  refine ⟨c, hc, ?_⟩
  intro Ω m P hP e s U he_meas he hs hes hU hUind
  refine ⟨(Gates.W2.prop_estimate_killing P p hp0 hp1 e s U he_meas he hs hes hU hUind).1, ?_⟩
  refine ((hlim.comp_tendsto tendsto_neg_log_cutoff).congr_left ?_).congr_right ?_
  · filter_upwards with ε
    have htransfer := taggedSurvival_measure_eq_of_same_parameter p hp0 hp1
      f r (V 0) e s U hm he_meas hf he hr hs hi hes hV₀ hU hind hUind ε
    rw [KillingEstimates.taggedSurvival_measure_eq_selectedPassage_of_gates
      Q p hp0 hp1 f r (V 0) hm hf hr hi hV₀ hind ε (@Gates.prop2_3_law_tagged)
      (@Gates.taggedMarkedJumps_poisson) (@Gates.taggedKilling_firstTime)] at htransfer
    exact congrArg ENNReal.toReal htransfer
  · filter_upwards with ε
    exact congrArg (c * ·) (KillingEstimates.exp_neg_mul_neg_log_eq_rpow ε.2)

end LISPowerLaw.Proofs.Paper.Asymptotics

end
