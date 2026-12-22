module

public import LISPowerLaw.Proofs.Paper.Asymptotics.WeightedPassage

/-!
Realize the weighted limit on the sample space of T36. The payoff is measurable
under the common state law, so both expectations are integrals against this law.
Use T154 for integrability and the all-cutoff estimate.
-/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw

theorem moment_integral_map
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (p : I) (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw U (volume : Measure I) P)
    (ε : Set.Ioi (0 : ℝ)) (ζ : ℝ) (hζ : 0 ≤ ζ) :
    (∫ ω, momentValue (e ω) (s ω) (U ω) ε ζ ∂P) =
      ∫ z, momentValue z.1.1 z.1.2 z.2 ε ζ ∂P.map (fun ω => ((e ω, s ω), U ω)) := by
  let X := fun ω => ((e ω, s ω), U ω)
  have hX : AEMeasurable X P :=
    (((ContinuousMap.measurable_iff_eval.mpr he_meas).aemeasurable).prodMk
      hs.aemeasurable).prodMk hU.aemeasurable
  let μ := P.map X
  have hsign : HasLaw (fun z => z.1.2)
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) μ := by
    refine ⟨measurable_fst.snd.aemeasurable, ?_⟩
    exact (measurable_fst.snd.aemeasurable.map_map_of_aemeasurable hX).trans hs.map_eq
  have htag : HasLaw Prod.snd (volume : Measure I) μ := by
    refine ⟨measurable_snd.aemeasurable, ?_⟩
    exact (measurable_snd.aemeasurable.map_map_of_aemeasurable hX).trans hU.map_eq
  have h := KillingEstimates.aemeasurable_tagged_first_moment_integrand μ
    (fun z => z.1.1) _ _ p (fun t => (continuous_eval_const t).measurable.comp
      measurable_fst.fst) hsign htag ε ζ hζ
  exact (hasLaw_map hX).integral_comp h.aestronglyMeasurable

theorem indep_continuous_state {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : Ω → C(I, ℝ)} {s : Ω → ℕ → Sign} {U : Ω → I}
    (h : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P) :
    IndepFun (fun ω => (e ω, s ω)) U P := by
  change Indep ((inferInstance : MeasurableSpace (C(I, ℝ) × (ℕ → Sign))).comap
    (fun ω => (e ω, s ω))) ((inferInstance : MeasurableSpace I).comap U) P
  rw [LawTransfer.comap_excursionSign_eq_raw]
  exact h.symm

-- The frozen universal quantifier names the hypotheses used in the proof.
set_option linter.unusedVariables false in
/-- Proposition 3.3, L978–993, with the printed scope of ζ (E-23). -/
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
        (∫ ω, Y ε ω ∂P) ≤ (ε : ℝ) ^ (ζ + lambdaLower ⟨p, hp0, hp1⟩)) := by
  obtain ⟨Ω₀, m₀, Q, f, r, V, hQ, hm, hf, hr, hV, hi, hj, _⟩ :=
    exists_brownianCographon_setup p hp0 hp1
  obtain ⟨hV₀, hind⟩ := (GateLemmas.sample_marginals Q f r V hV hj).1 0
  obtain ⟨c, hc, hlim⟩ := weightedPassage Q p hp0 hp1 f r (V 0)
    hm hf hr hi hV₀ hind ζ hζ
  refine ⟨c, hc, ?_⟩
  intro Ω m P hP e s U he_meas he hs hes hU hUind
  obtain ⟨hint, _, _, _, hub⟩ := Gates.W2.prop_first_moment_estimate P p hp0 hp1 e s U
    he_meas he hs hes hU hUind ζ hζ
  refine ⟨hint, hlim.congr_left ?_, hub⟩
  have hLaw := excursionSignTag_law_eq f r (V 0) e s U hf he hm he_meas hr hs hi hes
    hV₀ hU (indep_continuous_state hind) (indep_continuous_state hUind)
  filter_upwards with ε
  refine (moment_integral_map Q p f r (V 0) hm hr hV₀ ε ζ hζ).trans ?_
  rw [hLaw]
  exact (moment_integral_map P p e s U he_meas hs hU ε ζ hζ).symm

end LISPowerLaw.Proofs.Paper.Asymptotics

end
