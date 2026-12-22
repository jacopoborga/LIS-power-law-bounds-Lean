module

public import LISPowerLaw.Proofs.Paper.Asymptotics.PairLimit

/-!
On the setup of T36 choose measurable representatives of the signs and
the first two tags. Apply the live-split limit and transfer its constant
to every realization by the second moment of surviving volume.
-/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw TwoTagBranching

-- The frozen universal quantifier names the hypotheses used in the proof.
set_option linter.unusedVariables false in
/-- Proposition 3.4, L1015–1022. Both tags see the same signed excursion. -/
theorem prop3_4_asymptotics (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
      (he_meas : ∀ t : I, Measurable fun ω => e ω t)
      (he : IsBrownianExcursion e P)
      (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
      (hes : IndepFun (fun ω t => e ω t) s P)
      (hU : HasLaw U (volume : Measure I) P)
      (hV : HasLaw V (volume : Measure I) P)
      (hUV : IndepFun U V P)
      (hUVind : IndepFun (fun ω => (U ω, V ω))
        (fun ω => ((fun t => e ω t), s ω)) P),
      Asymptotics.IsEquivalent atBot
        (fun ε : Set.Ioi (0 : ℝ) => (P {ω |
          (taggedHittingTime (e ω) (U ω) ε : EReal) < taggedKillingHeight (e ω) (s ω) (U ω) ∧
          (taggedHittingTime (e ω) (V ω) ε : EReal) < taggedKillingHeight (e ω) (s ω) (V ω)}).toReal)
        (fun ε => c * (ε : ℝ) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩)) := by
  obtain ⟨Ω₀, m₀, Q, f, r, W, hQ, hm, hf, hr, hW, hi, hj, _⟩ :=
    exists_brownianCographon_setup p hp0 hp1
  let r' := hr.aemeasurable.mk r
  have hrm : Measurable r' := hr.aemeasurable.measurable_mk
  have hrr : r =ᵐ[Q] r' := hr.aemeasurable.ae_eq_mk
  have hr' := hr.congr hrr.symm
  have hi' := hi.congr (EventuallyEq.refl _ _) hrr
  have hj' : IndepFun (fun ω => ((fun t => f ω t), r' ω)) (fun ω i => W i ω) Q :=
    hj.congr (by filter_upwards [hrr] with ω hω; rw [hω]) (EventuallyEq.refl _ _)
  obtain ⟨hMarg, hPair⟩ := GateLemmas.sample_marginals Q f r' W hW hj'
  obtain ⟨h01, h01ind⟩ := hPair 0 1 (by decide)
  obtain ⟨u, v, hum, hvm, _, _, hu, hv, huv, hind⟩ :=
    exists_measurable_twoTag_versions (W 0) (W 1) (hMarg 0).1 (hMarg 1).1 h01 h01ind
  obtain ⟨c, hc, hlim⟩ := measurable_pair_limit Q p hp0 hp1 f r' u v hm hf hr' hi'
    hu hv huv hind hrm hum hvm
  refine ⟨c, hc, ?_⟩
  intro Ω m P hP e s U V he_meas he hs hes hU hV hUV hUVind
  have hLaw := LawTransfer.excursionSign_law_eq f r' e s hf he hr' hs hi' hes
  apply hlim.congr_left
  filter_upwards with ε
  change (pairProb Q f r' u v ε).toReal = (pairProb P e s U V ε).toReal
  rw [pair_volume Q f r' u v hm hr'.aemeasurable hu hv huv hind ε,
    pair_volume P e s U V he_meas hs.aemeasurable hU hV hUV hUVind ε, hLaw]

end LISPowerLaw.Proofs.Paper.Asymptotics

end
