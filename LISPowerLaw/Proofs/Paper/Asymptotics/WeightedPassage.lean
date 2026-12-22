module

public import LISPowerLaw.Proofs.Paper.Asymptotics.HitClock
public import LISPowerLaw.Proofs.Paper.Asymptotics.Survival
public import LISPowerLaw.Proofs.KillingEstimates.SelectedMeasureIntegral

/-!
Use the joint independence of the passage time and passage weight from killing
to integrate out the killing time. Apply Lemma 2.5 and change to physical cutoffs.
-/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw KillingEstimates
open scoped unitInterval ENNReal NNReal

noncomputable def momentValue (e : C(I, ℝ)) (s : ℕ → Sign) (U : I)
    (ε : Set.Ioi (0 : ℝ)) (ζ : ℝ) : ℝ :=
  if (taggedHittingTime e U ε : EReal) < taggedKillingHeight e s U then
    taggedFragmentLength e U (taggedHittingTime e U ε) ^ ζ else 0

theorem momentValue_nonneg (e : C(I, ℝ)) (s : ℕ → Sign) (U : I)
    (ε : Set.Ioi (0 : ℝ)) (ζ : ℝ) : 0 ≤ momentValue e s U ε ζ :=
  ite_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) le_rfl

theorem weightedPassage
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P)
    (ζ : ℝ) (hζ : 0 ≤ ζ) :
    ∃ c : ℝ, 0 < c ∧ Asymptotics.IsEquivalent atBot
      (fun ε => ∫ ω, momentValue (e ω) (s ω) (U ω) ε ζ ∂P)
      (fun ε => c * (ε : ℝ) ^ (ζ + lambdaLower ⟨p, hp0, hp1⟩)) := by
  let q : Set.Ioo (0 : ℝ) 1 := ⟨p, hp0, hp1⟩
  let a := 2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)
  let η : ℝ≥0 → Ω → ℝ := fun u ω =>
    (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
      {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal
  let T := fun ω => markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
    {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}
  have hSub : IsSubordinatorWithLevyMeasure η P (levyMeasureSelected q) :=
    (Gates.taggedXi_selected_killing P p hp0 hp1 e s U he_meas he hs hes hU hUind.symm).1
  have hEta : IsSubordinatorWithDriftAndLevyMeasure η P 0 (levyMeasureSelected q) := by
    refine ⟨hSub.1, hSub.2.1, ⟨hSub.2.2.1, hSub.2.2.2.1⟩, ?_⟩
    intro t z hz
    simpa using hSub.2.2.2.2 t z hz
  obtain ⟨hν, hval, hderiv⟩ := selected_subordinator_T127_data q
  have hstar := (lambdaLower_spec q).choose.1
  have hL := Lemma25Exact.lem2_5_asymptotics P η 0 (levyMeasureSelected q) hEta
    (selectedLevy_nonArithmetic q hν) hν a (lambdaLower q)
    (by dsimp [a]; have := sub_pos.mpr hp1; positivity) hstar
    (selected_levy_exponential_moment_integrable q) (by simpa [a, q] using hval) hderiv
  obtain ⟨c, hc, hlim⟩ := hL.1 ζ hζ
  refine ⟨c, hc.1, ((hlim.comp_tendsto tendsto_neg_log_cutoff).congr_left ?_).congr_right ?_⟩
  · filter_upwards [tendsto_neg_log_cutoff.eventually (eventually_gt_atTop 0)] with ε hε
    let x := -Real.log (ε : ℝ)
    have hx : 0 < x := hε
    let X := fun ω => firstPassageTime (fun u => η u ω) x
    let W := fun ω => ENNReal.ofReal (Real.exp (-ζ * η (X ω).toNNReal ω))
    have hX := aemeasurable_firstPassageTime_of_subordinator P η _ x hSub
    have hf := Lemma25.firstPassage_finite_ae P η _ hSub hν x
    have hfinite : ∀ᵐ ω ∂P, X ω ≠ ⊤ := by
      rw [ae_iff]
      simpa [X] using hf
    have hW : AEMeasurable W P :=
      ((aemeasurable_subordinator_value_at_firstPassageTime P η _ x hx hSub hf).const_mul
        (-ζ)).exp.ennreal_ofReal
    have hk := Gates.taggedKilling_firstTime P p hp0 hp1 e s U he_meas he hs hes hU hUind.symm
    have hfac := weighted_cut_integral_independent_exponential_ennreal P X W T a hX hW
      (selectedKilling_measurable P p hp0 hp1 e s U he_meas he hs hes hU hUind)
      hfinite (indepFun_firstPassage_weight_of_indep_path P η _ T x ζ hx hSub hf hk.2.2)
      hk.2.1
    let Z := fun ω => Real.exp (-a * (X ω).toReal - ζ * η (X ω).toNNReal ω)
    let Y := fun ω => momentValue (e ω) (s ω) (U ω) ε ζ
    have hZ : Integrable Z P := (hL.2 ζ ((neg_lt_zero.mpr hstar).trans_le hζ) x hx).1
    have hY : Integrable Y P := (Gates.W2.prop_first_moment_estimate P p hp0 hp1 e s U
      he_meas he hs hes hU hUind ζ hζ).1 ε
    have hZ0 : 0 ≤ᵐ[P] Z := ae_of_all _ fun _ => (Real.exp_pos _).le
    have hY0 : 0 ≤ᵐ[P] Y := ae_of_all _ fun _ => momentValue_nonneg _ _ _ _ _
    apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hZ0)
      (integral_nonneg_of_ae hY0)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hZ hZ0, ofReal_integral_eq_lintegral_ofReal hY hY0]
    refine Eq.trans ?_ (hfac.symm.trans ?_)
    · apply lintegral_congr
      intro ω
      dsimp only [W, Z]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    · apply lintegral_congr_ae
      filter_upwards [ae_tagged_first_moment_integrand_eq_selected_passage P p hp0 hp1 e s U
        he_meas he hs hes hU hUind ε ζ] with ω hω
      dsimp only [Y, momentValue]
      rw [hω]
      change (if X ω < T ω then W ω else 0) = ENNReal.ofReal
        (if X ω < T ω then Real.exp (-ζ * η (X ω).toNNReal ω) else 0)
      split <;> simp [W]
  · filter_upwards with ε
    dsimp only [Function.comp_apply]
    rw [exp_neg_mul_neg_log_eq_rpow ε.2, add_comm ζ]

end LISPowerLaw.Proofs.Paper.Asymptotics

end
