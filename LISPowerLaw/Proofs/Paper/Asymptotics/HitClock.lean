module

public import LISPowerLaw.Proofs.KillingEstimates.FirstMomentEstimate
public import LISPowerLaw.Frozen.T154_prop_first_moment_estimate

/-!
Transport the infimum of physical crossings through the inverse clock.
An area strictly above the hitting height contains a physical crossing below
the endpoint. This avoids requiring a strict crossing at the infimum itself.
Then identify the selected path on the survival event.
-/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw KillingEstimates
open scoped unitInterval ENNReal NNReal

theorem tagged_hitting_clock_eq_firstPassageTime
    (e : C(I, ℝ)) (t : I) (ε : Set.Ioi (0 : ℝ))
    (hHit0 : 0 ≤ taggedHittingTime e t ε)
    (hHitEnd : taggedHittingTime e t ε < e t)
    (hξmono : Monotone (fun u => (taggedLampertiXi e t u).toReal))
    (hξnonneg : ∀ u, 0 ≤ (taggedLampertiXi e t u).toReal)
    (hFragment : ∀ h (hh : 0 ≤ h), h < e t →
      taggedFragmentLength e t h = Real.exp (-(taggedLampertiXi e t
        (lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal) ⟨h, hh⟩).toNNReal).toReal)) :
    lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal)
      ⟨taggedHittingTime e t ε, hHit0⟩ =
    firstPassageTime (fun u => (taggedLampertiXi e t u).toReal) (-Real.log (ε : ℝ)) := by
  refine le_antisymm (tagged_hitting_clock_le_firstPassageTime e t ε hHit0 hHitEnd
    hξmono hξnonneg hFragment) ?_
  let ξ := fun u => (taggedLampertiXi e t u).toReal
  unfold lampertiTimeChange
  refine le_iInf₂ fun u hu => ?_
  let A := ∫⁻ r in Set.Ioc (0 : ℝ) u, ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2))
  have hfin : A ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lampertiArea_le_time ξ u hξnonneg)
  have hlt : taggedHittingTime e t ε < A.toReal := by
    rw [← ENNReal.toReal_ofReal hHit0]
    exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin).mpr hu.2
  obtain ⟨h, hh, hsmall, hb⟩ := (taggedHittingTime_lt_iff_exists_height e t ε _).mp
    (lt_min hlt hHitEnd)
  have ha : ENNReal.ofReal h < A := by
    nth_rw 1 [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (hh.trans (lt_min_iff.mp hb).1)).mpr
      (lt_min_iff.mp hb).1
  have hle := lampertiTimeChange_le_of_area_gt ξ ⟨h, hh.le⟩ u hu.1 ha
  rw [hFragment h hh.le (lt_min_iff.mp hb).2] at hsmall
  exact (firstPassageTime_le_of_strict_crossing ξ _ _ (ne_top_of_le_ne_top
    ENNReal.coe_ne_top hle) (lampertiTimeChange_pos_of_nonneg ξ _ hh hξnonneg)
    ((exp_neg_lt_iff_neg_log_lt ε.2).mp hsmall)).trans hle

theorem ae_tagged_first_moment_integrand_eq_selected_passage
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P)
    (ε : Set.Ioi (0 : ℝ)) (ζ : ℝ) :
    ∀ᵐ ω ∂P,
      (if (taggedHittingTime (e ω) (U ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (U ω) then
        taggedFragmentLength (e ω) (U ω)
          (taggedHittingTime (e ω) (U ω) ε) ^ ζ else 0) =
      if firstPassageTime (fun u =>
          (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
            {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal)
          (-Real.log ε) <
          markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
            {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} then
        Real.exp (-ζ * (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
          {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus}
          (firstPassageTime (fun u =>
            (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
              {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal)
            (-Real.log ε)).toNNReal).toReal) else 0 := by
  have h119 := Gates.prop2_3_law_tagged P e U he_meas he hU
    (hUind.comp measurable_id measurable_fst).symm
  filter_upwards [ae_tagged_first_moment_integrand_eq_selected_clock_integrand_of_gates
    P p hp0 hp1 e s U he_meas he hs hes hU hUind ε ζ (@Gates.prop2_3_law_tagged)
    (@Gates.taggedMarkedJumps_poisson) (@Gates.taggedKilling_firstTime),
    ae_tagged_survival_selected_passage_time_eq_of_gates P p hp0 hp1 e s U he_meas he
      hs hes hU hUind ε (@Gates.prop2_3_law_tagged) (@Gates.taggedMarkedJumps_poisson)
      (@Gates.taggedKilling_firstTime),
    ae_taggedSurvival_iff_selectedPassage_of_gates P p hp0 hp1 e s U he_meas he
      hs hes hU hUind ε (@Gates.prop2_3_law_tagged) (@Gates.taggedMarkedJumps_poisson)
      (@Gates.taggedKilling_firstTime),
    ae_regular_uniform_tag_of_process_independence P e s U he_meas he hU hUind,
    h119.1, h119.2.1.2.1, h119.2.2] with ω hval htime hsurv hreg hfin hmono hfrag
  rw [hval]
  split
  · next h =>
    have hend := taggedHittingTime_lt_endpoint_of_regular (e ω) (U ω) hreg
      (positive_tag_of_taggedLampertiXi_finite _ _ hfin) ε
    rw [tagged_hitting_clock_eq_firstPassageTime (e ω) (U ω) ε (taggedHittingTime_nonneg _ _ _) (by exact_mod_cast hend) hmono.2.1
      (taggedLampertiXi_toReal_nonneg _ _) (fun a ha h => (hfrag a ha h).2),
      htime (hsurv.mpr h)]
  · rfl

end LISPowerLaw.Proofs.Paper.Asymptotics

end
