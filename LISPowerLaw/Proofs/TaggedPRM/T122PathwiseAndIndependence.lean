module

public import LISPowerLaw.Proofs.TaggedPRM.TP2
public import LISPowerLaw.Proofs.TaggedPRM.MarkedMeasurable
public import LISPowerLaw.Proofs.TaggedPRM.SelectedKillingIndependence
public import LISPowerLaw.Proofs.TaggedJumps.T120MarkedPRM
public import LISPowerLaw.Proofs.TaggedLaw.AssemblyLaw

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror LISPowerLaw.Proofs.TaggedJumps
open scoped unitInterval ENNReal NNReal

/-- T122's pathwise height/first-killing-time equivalence, almost surely. -/
theorem taggedKilling_firstTime_pathwise
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P) :
    ∀ᵐ ω ∂P, ∀ h : ℝ, ∀ hh : 0 ≤ h, h < e ω (U ω) →
      ((h : EReal) < taggedKillingHeight (e ω) (s ω) (U ω) ↔
        lampertiTimeChange (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal) ⟨h, hh⟩ <
          markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
            {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}) := by
  have hregular := LISPowerLaw.Proofs.Regularity.ae_localMin_strict_distinct he_meas he
  have hpositive := LISPowerLaw.Proofs.ExcursionRegularity.ae_pos_interior e he_meas he
  have htag := LISPowerLaw.Proofs.TagBranching.ae_tag_interior_and_positive
    P e U he_meas he hU
  have hfinite := LISPowerLaw.Proofs.TaggedLaw.prop2_3_law_tagged P e U he_meas he hU
    (hU_ind.comp measurable_fst measurable_id) |>.1
  have hpaths := LISPowerLaw.Proofs.TaggedLaw.ae_isLampertiPath_taggedFragmentLength
    P e U he_meas he hU
  filter_upwards [hregular, hpositive, htag, hfinite, hpaths] with ω hreg hpos htagω hfin hF
  intro h hh hH
  have hxi : taggedLampertiXi (e ω) (U ω) =
      Lamperti.xiOf (fun r => taggedFragmentLength (e ω) (U ω) r) := rfl
  have hclock : ∀ x : Set.Ici (0 : ℝ),
      taggedLampertiClock (e ω) (U ω) x =
        Lamperti.clockOf (fun r => taggedFragmentLength (e ω) (U ω) r) x := by
    intro x
    rfl
  have hrec := Lamperti.xiOf_lamperti hF
    (fun u => by simpa only [hxi] using hfin u) h hh hH
  have htime : lampertiTimeChange
      (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal) ⟨h, hh⟩ =
      taggedLampertiClock (e ω) (U ω) ⟨h, hh⟩ := by
    dsimp [lampertiTimeChange]
    rw [hxi, hclock]
    exact hrec.1
  rw [lt_taggedKillingHeight_iff (e ω) (s ω) (U ω) hreg
    (fun u hu => hpos u hu.1 hu.2) htagω.1 hfin h hh hH, htime]

/-- T122's killing first time is independent of the selected marked size-sum path. -/
theorem taggedKilling_firstTime_independent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P) :
    IndepFun
      (fun ω => markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
        {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus})
      (fun ω u => (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
        {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal) P := by
  have hN := taggedMarkedJumpMeasure_isPoissonRandomMeasure
    P p e s U he_meas he hs hes hU hU_ind
  have hNm := taggedMarkedJumpMeasure_aemeasurable
    P p e s U he_meas he hs hU
  exact tagged_killingFirstTime_selected_sums_independent p hN hNm

end LISPowerLaw.Proofs.TaggedPRM

end
