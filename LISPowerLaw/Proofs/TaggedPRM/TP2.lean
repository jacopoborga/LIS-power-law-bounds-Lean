module

public import LISPowerLaw.Proofs.TaggedPRM.KillingFirstTimeHeights
public import LISPowerLaw.Proofs.TaggedPRM.KillingJump
public import LISPowerLaw.Frozen.D79_taggedKillingHeight

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- TP2: heights below the tagged killing height are exactly the Lamperti times before the
first killing marked jump. -/
theorem lt_taggedKillingHeight_iff (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (hreg : Regularity.HasStrictDistinctInteriorLocalMinima e)
    (hpos : ∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < e u) (ht : t ∈ Set.Ioo (0 : I) 1)
    (hfin : ∀ u, taggedLampertiXi e t u ≠ ⊤)
    (h : ℝ) (hh : 0 ≤ h) (hlt : h < e t) :
    (h : EReal) < taggedKillingHeight e s t ↔
      taggedLampertiClock e t ⟨h, hh⟩ <
        markedFirstTime (taggedMarkedJumpMeasure e s t)
          {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} := by
  let K : Set ℝ := {a | a ∈ branchingHeights e s Sign.minus ∧
    taggedFragmentLength e t a <
      taggedFragmentLengthLeft e t a - taggedFragmentLength e t a}
  let C : Set ℝ := {a | 0 < a ∧ a ∈ branchingHeights e s Sign.minus ∧
    0 < taggedFragmentLength e t a ∧
    taggedFragmentLength e t a <
      taggedFragmentLengthLeft e t a - taggedFragmentLength e t a}
  have hF : LISPowerLaw.Proofs.Lamperti.IsLampertiPath
      (taggedFragmentLength e t) (e t) :=
    LISPowerLaw.Proofs.TaggedLaw.isLampertiPath_taggedFragmentLength e hpos t ht
  let _ := hreg
  have hqueryTop : taggedLampertiClock e t ⟨h, hh⟩ ≠ ⊤ := by
    change LISPowerLaw.Proofs.Lamperti.clockOf
      (taggedFragmentLength e t) ⟨h, hh⟩ ≠ ⊤
    exact LISPowerLaw.Proofs.Lamperti.clockOf_ne_top_of_lt hF hh hlt
  by_cases hCn : C.Nonempty
  · obtain ⟨h₀, hh₀, h₀min⟩ :=
      exists_least_taggedKillingHeight_candidate e s t hpos ht hfin hCn
    have hh₀pos : 0 < h₀ := hh₀.1
    have h₀branch : h₀ ∈ branchingHeights e s Sign.minus := hh₀.2.1
    have h₀len : 0 < taggedFragmentLength e t h₀ := hh₀.2.2.1
    have h₀drop : taggedFragmentLength e t h₀ <
        taggedFragmentLengthLeft e t h₀ - taggedFragmentLength e t h₀ := hh₀.2.2.2
    have h₀H : h₀ < e t := (hF.pos_iff h₀ (le_of_lt hh₀pos)).mp h₀len
    have h₀K : h₀ ∈ K := ⟨h₀branch, h₀drop⟩
    have hKmin : ∀ a ∈ K, h₀ ≤ a := by
      intro a ha
      obtain ⟨ha_pos, ha_le⟩ := taggedKillingHeight_candidate_bound e s t hpos ht ha.1 ha.2
      rcases lt_or_eq_of_le ha_le with ha_lt | ha_eq
      · have ha_len : 0 < taggedFragmentLength e t a :=
          (hF.pos_iff a (le_of_lt ha_pos)).2 ha_lt
        exact h₀min a ⟨ha_pos, ha.1, ha_len, ha.2⟩
      · rw [ha_eq]
        exact le_of_lt h₀H
    have hheight_eq : taggedKillingHeight e s t = (h₀ : EReal) := by
      unfold taggedKillingHeight
      apply le_antisymm
      · exact iInf₂_le h₀ h₀K
      · exact le_iInf₂ fun a ha => EReal.coe_le_coe (hKmin a ha)
    let x₀ : {x : ℝ × Sign // 0 < x.1 ∧
        x.1 ∈ branchingHeights e s x.2 ∧
        0 < taggedFragmentLength e t x.1 ∧
        taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1} :=
      ⟨(h₀, Sign.minus), ⟨hh₀pos, h₀branch, h₀len, by linarith⟩⟩
    have hx₀mark : x₀.1.2 = Sign.minus ∧
        taggedFragmentLength e t x₀.1.1 <
          taggedFragmentLengthLeft e t x₀.1.1 - taggedFragmentLength e t x₀.1.1 :=
      ⟨rfl, h₀drop⟩
    have hfirst := lt_markedFirstTime_taggedMarkedJumpMeasure_iff_killingHeights e s t
      (taggedLampertiClock e t ⟨h, hh⟩)
    constructor
    · intro hheight
      have hhh₀ : h < h₀ := by
        have : (h : EReal) < (h₀ : EReal) := by simpa [hheight_eq] using hheight
        exact EReal.coe_lt_coe_iff.mp this
      have hclock_lt : taggedLampertiClock e t ⟨h, hh⟩ <
          taggedLampertiClock e t ⟨h₀, le_of_lt hh₀pos⟩ :=
        taggedLampertiClock_strictMonoOn e hpos t ht hh hhh₀ h₀H
      obtain ⟨b, hclockb, hbclock⟩ := exists_between hclock_lt
      rw [hfirst]
      refine ⟨b, hclockb, ?_⟩
      intro x hsign hdrop
      have hxpos : 0 < x.1.1 := x.2.1
      have hxlen : 0 < taggedFragmentLength e t x.1.1 := x.2.2.2.1
      have hxH : x.1.1 < e t := (hF.pos_iff x.1.1 (le_of_lt hxpos)).mp hxlen
      have hxbranch : x.1.1 ∈ branchingHeights e s Sign.minus := by
        simpa [hsign] using x.2.2.1
      have hxC : x.1.1 ∈ C := ⟨hxpos, hxbranch, hxlen, hdrop⟩
      have h₀x : h₀ ≤ x.1.1 := h₀min x.1.1 hxC
      have htime_le :
          taggedLampertiClock e t ⟨h₀, le_of_lt hh₀pos⟩ ≤
            taggedLampertiClock e t ⟨x.1.1, le_of_lt hxpos⟩ := by
        rcases eq_or_lt_of_le h₀x with heq | hlt'
        · subst h₀
          exact le_rfl
        · exact (taggedLampertiClock_strictMonoOn e hpos t ht
            (le_of_lt hh₀pos) hlt' hxH).le
      have hxclocktop := LISPowerLaw.Proofs.Lamperti.clockOf_ne_top_of_lt hF
        (le_of_lt hxpos) hxH
      calc
        b ≤ taggedLampertiClock e t ⟨x.1.1, le_of_lt hxpos⟩ := le_trans hbclock.le htime_le
        _ = ((taggedLampertiClock e t ⟨x.1.1, le_of_lt hxpos⟩).toNNReal : ℝ≥0∞) :=
          (ENNReal.coe_toNNReal hxclocktop).symm
    · rw [hfirst]
      rintro ⟨b, hclockb, hbclock⟩
      by_contra hnot
      have hh₀h : h₀ ≤ h := by
        apply EReal.coe_le_coe_iff.mp
        rw [hheight_eq] at hnot
        exact le_of_not_gt hnot
      have hquery_ge : taggedLampertiClock e t ⟨h₀, le_of_lt hh₀pos⟩ ≤
          taggedLampertiClock e t ⟨h, hh⟩ := by
        rcases eq_or_lt_of_le hh₀h with heq | hlt'
        · subst h₀
          exact le_rfl
        · exact (taggedLampertiClock_strictMonoOn e hpos t ht
            (le_of_lt hh₀pos) hlt' hlt).le
      have hcontr : b ≤ taggedLampertiClock e t ⟨h₀, le_of_lt hh₀pos⟩ := by
        have := hbclock x₀ hx₀mark.1 hx₀mark.2
        have htop₀ := LISPowerLaw.Proofs.Lamperti.clockOf_ne_top_of_lt hF
          (le_of_lt hh₀pos) h₀H
        calc
          _ ≤ ((taggedLampertiClock e t ⟨h₀, le_of_lt hh₀pos⟩).toNNReal : ℝ≥0∞) := by
            simpa [x₀] using this
          _ = taggedLampertiClock e t ⟨h₀, le_of_lt hh₀pos⟩ := ENNReal.coe_toNNReal htop₀
      exact (not_lt_of_ge (le_trans hcontr hquery_ge)) hclockb

  · have hK_not_lt : ∀ a ∈ K, ¬ a < e t := by
      intro a ha hltA
      have ha_pos : 0 < a := (taggedKillingHeight_candidate_bound e s t hpos ht ha.1 ha.2).1
      have ha_len : 0 < taggedFragmentLength e t a :=
        (hF.pos_iff a (le_of_lt ha_pos)).2 hltA
      exact hCn ⟨a, ha_pos, ha.1, ha_len, ha.2⟩
    have hheight : (h : EReal) < taggedKillingHeight e s t := by
      have hmid : h < (h + e t) / 2 := by linarith
      have hmidK : ∀ a ∈ K, (h + e t) / 2 ≤ a := by
        intro a ha
        obtain ⟨_, ha_le⟩ := taggedKillingHeight_candidate_bound e s t hpos ht ha.1 ha.2
        have ha_eq : a = e t := le_antisymm ha_le (le_of_not_gt (hK_not_lt a ha))
        rw [ha_eq]
        linarith
      have hbound : ((h + e t) / 2 : EReal) ≤ taggedKillingHeight e s t := by
        unfold taggedKillingHeight
        exact le_iInf₂ fun a ha => EReal.coe_le_coe (hmidK a ha)
      exact lt_of_lt_of_le (EReal.coe_lt_coe hmid) hbound
    have hfirst := lt_markedFirstTime_taggedMarkedJumpMeasure_iff_killingHeights e s t
      (taggedLampertiClock e t ⟨h, hh⟩)
    have hclockfirst : taggedLampertiClock e t ⟨h, hh⟩ <
        markedFirstTime (taggedMarkedJumpMeasure e s t)
          {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} := by
      rw [hfirst]
      refine ⟨⊤, lt_top_iff_ne_top.mpr hqueryTop, ?_⟩
      intro x hsign hdrop
      have hxpos : 0 < x.1.1 := x.2.1
      have hxlen : 0 < taggedFragmentLength e t x.1.1 := x.2.2.2.1
      have hxH : x.1.1 < e t := (hF.pos_iff x.1.1 (le_of_lt hxpos)).mp hxlen
      have hxbranch : x.1.1 ∈ branchingHeights e s Sign.minus := by
        simpa [hsign] using x.2.2.1
      have hxC : x.1.1 ∈ C := ⟨hxpos, hxbranch, hxlen, hdrop⟩
      exact (hCn ⟨x.1.1, hxC⟩).elim
    exact ⟨fun _ => hclockfirst, fun _ => hheight⟩

end LISPowerLaw.Proofs.TaggedPRM

end
