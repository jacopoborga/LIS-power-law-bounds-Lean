module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Proofs.TaggedLaw.TL5Clock

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

private theorem taggedLampertiClock_mono (e : C(I, ℝ)) (t : I)
    {a b : Set.Ici (0 : ℝ)} (hab : a ≤ b) :
    taggedLampertiClock e t a ≤ taggedLampertiClock e t b := by
  unfold taggedLampertiClock
  apply lintegral_mono_set
  exact Set.Ioc_subset_Ioc_right hab

noncomputable def inverseClockHeight (z : C(I, ℝ) × I × ℝ≥0) : ℝ :=
  sInf {h : ℝ | ∃ hh : 0 ≤ h,
    (z.2.2 : ℝ≥0∞) < taggedLampertiClock z.1 z.2.1 ⟨h, hh⟩}

private def rationalClockHeight (q : Set.Ici (0 : ℚ)) : Set.Ici (0 : ℝ) :=
  ⟨(q.1 : ℝ), by
    change 0 ≤ (q.1 : ℝ)
    exact_mod_cast (show (0 : ℚ) ≤ q.1 from q.2)⟩

private theorem inverseClockHeight_lt_iff (e : C(I, ℝ)) (t : I) (u : ℝ≥0) (a : ℝ) :
    inverseClockHeight (e, t, u) < a ↔
      (∃ q : Set.Ici (0 : ℚ), (q : ℝ) < a ∧
    (u : ℝ≥0∞) < taggedLampertiClock e t (rationalClockHeight q)) ∨
      (0 < a ∧ ∀ q : Set.Ici (0 : ℚ),
        ¬ (u : ℝ≥0∞) < taggedLampertiClock e t (rationalClockHeight q)) := by
  classical
  let S : Set ℝ := {h : ℝ | ∃ hh : 0 ≤ h,
    (u : ℝ≥0∞) < taggedLampertiClock e t ⟨h, hh⟩}
  have hbounded : BddBelow S := ⟨0, fun h hh => hh.choose⟩
  have hreal_nonempty_iff : S.Nonempty ↔ ∃ q : Set.Ici (0 : ℚ),
      (u : ℝ≥0∞) < taggedLampertiClock e t (rationalClockHeight q) := by
    constructor
    · rintro ⟨h, ⟨hh, hclock⟩⟩
      obtain ⟨q, hq⟩ := exists_rat_gt h
      have hq0 : 0 ≤ (q : ℚ) := by exact_mod_cast hh.trans hq.le
      refine ⟨⟨q, hq0⟩, ?_⟩
      exact lt_of_lt_of_le hclock (taggedLampertiClock_mono e t
        (a := ⟨h, hh⟩) (b := ⟨(q : ℝ), by
          change 0 ≤ (q : ℝ)
          exact_mod_cast hq0⟩) (by exact_mod_cast hq.le))
    · rintro ⟨q, hq⟩
      exact ⟨(q : ℝ), ⟨by
        exact_mod_cast (show (0 : ℚ) ≤ q.1 from q.2), hq⟩⟩
  change sInf S < a ↔ _
  by_cases hS : S.Nonempty
  · constructor
    · intro ha
      obtain ⟨h, hh, hha⟩ := exists_lt_of_csInf_lt hS ha
      rcases hh with ⟨h0, hclock⟩
      obtain ⟨q, hqh, hqa⟩ := exists_rat_btwn hha
      have hq0 : 0 ≤ (q : ℚ) := by exact_mod_cast h0.trans hqh.le
      refine Or.inl ⟨⟨q, hq0⟩, ?_, ?_⟩
      · exact_mod_cast hqa
      · exact lt_of_lt_of_le hclock (taggedLampertiClock_mono e t
          (a := ⟨h, h0⟩) (b := ⟨(q : ℝ), by
            change 0 ≤ (q : ℝ)
            exact_mod_cast hq0⟩)
          (by exact_mod_cast hqh.le))
    · rintro (⟨q, hqa, hclock⟩ | ⟨ha, hnone⟩)
      · have hqmem : (q : ℝ) ∈ S := ⟨by
          exact_mod_cast (show (0 : ℚ) ≤ q.1 from q.2), hclock⟩
        exact lt_of_le_of_lt (csInf_le hbounded hqmem) hqa
      · exact (False.elim ((hreal_nonempty_iff.mp hS).elim fun q hq => hnone q hq))
  · have hno : ∀ q : Set.Ici (0 : ℚ),
      ¬ (u : ℝ≥0∞) < taggedLampertiClock e t (rationalClockHeight q) := by
      intro q hq
      exact hS (hreal_nonempty_iff.mpr ⟨q, hq⟩)
    have hEmpty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    rw [hEmpty]
    norm_num [sInf_empty]
    constructor
    · intro ha
      refine Or.inr ⟨ha, ?_⟩
      intro q hq
      exact le_of_not_gt (hno ⟨q, hq⟩)
    · intro h
      rcases h with hleft | hright
      · rcases hleft with ⟨q, hqa, q0, hclock⟩
        exact (hno ⟨q, q0⟩ hclock).elim
      · exact hright.1

/-- Measurability of the inverse clock height, from rational clock cuts. -/
theorem measurable_inverseClockHeight_tlaw :
    Measurable (fun z : C(I, ℝ) × I × ℝ≥0 => inverseClockHeight z) := by
  apply measurable_of_Iio
  intro a
  change MeasurableSet {z : C(I, ℝ) × I × ℝ≥0 | inverseClockHeight z < a}
  let event (q : Set.Ici (0 : ℚ)) : Set (C(I, ℝ) × I × ℝ≥0) :=
    {z | (z.2.2 : ℝ≥0∞) < taggedLampertiClock z.1 z.2.1 (rationalClockHeight q)}
  have hevent (q : Set.Ici (0 : ℚ)) : MeasurableSet (event q) := by
    have hclock : Measurable fun z : C(I, ℝ) × I × ℝ≥0 =>
        taggedLampertiClock z.1 z.2.1 (rationalClockHeight q) := by
      let hcoords : Measurable fun z : C(I, ℝ) × I × ℝ≥0 =>
          (z.1, (z.2.1, rationalClockHeight q)) := by
        exact measurable_fst.prodMk
          ((measurable_fst.comp measurable_snd).prodMk measurable_const)
      exact measurable_taggedLampertiClock_tlaw.comp hcoords
    change MeasurableSet {z : C(I, ℝ) × I × ℝ≥0 |
      (z.2.2 : ℝ≥0∞) < taggedLampertiClock z.1 z.2.1 (rationalClockHeight q)}
    exact measurableSet_lt
      (measurable_coe_nnreal_ennreal.comp (measurable_snd.comp measurable_snd)) hclock
  have hleft : MeasurableSet (⋃ q : Set.Ici (0 : ℚ),
      {z : C(I, ℝ) × I × ℝ≥0 | (q : ℝ) < a ∧ z ∈ event q}) := by
    apply MeasurableSet.iUnion
    intro q
    by_cases hqa : (q : ℝ) < a
    · simpa [hqa] using hevent q
    · simp [hqa]
  have hright : MeasurableSet {z : C(I, ℝ) × I × ℝ≥0 |
      0 < a ∧ ∀ q : Set.Ici (0 : ℚ), z ∉ event q} := by
    by_cases ha : 0 < a
    · simp only [ha, true_and]
      have hI : MeasurableSet (⋂ q : Set.Ici (0 : ℚ), (event q)ᶜ) :=
        MeasurableSet.iInter fun q => (hevent q).compl
      convert hI using 1
      ext z
      simp [Set.mem_iInter, Set.mem_compl_iff]
    · simp [ha]
  have hrepr : {z : C(I, ℝ) × I × ℝ≥0 | inverseClockHeight z < a} =
      (⋃ q : Set.Ici (0 : ℚ),
        {z | (q : ℝ) < a ∧ z ∈ event q}) ∪
        {z | 0 < a ∧ ∀ q : Set.Ici (0 : ℚ), z ∉ event q} := by
    ext z
    simpa [event] using inverseClockHeight_lt_iff z.1 z.2.1 z.2.2 a
  rw [hrepr]
  exact hleft.union hright

end LISPowerLaw.Proofs.TaggedLaw

end
