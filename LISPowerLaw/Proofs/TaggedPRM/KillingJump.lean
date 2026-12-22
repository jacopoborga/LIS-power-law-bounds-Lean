module

public import LISPowerLaw.Proofs.TaggedPRM.KillingThreshold
public import LISPowerLaw.Proofs.TaggedPRM.KillingClock
public import LISPowerLaw.Proofs.TaggedLaw.Export
public import LISPowerLaw.Proofs.Lamperti.Jump

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- Every height satisfying the source killing inequality is positive and lies no higher than
the tagged lifetime. -/
theorem taggedKillingHeight_candidate_bound (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (hpos : ∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < e u) (ht : t ∈ Set.Ioo (0 : I) 1)
    {h : ℝ} (hbranch : h ∈ branchingHeights e s Sign.minus)
    (hdrop : taggedFragmentLength e t h <
      taggedFragmentLengthLeft e t h - taggedFragmentLength e t h) :
    0 < h ∧ h ≤ e t := by
  have hF : LISPowerLaw.Proofs.Lamperti.IsLampertiPath
      (taggedFragmentLength e t) (e t) :=
    LISPowerLaw.Proofs.TaggedLaw.isLampertiPath_taggedFragmentLength e hpos t ht
  obtain ⟨m, hm, _, rfl⟩ := hbranch
  refine ⟨hpos m hm, ?_⟩
  by_contra hle
  have hH : e t < e m := lt_of_not_ge hle
  have hm0 : 0 ≤ e m := le_of_lt (hpos m hm)
  have hlen : taggedFragmentLength e t (e m) = 0 :=
    hF.eq_zero_of_gt hm0 hH
  let l : ℝ := (e t + e m) / 2
  have hlet : e t < l := by dsimp [l]; linarith
  have hleh : l < e m := by dsimp [l]; linarith
  have hl0 : 0 ≤ l := le_trans (le_of_lt (hpos t ht)) hlet.le
  have hfl : taggedFragmentLength e t l = 0 := hF.eq_zero_of_gt hl0 hlet
  let Fm : Set.Iio (e m) → ℝ := fun x => taggedFragmentLength e t x
  have hleft_nonneg : 0 ≤ taggedFragmentLengthLeft e t (e m) := by
    unfold taggedFragmentLengthLeft
    rw [← sInf_range]
    change 0 ≤ sInf (Set.range Fm)
    apply le_csInf (Set.range_nonempty Fm)
    rintro y ⟨x, rfl⟩
    exact hF.nonneg x
  have hleft_le : taggedFragmentLengthLeft e t (e m) ≤ 0 := by
    unfold taggedFragmentLengthLeft
    rw [← sInf_range]
    change sInf (Set.range Fm) ≤ 0
    have hbelow : BddBelow (Set.range Fm) := by
      refine ⟨0, ?_⟩
      rintro y ⟨x, rfl⟩
      exact hF.nonneg x
    have hmem : 0 ∈ Set.range Fm := by
      rw [← hfl]
      exact Set.mem_range_self (⟨l, hleh⟩ : Set.Iio (e m))
    exact csInf_le hbelow hmem
  have hleft : taggedFragmentLengthLeft e t (e m) = 0 := le_antisymm hleft_le hleft_nonneg
  rw [hlen, hleft] at hdrop
  norm_num at hdrop

/-- For a monotone path, a jump of size greater than `d` at a later time forces the later
value to exceed every earlier value by more than `d`. -/
theorem monotone_value_lt_of_later_jump {g : ℝ≥0 → ℝ} (hg : Monotone g)
    {a b : ℝ≥0} {d : ℝ} (hab : a < b) (hjump : g.leftLim b + d < g b) :
    g a + d < g b := by
  have hle : g a + d ≤ g.leftLim b + d := by
    simpa [add_comm] using add_le_add_right (hg.le_leftLim hab) d
  exact lt_of_le_of_lt hle hjump

/-- A compact set of real values with a uniform positive separation is finite. -/
theorem finite_of_compact_pairwise_separated {S : Set ℝ} (hS : IsCompact S)
    {d : ℝ} (hd : 0 < d)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ dist x y) : S.Finite := by
  apply hS.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  refine ⟨Metric.ball x (d / 2), Metric.isOpen_ball, ?_⟩
  ext y
  constructor
  · rintro ⟨hyball, hyS⟩
    by_cases hxy : x = y
    · simp [hxy]
    · have hdist := hsep x hx y hyS hxy
      have hnear : dist x y < d / 2 := by
        simpa only [Metric.mem_ball, dist_comm] using hyball
      have : d ≤ dist x y := hdist
      linarith
  · intro hy
    have hxy : y = x := by simpa using hy
    subst y
    exact ⟨by simp [Metric.mem_ball, hd], hx⟩

/-- A monotone real path with finite range on a bounded time interval has only finitely many
jumps larger than a fixed positive amount there. -/
theorem finite_large_jump_times {g : ℝ≥0 → ℝ} (hg : Monotone g) {T : ℝ≥0} {d : ℝ}
    (hd : 0 < d) (A : Set ℝ≥0) (hA : A ⊆ Set.Icc 0 T)
    (hjump : ∀ a ∈ A, g.leftLim a + d < g a) : A.Finite := by
  let V : Set ℝ := g '' A
  have hsep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → d ≤ dist x y := by
    rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ hne
    rcases lt_trichotomy a b with hab | heq | hba
    · have hlarge := monotone_value_lt_of_later_jump hg hab (hjump b hb)
      have hdiff : g a - g b ≤ 0 := by linarith
      rw [Real.dist_eq, abs_of_nonpos hdiff]
      linarith
    · subst b
      exact (hne rfl).elim
    · have hlarge := monotone_value_lt_of_later_jump hg hba (hjump a ha)
      have hdiff : 0 ≤ g a - g b := by linarith
      rw [Real.dist_eq, abs_of_nonneg hdiff]
      linarith
  have hVclosed : IsClosed V := Metric.isClosed_of_pairwise_le_dist hd hsep
  have hVbounded : Bornology.IsBounded V :=
    (Metric.isBounded_Icc (g 0) (g T)).subset (by
      rintro y ⟨a, ha, rfl⟩
      exact ⟨hg (hA ha).1, hg (hA ha).2⟩)
  have hVcompact : IsCompact V := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨hVclosed, hVbounded⟩
  have hVfinite : V.Finite := finite_of_compact_pairwise_separated hVcompact hd hsep
  apply Set.Finite.of_finite_image hVfinite (f := g)
  intro a ha b hb hab
  by_contra hne
  rcases lt_trichotomy a b with hab' | heq | hba'
  · have hlarge := monotone_value_lt_of_later_jump hg hab' (hjump b hb)
    linarith
  · exact hne heq
  · have hlarge := monotone_value_lt_of_later_jump hg hba' (hjump a ha)
    linarith

/-- A tagged split whose child is less than half the parent gives a Lamperti jump larger than
`log 2` at the clock time of its height. -/
theorem finite_taggedLamperti_large_jump_times (e : C(I, ℝ))
    (hpos : ∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < e u) (t : I)
    (ht : t ∈ Set.Ioo (0 : I) 1) (hfin : ∀ u, taggedLampertiXi e t u ≠ ⊤)
    (T : ℝ≥0) :
    {u : ℝ≥0 | 0 < u ∧ u ≤ T ∧
      Real.log 2 < (taggedLampertiXi e t u).toReal -
        Function.leftLim (fun v => (taggedLampertiXi e t v).toReal) u}.Finite := by
  let g : ℝ≥0 → ℝ := fun u => (taggedLampertiXi e t u).toReal
  have hF : LISPowerLaw.Proofs.Lamperti.IsLampertiPath
      (taggedFragmentLength e t) (e t) :=
    LISPowerLaw.Proofs.TaggedLaw.isLampertiPath_taggedFragmentLength e hpos t ht
  have hmono : Monotone g := by
    intro u v huv
    have hu_nonneg : 0 ≤ LISPowerLaw.Proofs.Lamperti.xiOf
        (taggedFragmentLength e t) u :=
      LISPowerLaw.Proofs.Lamperti.xiOf_nonneg hF u
    have hu_bot : LISPowerLaw.Proofs.Lamperti.xiOf
        (taggedFragmentLength e t) u ≠ ⊥ := by
      intro hu
      rw [hu] at hu_nonneg
      exact (not_le_of_gt (EReal.bot_lt_coe 0)) hu_nonneg
    have hv_top : LISPowerLaw.Proofs.Lamperti.xiOf
        (taggedFragmentLength e t) v ≠ ⊤ := by
      change taggedLampertiXi e t v ≠ ⊤
      exact hfin v
    have hxi := LISPowerLaw.Proofs.Lamperti.xiOf_mono hF huv
    change (LISPowerLaw.Proofs.Lamperti.xiOf
      (taggedFragmentLength e t) u).toReal ≤ _
    exact EReal.toReal_le_toReal hxi hu_bot hv_top
  let A : Set ℝ≥0 := {u | 0 < u ∧ u ≤ T ∧
    Real.log 2 < g u - Function.leftLim g u}
  have hA : A ⊆ Set.Icc 0 T := by
    rintro u ⟨hu, huT, _⟩
    exact ⟨le_of_lt hu, huT⟩
  have hd : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hjump : ∀ u ∈ A, Function.leftLim g u + Real.log 2 < g u := by
    rintro u ⟨_, _, hu⟩
    linarith
  have hfinite := finite_large_jump_times hmono hd A hA hjump
  simpa [A, g] using hfinite

/-- At a fixed finite clock horizon, only finitely many negative branching heights can have a
tagged child shorter than half its parent. -/
theorem taggedLampertiXi_jump_gt_log_two (e : C(I, ℝ))
    (hpos : ∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < e u) (t : I)
    (ht : t ∈ Set.Ioo (0 : I) 1) {h : ℝ} (hh : 0 < h) (hH : h < e t)
    (hlen : 0 < taggedFragmentLength e t h)
    (hdrop : taggedFragmentLength e t h <
      taggedFragmentLengthLeft e t h - taggedFragmentLength e t h) :
    Real.log 2 <
      (taggedLampertiXi e t (taggedLampertiClock e t ⟨h, hh.le⟩).toNNReal).toReal -
        Function.leftLim
          (fun u => (taggedLampertiXi e t u).toReal)
          (taggedLampertiClock e t ⟨h, hh.le⟩).toNNReal := by
  have hF : LISPowerLaw.Proofs.Lamperti.IsLampertiPath
      (taggedFragmentLength e t) (e t) :=
    LISPowerLaw.Proofs.TaggedLaw.isLampertiPath_taggedFragmentLength e hpos t ht
  have hclock : taggedLampertiClock e t ⟨h, hh.le⟩ =
      LISPowerLaw.Proofs.Lamperti.clockOf (taggedFragmentLength e t) ⟨h, hh.le⟩ := rfl
  have hjump := LISPowerLaw.Proofs.Lamperti.xiOf_jump hF h hh hH
  have hcurrent : (taggedLampertiXi e t
      (taggedLampertiClock e t ⟨h, hh.le⟩).toNNReal).toReal =
        -Real.log (taggedFragmentLength e t h) := by
    change (LISPowerLaw.Proofs.Lamperti.xiOf (taggedFragmentLength e t)
      (taggedLampertiClock e t ⟨h, hh.le⟩).toNNReal).toReal = _
    rw [hclock]
    rw [hjump.1]
    simp
  have hleft : Function.leftLim
      (fun u => (taggedLampertiXi e t u).toReal)
      (taggedLampertiClock e t ⟨h, hh.le⟩).toNNReal =
        -Real.log (taggedFragmentLengthLeft e t h) := by
    change Function.leftLim
      (fun u => (LISPowerLaw.Proofs.Lamperti.xiOf (taggedFragmentLength e t) u).toReal)
      (taggedLampertiClock e t ⟨h, hh.le⟩).toNNReal = _
    rw [hclock]
    have hleft' := hjump.2
    change Function.leftLim
      (fun u => (LISPowerLaw.Proofs.Lamperti.xiOf (taggedFragmentLength e t) u).toReal)
      (LISPowerLaw.Proofs.Lamperti.clockOf (taggedFragmentLength e t) ⟨h, hh.le⟩).toNNReal =
        -Real.log (⨅ l : Set.Iio h, taggedFragmentLength e t l)
    exact hleft'
  have hparent : 0 < taggedFragmentLengthLeft e t h := by
    linarith
  have hratio := log_two_lt_log_ratio_iff hlen hparent
  rw [hcurrent, hleft]
  have hlog : Real.log 2 <
      Real.log (taggedFragmentLengthLeft e t h) -
        Real.log (taggedFragmentLength e t h) := hratio.mpr hdrop
  linarith


theorem finite_taggedKillingHeights_beforeClock (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (hpos : ∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < e u) (ht : t ∈ Set.Ioo (0 : I) 1)
    (hfin : ∀ u, taggedLampertiXi e t u ≠ ⊤) (T : ℝ≥0) :
    {h : ℝ | 0 < h ∧ h ∈ branchingHeights e s Sign.minus ∧
      0 < taggedFragmentLength e t h ∧
      taggedFragmentLength e t h <
        taggedFragmentLengthLeft e t h - taggedFragmentLength e t h ∧
      (taggedLampertiClock e t ⟨max h 0, le_max_right h 0⟩).toNNReal ≤ T}.Finite := by
  let A : Set ℝ := {h | 0 < h ∧ h ∈ branchingHeights e s Sign.minus ∧
    0 < taggedFragmentLength e t h ∧
    taggedFragmentLength e t h < taggedFragmentLengthLeft e t h -
      taggedFragmentLength e t h ∧
    (taggedLampertiClock e t ⟨max h 0, le_max_right h 0⟩).toNNReal ≤ T}
  let f : ℝ → ℝ≥0 := fun h =>
    (taggedLampertiClock e t ⟨max h 0, le_max_right h 0⟩).toNNReal
  have hF : LISPowerLaw.Proofs.Lamperti.IsLampertiPath
      (taggedFragmentLength e t) (e t) :=
    LISPowerLaw.Proofs.TaggedLaw.isLampertiPath_taggedFragmentLength e hpos t ht
  have hsub : f '' A ⊆ {u : ℝ≥0 | 0 < u ∧ u ≤ T ∧
      Real.log 2 < (taggedLampertiXi e t u).toReal -
        Function.leftLim (fun v => (taggedLampertiXi e t v).toReal) u} := by
    rintro u ⟨h, hh, rfl⟩
    have hH : h < e t := (hF.pos_iff h (le_of_lt hh.1)).mp hh.2.2.1
    have hclock : taggedLampertiClock e t ⟨h, le_of_lt hh.1⟩ =
        taggedLampertiClock e t ⟨max h 0, le_max_right h 0⟩ := by
      congr 1
      exact Subtype.ext (max_eq_left (le_of_lt hh.1)).symm
    have hclockpos : 0 < taggedLampertiClock e t ⟨h, le_of_lt hh.1⟩ := by
      change 0 < LISPowerLaw.Proofs.Lamperti.clockOf
        (taggedFragmentLength e t) ⟨h, le_of_lt hh.1⟩
      exact LISPowerLaw.Proofs.Lamperti.clockOf_pos_of_pos hF (le_of_lt hh.1) hH hh.1
    have hclockpos' : 0 < taggedLampertiClock e t ⟨max h 0, le_max_right h 0⟩ :=
      hclock ▸ hclockpos
    have hclocktop' : taggedLampertiClock e t ⟨max h 0, le_max_right h 0⟩ ≠ ⊤ := by
      rw [← hclock]
      exact LISPowerLaw.Proofs.Lamperti.clockOf_ne_top_of_lt hF (le_of_lt hh.1) hH
    have hlarge := taggedLampertiXi_jump_gt_log_two e hpos t ht
      hh.1 hH hh.2.2.1 hh.2.2.2.1
    refine ⟨ENNReal.toNNReal_pos (ne_of_gt hclockpos') hclocktop', ?_, ?_⟩
    · simpa [f, hclock] using hh.2.2.2.2
    · simpa [f, hclock] using hlarge
  have hJ : {u : ℝ≥0 | 0 < u ∧ u ≤ T ∧
      Real.log 2 < (taggedLampertiXi e t u).toReal -
        Function.leftLim (fun v => (taggedLampertiXi e t v).toReal) u}.Finite :=
    finite_taggedLamperti_large_jump_times e hpos t ht hfin T
  have himage : (f '' A).Finite := hJ.subset hsub
  have hinj : Set.InjOn f A := by
    intro h1 hh1 h2 hh2 hf12
    by_contra hne
    rcases lt_trichotomy h1 h2 with hlt | heq | hgt
    · have hH2 : h2 < e t := (hF.pos_iff h2 (le_of_lt hh2.1)).mp hh2.2.2.1
      have hstrict := taggedLampertiClock_strictMonoOn e hpos t ht
        (le_of_lt hh1.1) hlt hH2
      have htop1 := LISPowerLaw.Proofs.Lamperti.clockOf_ne_top_of_lt hF
        (le_of_lt hh1.1) ((hF.pos_iff h1 (le_of_lt hh1.1)).mp hh1.2.2.1)
      have htop2 := LISPowerLaw.Proofs.Lamperti.clockOf_ne_top_of_lt hF
        (le_of_lt hh2.1) hH2
      have heqClock : taggedLampertiClock e t ⟨h1, le_of_lt hh1.1⟩ =
          taggedLampertiClock e t ⟨h2, le_of_lt hh2.1⟩ := by
        calc
          _ = ((taggedLampertiClock e t ⟨h1, le_of_lt hh1.1⟩).toNNReal : ℝ≥0∞) :=
            (ENNReal.coe_toNNReal htop1).symm
          _ = ((taggedLampertiClock e t ⟨h2, le_of_lt hh2.1⟩).toNNReal : ℝ≥0∞) := by
            simpa [f, max_eq_left (le_of_lt hh1.1), max_eq_left (le_of_lt hh2.1)] using
              congrArg (fun z : ℝ≥0 => (z : ℝ≥0∞)) hf12
          _ = taggedLampertiClock e t ⟨h2, le_of_lt hh2.1⟩ := ENNReal.coe_toNNReal htop2
      exact (lt_irrefl _ (heqClock ▸ hstrict)).elim
    · exact hne heq
    · have hH1 : h1 < e t := (hF.pos_iff h1 (le_of_lt hh1.1)).mp hh1.2.2.1
      have hstrict := taggedLampertiClock_strictMonoOn e hpos t ht
        (le_of_lt hh2.1) hgt hH1
      have htop1 := LISPowerLaw.Proofs.Lamperti.clockOf_ne_top_of_lt hF
        (le_of_lt hh1.1) hH1
      have htop2 := LISPowerLaw.Proofs.Lamperti.clockOf_ne_top_of_lt hF
        (le_of_lt hh2.1) ((hF.pos_iff h2 (le_of_lt hh2.1)).mp hh2.2.2.1)
      have heqClock : taggedLampertiClock e t ⟨h1, le_of_lt hh1.1⟩ =
          taggedLampertiClock e t ⟨h2, le_of_lt hh2.1⟩ := by
        calc
          _ = ((taggedLampertiClock e t ⟨h1, le_of_lt hh1.1⟩).toNNReal : ℝ≥0∞) :=
            (ENNReal.coe_toNNReal htop1).symm
          _ = ((taggedLampertiClock e t ⟨h2, le_of_lt hh2.1⟩).toNNReal : ℝ≥0∞) := by
            simpa [f, max_eq_left (le_of_lt hh1.1), max_eq_left (le_of_lt hh2.1)] using
              congrArg (fun z : ℝ≥0 => (z : ℝ≥0∞)) hf12
          _ = taggedLampertiClock e t ⟨h2, le_of_lt hh2.1⟩ := ENNReal.coe_toNNReal htop2
      exact (lt_irrefl _ (heqClock ▸ hstrict)).elim
  have hfinite := himage.of_finite_image (f := f) hinj
  simpa [A] using hfinite

/-- A nonempty set of killing heights has a least member: restrict to the finitely many large
jumps no later than one chosen candidate, then use strict clock monotonicity for the rest. -/
theorem exists_least_taggedKillingHeight_candidate (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (hpos : ∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < e u) (ht : t ∈ Set.Ioo (0 : I) 1)
    (hfin : ∀ u, taggedLampertiXi e t u ≠ ⊤)
    (hCand : {h : ℝ | 0 < h ∧ h ∈ branchingHeights e s Sign.minus ∧
      0 < taggedFragmentLength e t h ∧
      taggedFragmentLength e t h <
        taggedFragmentLengthLeft e t h - taggedFragmentLength e t h}.Nonempty) :
    ∃ h₀ ∈ {h : ℝ | 0 < h ∧ h ∈ branchingHeights e s Sign.minus ∧
      0 < taggedFragmentLength e t h ∧
      taggedFragmentLength e t h <
        taggedFragmentLengthLeft e t h - taggedFragmentLength e t h},
      ∀ h ∈ {h : ℝ | 0 < h ∧ h ∈ branchingHeights e s Sign.minus ∧
        0 < taggedFragmentLength e t h ∧
        taggedFragmentLength e t h <
          taggedFragmentLengthLeft e t h - taggedFragmentLength e t h}, h₀ ≤ h := by
  let C : Set ℝ := {h | 0 < h ∧ h ∈ branchingHeights e s Sign.minus ∧
    0 < taggedFragmentLength e t h ∧
    taggedFragmentLength e t h < taggedFragmentLengthLeft e t h -
      taggedFragmentLength e t h}
  obtain ⟨hstar, hhstar⟩ := hCand
  have hF : LISPowerLaw.Proofs.Lamperti.IsLampertiPath
      (taggedFragmentLength e t) (e t) :=
    LISPowerLaw.Proofs.TaggedLaw.isLampertiPath_taggedFragmentLength e hpos t ht
  have _hHstar : hstar < e t := (hF.pos_iff hstar (le_of_lt hhstar.1)).mp hhstar.2.2.1
  let T : ℝ≥0 := (taggedLampertiClock e t ⟨hstar, le_of_lt hhstar.1⟩).toNNReal
  let C₀ : Set ℝ := {h | h ∈ C ∧
    (taggedLampertiClock e t ⟨max h 0, le_max_right h 0⟩).toNNReal ≤ T}
  have hC₀finite : C₀.Finite := by
    have h := finite_taggedKillingHeights_beforeClock e s t hpos ht hfin T
    simpa [C₀, C, and_assoc] using h
  have hC₀nonempty : C₀.Nonempty := by
    refine ⟨hstar, ?_⟩
    refine ⟨hhstar, ?_⟩
    have hstarclock : taggedLampertiClock e t
        ⟨max hstar 0, le_max_right hstar 0⟩ =
          taggedLampertiClock e t ⟨hstar, le_of_lt hhstar.1⟩ := by
      congr 1
      exact Subtype.ext (max_eq_left (le_of_lt hhstar.1))
    rw [hstarclock]
  obtain ⟨h₀, hh₀, hmin⟩ := Set.exists_min_image C₀ id hC₀finite hC₀nonempty
  refine ⟨h₀, hh₀.1, ?_⟩
  intro h hh
  by_cases htime :
      (taggedLampertiClock e t ⟨max h 0, le_max_right h 0⟩).toNNReal ≤ T
  · exact hmin h ⟨hh, htime⟩
  · have hH : h < e t := (hF.pos_iff h (le_of_lt hh.1)).mp hh.2.2.1
    have hh₀pos : 0 < h₀ := hh₀.1.1
    have hH₀ : h₀ < e t := (hF.pos_iff h₀ (le_of_lt hh₀pos)).mp hh₀.1.2.2.1
    have hnotle : ¬ h ≤ h₀ := by
      intro hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hstrict := taggedLampertiClock_strictMonoOn e hpos t ht
          (le_of_lt hh.1) hlt hH₀
        have htop₀ := LISPowerLaw.Proofs.Lamperti.clockOf_ne_top_of_lt hF
          (le_of_lt hh₀pos) hH₀
        have hclockEq1 : taggedLampertiClock e t
            ⟨max h 0, le_max_right h 0⟩ =
              taggedLampertiClock e t ⟨h, le_of_lt hh.1⟩ := by
          congr 1
          exact Subtype.ext (max_eq_left (le_of_lt hh.1))
        have hclockEq2 : taggedLampertiClock e t
            ⟨max h₀ 0, le_max_right h₀ 0⟩ =
              taggedLampertiClock e t ⟨h₀, le_of_lt hh₀pos⟩ := by
          congr 1
          exact Subtype.ext (max_eq_left (le_of_lt hh₀pos))
        have htimeLt :
            (taggedLampertiClock e t ⟨max h 0, le_max_right h 0⟩).toNNReal <
              (taggedLampertiClock e t ⟨max h₀ 0, le_max_right h₀ 0⟩).toNNReal := by
          rw [hclockEq1, hclockEq2]
          apply ENNReal.toNNReal_strict_mono htop₀
          exact hstrict
        exact htime (le_trans (le_of_lt htimeLt) hh₀.2)
      · subst h
        exact htime hh₀.2
    exact le_of_lt (lt_of_not_ge hnotle)


end LISPowerLaw.Proofs.TaggedPRM

end
