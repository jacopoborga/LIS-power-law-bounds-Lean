module

public import LISPowerLaw.Proofs.TwoTagBranching.T155Stopping
public import LISPowerLaw.Proofs.CellMeasurability.Lengths

/-! Restricting the two-tag strong-branching identity to past-measurable strata. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TwoTagBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

universe u

/-- The tagged fragment length is the positive part of the gap between the cell endpoints. -/
theorem t155_taggedFragmentLength_eq_endpoint_gap (f : C(I, ℝ)) (t : I) (h : ℝ) :
    taggedFragmentLength f t h =
      max 0 (((sSup (taggedCell f t h) : I) : ℝ) -
        ((sInf (taggedCell f t h) : I) : ℝ)) := by
  by_cases hne : (taggedCell f t h).Nonempty
  · have hEndpoints : sInf (taggedCell f t h) ≤ sSup (taggedCell f t h) := by
      obtain ⟨x, hx⟩ := hne
      exact le_trans (csInf_le (OrderBot.bddBelow _) hx)
        (le_csSup (OrderTop.bddAbove _) hx)
    have hEndpointsReal :
        ((sInf (taggedCell f t h) : I) : ℝ) ≤ ((sSup (taggedCell f t h) : I) : ℝ) := by
      exact_mod_cast hEndpoints
    rw [taggedFragmentLength]
    conv_lhs => rw [taggedCell_eq_Ioo_endpoints f t h hne]
    rw [unitInterval.volume_Ioo]
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hEndpointsReal),
      max_eq_right (sub_nonneg.mpr hEndpointsReal)]
  · have hEmpty : taggedCell f t h = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp [taggedFragmentLength, hEmpty]
    exact (sSup (∅ : Set I)).property.2
/-- Strictly crossing the stopped separating height is witnessed by a rational probe strictly
below the deterministic cutoff. -/
theorem twoTagStoppedBarrier_lt_iff_exists_rat_probe
    (f : C(I, ℝ)) (u v : I) {b : ℝ} (_hb : 0 < b) :
    twoTagStoppedBarrier f u v < (b : EReal) ↔
      ∃ q : Set.Ici (0 : ℚ), (q : ℚ) < b ∧
        twoTagAliveDistinctAtLevel f u v (q : ℚ) := by
  let a := max 0 (twoTagIntervalMinimum f u v)
  let G := u ∈ Set.Ioo (0 : I) 1 ∧ v ∈ Set.Ioo (0 : I) 1 ∧ u ≠ v ∧
    a < f u ∧ a < f v
  by_cases hG : G
  · have ha0 : 0 ≤ a := by dsimp [a]; positivity
    have hguard : u ∈ Set.Ioo (0 : I) 1 ∧ v ∈ Set.Ioo (0 : I) 1 ∧
        u ≠ v ∧ a < f u ∧ a < f v := by
      exact hG
    have hbarrier : twoTagStoppedBarrier f u v = (a : EReal) := by
      change (if u ∈ Set.Ioo (0 : I) 1 ∧ v ∈ Set.Ioo (0 : I) 1 ∧
        u ≠ v ∧ a < f u ∧ a < f v then (a : EReal) else ⊤) = (a : EReal)
      simp_all
    constructor
    · intro hτ
      have haB : a < b := by rw [hbarrier] at hτ; exact_mod_cast hτ
      obtain ⟨q, haq, hqb⟩ := exists_rat_btwn haB
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := le_trans ha0 haq.le
      let qI : Set.Ici (0 : ℚ) := ⟨q, by exact_mod_cast hq0⟩
      have hprobe := (twoTagStoppedBarrier_le_iff_probe f u v
        (h := (q : ℝ)) hq0).mp (by
          rw [hbarrier]
          exact_mod_cast (le_of_lt haq))
      rcases hprobe with ⟨r, hqle, hsplit⟩ | hsplit
      · exact ⟨r, lt_of_le_of_lt hqle (by exact_mod_cast hqb), hsplit⟩
      · exact ⟨qI, hqb, hsplit⟩
    · rintro ⟨q, hqb, hsplit⟩
      have hτq := (twoTagStoppedBarrier_le_iff_probe f u v
        (h := ((q : ℚ) : ℝ)) (by exact_mod_cast q.2)).mpr
          (Or.inl ⟨q, le_rfl, hsplit⟩)
      exact lt_of_le_of_lt hτq (by exact_mod_cast hqb)
  · have hguard : ¬ (u ∈ Set.Ioo (0 : I) 1 ∧ v ∈ Set.Ioo (0 : I) 1 ∧
        u ≠ v ∧ a < f u ∧ a < f v) := by
      exact hG
    have hbarrier : twoTagStoppedBarrier f u v = ⊤ := by
      change (if u ∈ Set.Ioo (0 : I) 1 ∧ v ∈ Set.Ioo (0 : I) 1 ∧
        u ≠ v ∧ a < f u ∧ a < f v then (a : EReal) else ⊤) = ⊤
      simp_all
    constructor
    · intro hτ
      rw [hbarrier] at hτ
      simp at hτ
    · rintro ⟨q, _hqb, hsplit⟩
      have hle := (twoTagStoppedBarrier_le_iff_probe f u v
        (h := ((q : ℚ) : ℝ)) (by exact_mod_cast q.2)).mpr
          (Or.inl ⟨q, le_rfl, hsplit⟩)
      have hFalse : False := by
        rw [hbarrier] at hle
        simp at hle
      exact hFalse.elim

/-- The strict stopped-barrier sublevel event is measurable in the branching-past sigma-algebra
at the cutoff. -/
theorem measurableSet_t155_twoTagStoppedBarrier_lt
    {Ω : Type*} [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U V : Ω → I) (h b : ℝ) (hh : 0 ≤ h) (hb : 0 < b) (hbh : b ≤ h) :
    MeasurableSet[branchingPast e s (t155PairTags U V) ⟨h, hh⟩]
      {ω | twoTagStoppedBarrier (e ω) (U ω) (V ω) < (b : EReal)} := by
  have hprobe := measurableSet_t155ExistsAliveDistinctProbeBeforeBound
    e s (t155PairTags U V) ⟨h, hh⟩ b ⟨0, by omega⟩ ⟨1, by omega⟩
  have hEq : {ω | twoTagStoppedBarrier (e ω) (U ω) (V ω) < (b : EReal)} =
      {ω | ∃ q : Set.Ici (0 : ℚ), (q : ℚ) < b ∧
        twoTagAliveDistinctAtLevel (e ω) (U ω) (V ω) (q : ℚ)} := by
    ext ω
    exact twoTagStoppedBarrier_lt_iff_exists_rat_probe (e ω) (U ω) (V ω) hb
  rw [hEq]
  have hprobeEq :
      {ω | ∃ q : Set.Ici (0 : ℚ), (q : ℚ) < b ∧
        twoTagAliveDistinctAtLevel (e ω) (U ω) (V ω) (q : ℚ)} =
      {ω | ∃ q : Set.Ici (0 : ℚ), (q : ℚ) < b ∧
        let left := (t155BranchingPastState e s (t155PairTags U V) ⟨h, hh⟩ ω).2.2
          ⟨0, by omega⟩ q
        let right := (t155BranchingPastState e s (t155PairTags U V) ⟨h, hh⟩ ω).2.2
          ⟨1, by omega⟩ q
        left.1 < left.2 ∧ right.1 < right.2 ∧ left ≠ right} := by
    ext ω
    constructor
    · rintro ⟨q, hqb, hsplit⟩
      have hqr : ((q : ℚ) : ℝ) ≤ h :=
        le_of_lt (lt_of_lt_of_le (by exact_mod_cast hqb) hbh)
      refine ⟨q, hqb, ?_⟩
      simpa [twoTagAliveDistinctAtLevel, t155BranchingPastState, t155PairTags,
        min_eq_left hqr] using hsplit
    · rintro ⟨q, hqb, hsplit⟩
      have hqr : ((q : ℚ) : ℝ) ≤ h :=
        le_of_lt (lt_of_lt_of_le (by exact_mod_cast hqb) hbh)
      refine ⟨q, hqb, ?_⟩
      simpa [twoTagAliveDistinctAtLevel, t155BranchingPastState, t155PairTags,
        min_eq_left hqr] using hsplit
  rw [hprobeEq]
  exact hprobe

/-- The stopped barrier is always nonnegative (or infinite). -/
theorem twoTagStoppedBarrier_nonneg (f : C(I, ℝ)) (u v : I) :
    (0 : EReal) ≤ twoTagStoppedBarrier f u v := by
  let a := max 0 (twoTagIntervalMinimum f u v)
  let G := u ∈ Set.Ioo (0 : I) 1 ∧ v ∈ Set.Ioo (0 : I) 1 ∧
    u ≠ v ∧ a < f u ∧ a < f v
  by_cases hG : G
  · have ha0 : 0 ≤ a := by dsimp [a]; positivity
    have hbarrier : twoTagStoppedBarrier f u v = (a : EReal) := by
      change (if G then (a : EReal) else ⊤) = (a : EReal)
      simp [hG]
    rw [hbarrier]
    exact_mod_cast ha0
  · have hbarrier : twoTagStoppedBarrier f u v = ⊤ := by
      change (if G then (a : EReal) else ⊤) = ⊤
      simp [hG]
    rw [hbarrier]
    exact le_top

/-- On the stopped event, the strict comparison with any nonnegative rational probe is
measurable in the same branching-past filtration. -/
theorem measurableSet_t155StoppedBarrier_lt_probe_inter_le
    {Ω : Type*} [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U V : Ω → I) (h : ℝ) (hh : 0 ≤ h) (q : Set.Ici (0 : ℚ)) :
    MeasurableSet[branchingPast e s (t155PairTags U V) ⟨h, hh⟩]
      {ω | twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal) ∧
        twoTagStoppedBarrier (e ω) (U ω) (V ω) < (((q : ℚ) : ℝ) : EReal)} := by
  have hle := measurableSet_twoTagStoppedBarrier_le e s U V ⟨h, hh⟩
  by_cases hq0 : (q : ℚ) = 0
  · have hEq : {ω | twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal) ∧
        twoTagStoppedBarrier (e ω) (U ω) (V ω) < (((q : ℚ) : ℝ) : EReal)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
      constructor
      · rintro ⟨_, hlt⟩
        have hlt0 : twoTagStoppedBarrier (e ω) (U ω) (V ω) < (0 : EReal) := by
          simpa [hq0] using hlt
        exact not_lt_of_ge (twoTagStoppedBarrier_nonneg (e ω) (U ω) (V ω)) hlt0
      · intro hfalse
        exact hfalse.elim
    rw [hEq]
    exact (branchingPast e s (t155PairTags U V) ⟨h, hh⟩).measurableSet_empty
  · have hqpos : 0 < ((q : ℚ) : ℝ) := by
      have hqpos' : (0 : ℚ) < q := lt_of_le_of_ne q.2 (Ne.symm hq0)
      exact_mod_cast hqpos'
    by_cases hqh : ((q : ℚ) : ℝ) ≤ h
    · have hlt := measurableSet_t155_twoTagStoppedBarrier_lt e s U V h
        ((q : ℚ) : ℝ) hh hqpos hqh
      have hEq : {ω | twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal) ∧
          twoTagStoppedBarrier (e ω) (U ω) (V ω) < (((q : ℚ) : ℝ) : EReal)} =
          {ω | twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal)} ∩
            {ω | twoTagStoppedBarrier (e ω) (U ω) (V ω) < (((q : ℚ) : ℝ) : EReal)} := by
        ext ω
        simp
      rw [hEq]
      exact hle.inter hlt
    · have hhq : h < ((q : ℚ) : ℝ) := lt_of_not_ge hqh
      have hEq : {ω | twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal) ∧
          twoTagStoppedBarrier (e ω) (U ω) (V ω) < (((q : ℚ) : ℝ) : EReal)} =
          {ω | twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal)} := by
        ext ω
        constructor
        · exact fun hx => hx.1
        · intro hω
          refine ⟨hω, ?_⟩
          exact lt_of_le_of_lt hω (EReal.coe_lt_coe_iff.mpr hhq)
      rw [hEq]
      exact hle

/-- A tagged cell at height `h` is the union of its cells at rational heights strictly above
`h`. -/
theorem taggedCell_eq_iUnion_ratAbove (f : C(I, ℝ)) (t : I) (h : ℝ) :
    taggedCell f t h = ⋃ q : ℚ, if h < (q : ℝ) then taggedCell f t (q : ℝ) else ∅ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ite_empty_right]
  constructor
  · intro hx
    have hsegment := FragmentCells.mem_taggedCell_iff f t x h |>.mp hx
    have hcompact : IsCompact (Set.uIcc t x) := isCompact_uIcc
    have hnonempty : (Set.uIcc t x).Nonempty := ⟨t, Set.left_mem_uIcc⟩
    obtain ⟨m, hm, hmin⟩ := hcompact.exists_isMinOn hnonempty f.continuous.continuousOn
    have hhm : h < f m := (hsegment hm).2
    obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hhm
    have hqsegment : Set.uIcc t x ⊆ excursionFragment f (q : ℝ) := by
      intro y hy
      have hyh := hsegment hy
      have hminy := hmin hy
      exact ⟨hyh.1, lt_of_lt_of_le hqhi hminy⟩
    have hxq : x ∈ taggedCell f t (q : ℝ) :=
      (FragmentCells.mem_taggedCell_iff f t x (q : ℝ)).mpr hqsegment
    exact ⟨q, hqlo, hxq⟩
  · rintro ⟨q, hq, hxq⟩
    exact (FragmentCells.taggedCell_antitone f t hq.le) hxq
/-- A stopped tagged cell is the union of the cells seen at capped rational probes strictly
above the stopping height. -/
theorem taggedCell_eq_iUnion_ratAbove_capped (f : C(I, ℝ)) (t : I) {a h : ℝ}
    (ha0 : 0 ≤ a) (hah : a ≤ h) :
    taggedCell f t a = ⋃ q : Set.Ici (0 : ℚ),
      if a < ((q : ℚ) : ℝ) then
        taggedCell f t (min ((q : ℚ) : ℝ) h) else ∅ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ite_empty_right]
  constructor
  · intro hx
    have hxUnion := hx
    rw [taggedCell_eq_iUnion_ratAbove] at hxUnion
    simp only [Set.mem_iUnion, Set.mem_ite_empty_right] at hxUnion
    obtain ⟨q, haq, hxq⟩ := hxUnion
    have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast le_trans ha0 haq.le
    let qI : Set.Ici (0 : ℚ) := ⟨q, hq0⟩
    refine ⟨qI, haq, ?_⟩
    by_cases hq : (q : ℝ) ≤ h
    · simpa [qI, min_eq_left hq] using hxq
    · have hhq : h < (q : ℝ) := lt_of_not_ge hq
      have hxq' : x ∈ taggedCell f t h :=
        (FragmentCells.taggedCell_antitone f t hhq.le) hxq
      simpa [qI, min_eq_right (le_of_lt hhq)] using hxq'
  · rintro ⟨q, haq, hxq⟩
    by_cases hq : (q : ℝ) ≤ h
    · have hxq' : x ∈ taggedCell f t (q : ℝ) := by
        simpa [min_eq_left hq] using hxq
      exact (FragmentCells.taggedCell_antitone f t (le_of_lt haq)) hxq'
    · have hhq : h < (q : ℝ) := lt_of_not_ge hq
      have hxq' : x ∈ taggedCell f t h := by
        simpa [min_eq_right (le_of_lt hhq)] using hxq
      exact (FragmentCells.taggedCell_antitone f t hah) hxq'

/-- The lower endpoint of a stopped cell is an infimum of its capped rational probes. -/
theorem t155_taggedCell_sInf_eq_iInf_ratAbove_capped (f : C(I, ℝ)) (t : I)
    {a h : ℝ} (ha0 : 0 ≤ a) (hah : a ≤ h) :
    sInf (taggedCell f t a) = ⨅ q : Set.Ici (0 : ℚ),
      if a < ((q : ℚ) : ℝ) then
        sInf (taggedCell f t (min ((q : ℚ) : ℝ) h)) else ⊤ := by
  rw [taggedCell_eq_iUnion_ratAbove_capped f t ha0 hah, sInf_iUnion]
  apply iInf_congr
  intro q
  by_cases hq : a < (q : ℝ) <;> simp [hq]

/-- The upper endpoint of a stopped cell is a supremum of its capped rational probes. -/
theorem t155_taggedCell_sSup_eq_iSup_ratAbove_capped (f : C(I, ℝ)) (t : I)
    {a h : ℝ} (ha0 : 0 ≤ a) (hah : a ≤ h) :
    sSup (taggedCell f t a) = ⨆ q : Set.Ici (0 : ℚ),
      if a < ((q : ℚ) : ℝ) then
        sSup (taggedCell f t (min ((q : ℚ) : ℝ) h)) else ⊥ := by
  rw [taggedCell_eq_iUnion_ratAbove_capped f t ha0 hah, sSup_iUnion]
  apply iSup_congr
  intro q
  by_cases hq : a < (q : ℝ) <;> simp [hq]

private noncomputable def t155RatUnitPoint (q : ℚ) : I :=
  ⟨max 0 (min 1 (q : ℝ)), ⟨le_max_left _ _, max_le_iff.mpr ⟨by norm_num,
    min_le_left _ _⟩⟩⟩

/-- The lower endpoint of a tagged cell is jointly measurable in the path, tag, and height. -/
theorem measurable_t155_taggedCell_sInf_joint :
    Measurable fun z : C(I, ℝ) × I × ℝ =>
      sInf (taggedCell z.1 z.2.1 z.2.2) := by
  refine measurable_of_Iio fun r => ?_
  have hmem (q : ℚ) : MeasurableSet {z : C(I, ℝ) × I × ℝ |
      t155RatUnitPoint q ∈ taggedCell z.1 z.2.1 z.2.2} := by
    have hmap : Measurable fun z : C(I, ℝ) × I × ℝ =>
        (z.1, z.2.1, z.2.2, t155RatUnitPoint q) := by fun_prop
    exact LISPowerLaw.Proofs.CellMeasurability.measurableSet_mem_taggedCell.preimage
      hmap
  have hlt (q : ℚ) : MeasurableSet {z : C(I, ℝ) × I × ℝ |
      t155RatUnitPoint q < r} := by
    exact measurableSet_lt measurable_const measurable_const
  have hEq : {z : C(I, ℝ) × I × ℝ |
      sInf (taggedCell z.1 z.2.1 z.2.2) < r} =
      ⋃ q : ℚ, {z | t155RatUnitPoint q ∈ taggedCell z.1 z.2.1 z.2.2 ∧
        t155RatUnitPoint q < r} := by
    ext z
    constructor
    · intro hz
      change sInf (taggedCell z.1 z.2.1 z.2.2) < r at hz
      obtain ⟨x, hx, hxr⟩ := sInf_lt_iff.mp hz
      have hne : (taggedCell z.1 z.2.1 z.2.2).Nonempty := ⟨x, hx⟩
      have hends := taggedCell_eq_Ioo_endpoints z.1 z.2.1 z.2.2 hne
      rw [hends] at hx
      have hInfHi :
          ((sInf (taggedCell z.1 z.2.1 z.2.2) : I) : ℝ) <
            ((sSup (taggedCell z.1 z.2.1 z.2.2) : I) : ℝ) := by
        exact_mod_cast lt_trans hx.1 hx.2
      have hzReal : ((sInf (taggedCell z.1 z.2.1 z.2.2) : I) : ℝ) < (r : ℝ) := by
        exact_mod_cast hz
      have hbound : ((sInf (taggedCell z.1 z.2.1 z.2.2) : I) : ℝ) <
          min ((sSup (taggedCell z.1 z.2.1 z.2.2) : I) : ℝ) (r : ℝ) := by
        exact lt_min_iff.mpr ⟨hInfHi, hzReal⟩
      obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hbound
      have hqI : (t155RatUnitPoint q : ℝ) = q := by
        have hq0 : 0 ≤ (q : ℝ) := le_trans (sInf (taggedCell z.1 z.2.1 z.2.2)).property.1 hqlo.le
        have hq1 : (q : ℝ) ≤ 1 :=
          le_trans (le_of_lt (lt_of_lt_of_le hqhi (min_le_left _ _)))
            (sSup (taggedCell z.1 z.2.1 z.2.2)).property.2
        simp [t155RatUnitPoint, max_eq_right hq0, min_eq_right hq1]
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      constructor
      · rw [hends]
        constructor
        · change ((sInf (taggedCell z.1 z.2.1 z.2.2) : I) : ℝ) <
            (t155RatUnitPoint q : ℝ)
          rw [hqI]
          exact hqlo
        · change (t155RatUnitPoint q : ℝ) <
            ((sSup (taggedCell z.1 z.2.1 z.2.2) : I) : ℝ)
          rw [hqI]
          exact lt_of_lt_of_le hqhi (min_le_left _ _)
      · change (t155RatUnitPoint q : ℝ) < (r : ℝ)
        rw [hqI]
        exact lt_of_lt_of_le hqhi (min_le_right _ _)
    · intro hz
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hz
      exact lt_of_le_of_lt (sInf_le hq.1) hq.2
  change MeasurableSet {z : C(I, ℝ) × I × ℝ |
    sInf (taggedCell z.1 z.2.1 z.2.2) < r}
  rw [hEq]
  exact MeasurableSet.iUnion fun q => (hmem q).inter (hlt q)

/-- The upper endpoint of a tagged cell is jointly measurable in the path, tag, and height. -/
theorem measurable_t155_taggedCell_sSup_joint :
    Measurable fun z : C(I, ℝ) × I × ℝ =>
      sSup (taggedCell z.1 z.2.1 z.2.2) := by
  refine measurable_of_Ioi fun r => ?_
  have hmem (q : ℚ) : MeasurableSet {z : C(I, ℝ) × I × ℝ |
      t155RatUnitPoint q ∈ taggedCell z.1 z.2.1 z.2.2} := by
    have hmap : Measurable fun z : C(I, ℝ) × I × ℝ =>
        (z.1, z.2.1, z.2.2, t155RatUnitPoint q) := by fun_prop
    exact LISPowerLaw.Proofs.CellMeasurability.measurableSet_mem_taggedCell.preimage hmap
  have hlt (q : ℚ) : MeasurableSet {z : C(I, ℝ) × I × ℝ |
      r < t155RatUnitPoint q} := measurableSet_lt measurable_const measurable_const
  have hEq : {z : C(I, ℝ) × I × ℝ |
      r < sSup (taggedCell z.1 z.2.1 z.2.2)} =
      ⋃ q : ℚ, {z | t155RatUnitPoint q ∈ taggedCell z.1 z.2.1 z.2.2 ∧
        r < t155RatUnitPoint q} := by
    ext z
    constructor
    · intro hz
      change (r : I) < sSup (taggedCell z.1 z.2.1 z.2.2) at hz
      obtain ⟨x, hx, hrx⟩ := lt_sSup_iff.mp hz
      have hne : (taggedCell z.1 z.2.1 z.2.2).Nonempty := ⟨x, hx⟩
      have hends := taggedCell_eq_Ioo_endpoints z.1 z.2.1 z.2.2 hne
      rw [hends] at hx
      have hbound : max ((sInf (taggedCell z.1 z.2.1 z.2.2) : I) : ℝ) (r : ℝ) <
          ((sSup (taggedCell z.1 z.2.1 z.2.2) : I) : ℝ) := by
        rw [max_lt_iff]
        exact ⟨by exact_mod_cast lt_trans hx.1 hx.2,
          by exact_mod_cast lt_trans hrx hx.2⟩
      obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hbound
      have hq0 : 0 ≤ (q : ℝ) := by
        exact le_trans (sInf (taggedCell z.1 z.2.1 z.2.2)).property.1
          (le_trans (le_max_left _ _) hqlo.le)
      have hq1 : (q : ℝ) ≤ 1 := le_trans (le_of_lt hqhi)
        (sSup (taggedCell z.1 z.2.1 z.2.2)).property.2
      have hqI : (t155RatUnitPoint q : ℝ) = q := by
        simp [t155RatUnitPoint, max_eq_right hq0, min_eq_right hq1]
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      constructor
      · rw [hends]
        constructor
        · change ((sInf (taggedCell z.1 z.2.1 z.2.2) : I) : ℝ) <
            (t155RatUnitPoint q : ℝ)
          rw [hqI]
          exact lt_of_le_of_lt (le_max_left _ _) hqlo
        · change (t155RatUnitPoint q : ℝ) <
            ((sSup (taggedCell z.1 z.2.1 z.2.2) : I) : ℝ)
          rw [hqI]
          exact hqhi
      · change (r : ℝ) < (t155RatUnitPoint q : ℝ)
        rw [hqI]
        exact lt_of_le_of_lt (le_max_right _ _) hqlo
    · intro hz
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hz
      exact lt_of_lt_of_le hq.2 (le_csSup (OrderTop.bddAbove _) hq.1)
  change MeasurableSet {z : C(I, ℝ) × I × ℝ |
    r < sSup (taggedCell z.1 z.2.1 z.2.2)}
  rw [hEq]
  exact MeasurableSet.iUnion fun q => (hmem q).inter (hlt q)

/-- The stopped lower endpoint, restricted to the stopped-at-`h` event, is measurable in
branching-past. -/
theorem measurable_t155_stoppedCell_sInf_on_le
    {Ω : Type*} [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U V : Ω → I) (h : ℝ) (hh : 0 ≤ h) (i : Fin 2) :
    Measurable[branchingPast e s (t155PairTags U V) ⟨h, hh⟩]
      (fun ω => if twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal) then
      sInf (taggedCell (e ω) (t155PairTags U V i ω)
          (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal) else ⊤) := by
  classical
  let τ : Ω → EReal := fun ω => twoTagStoppedBarrier (e ω) (U ω) (V ω)
  let F := branchingPast e s (t155PairTags U V) ⟨h, hh⟩
  let obs : ∀ q : Set.Ici (0 : ℚ), Ω → I := fun q ω =>
    ((t155BranchingPastState e s (t155PairTags U V) ⟨h, hh⟩ ω).2.2 i q).1
  let term : ∀ q : Set.Ici (0 : ℚ), Ω → I := fun q ω =>
    if τ ω ≤ (h : EReal) ∧ τ ω < (((q : ℚ) : ℝ) : EReal) then obs q ω else ⊤
  have hterm : ∀ q : Set.Ici (0 : ℚ), Measurable[F] (term q) := by
    intro q
    have hcond : MeasurableSet[F]
        {ω | τ ω ≤ (h : EReal) ∧ τ ω < (((q : ℚ) : ℝ) : EReal)} := by
      simpa [τ, F] using
        measurableSet_t155StoppedBarrier_lt_probe_inter_le e s U V h hh q
    have hobs : Measurable[F] (obs q) := by
      exact (measurable_fst.comp
        (measurable_t155CellEndpointObservation e s (t155PairTags U V)
          ⟨h, hh⟩ i q))
    simpa [term] using Measurable.ite hcond hobs measurable_const
  have hmeas : Measurable[F] (fun ω => ⨅ q : Set.Ici (0 : ℚ), term q ω) :=
    Measurable.iInf hterm
  convert hmeas using 1
  funext ω
  by_cases hτ : τ ω ≤ (h : EReal)
  · let a := max (0 : ℝ) (twoTagIntervalMinimum (e ω) (U ω) (V ω))
    let G := U ω ∈ Set.Ioo (0 : I) 1 ∧ V ω ∈ Set.Ioo (0 : I) 1 ∧
      U ω ≠ V ω ∧ a < (e ω) (U ω) ∧ a < (e ω) (V ω)
    have hG : G := by
      by_contra hn
      have htop : τ ω = ⊤ := by
        change (if G then (a : EReal) else ⊤) = ⊤
        simp [hn]
      rw [htop] at hτ
      simp at hτ
    have hbar : τ ω = (a : EReal) := by
      change (if G then (a : EReal) else ⊤) = (a : EReal)
      simp [hG]
    have hr : (τ ω).toReal =
        max (0 : ℝ) (twoTagIntervalMinimum (e ω) (U ω) (V ω)) := by
      rw [hbar]
      simp only [EReal.toReal_coe]
      rfl
    have hr0 : 0 ≤ (τ ω).toReal := by rw [hr]; positivity
    have hrh : (τ ω).toReal ≤ h := by
      have h' : max 0 (twoTagIntervalMinimum (e ω) (U ω) (V ω)) ≤ h := by
        have hτ' := hτ
        rw [hbar] at hτ'
        exact EReal.coe_le_coe_iff.mp hτ'
      simpa [hr] using h'
    have haH : a ≤ h := by
      change max (0 : ℝ) (twoTagIntervalMinimum (e ω) (U ω) (V ω)) ≤ h
      simpa only [hr] using hrh
    simp [τ, hτ]
    change sInf (taggedCell (e ω) (t155PairTags U V i ω) (τ ω).toReal) =
      ⨅ q : Set.Ici (0 : ℚ), term q ω
    rw [t155_taggedCell_sInf_eq_iInf_ratAbove_capped
      (e ω) (t155PairTags U V i ω) hr0 hrh]
    apply iInf_congr
    intro q
    have hcond : (τ ω ≤ (h : EReal) ∧
        τ ω < (((q : ℚ) : ℝ) : EReal)) ↔ (τ ω).toReal < ((q : ℚ) : ℝ) := by
      rw [hbar]
      simp only [EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff, EReal.toReal_coe]
      constructor
      · exact fun hx => hx.2
      · exact fun hx => ⟨haH, hx⟩
    by_cases hq : (τ ω).toReal < ((q : ℚ) : ℝ)
    · simp [term, hcond, hq, obs, t155BranchingPastState]
    · simp [term, hcond, hq, obs, t155BranchingPastState]
  · simp [τ, term, hτ]


/-- The stopped upper endpoint, restricted to the stopped-at-`h` event, is measurable in
branching-past. -/
theorem measurable_t155_stoppedCell_sSup_on_le
    {Ω : Type*} [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U V : Ω → I) (h : ℝ) (hh : 0 ≤ h) (i : Fin 2) :
    Measurable[branchingPast e s (t155PairTags U V) ⟨h, hh⟩]
      (fun ω => if twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal) then
      sSup (taggedCell (e ω) (t155PairTags U V i ω)
          (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal) else ⊥) := by
  classical
  let τ : Ω → EReal := fun ω => twoTagStoppedBarrier (e ω) (U ω) (V ω)
  let F := branchingPast e s (t155PairTags U V) ⟨h, hh⟩
  let obs : ∀ q : Set.Ici (0 : ℚ), Ω → I := fun q ω =>
    ((t155BranchingPastState e s (t155PairTags U V) ⟨h, hh⟩ ω).2.2 i q).2
  let term : ∀ q : Set.Ici (0 : ℚ), Ω → I := fun q ω =>
    if τ ω ≤ (h : EReal) ∧ τ ω < (((q : ℚ) : ℝ) : EReal) then obs q ω else ⊥
  have hterm : ∀ q : Set.Ici (0 : ℚ), Measurable[F] (term q) := by
    intro q
    have hcond : MeasurableSet[F]
        {ω | τ ω ≤ (h : EReal) ∧ τ ω < (((q : ℚ) : ℝ) : EReal)} := by
      simpa [τ, F] using
        measurableSet_t155StoppedBarrier_lt_probe_inter_le e s U V h hh q
    have hobs : Measurable[F] (obs q) := by
      exact (measurable_snd.comp
        (measurable_t155CellEndpointObservation e s (t155PairTags U V)
          ⟨h, hh⟩ i q))
    simpa [term] using Measurable.ite hcond hobs measurable_const
  have hmeas : Measurable[F] (fun ω => ⨆ q : Set.Ici (0 : ℚ), term q ω) :=
    Measurable.iSup hterm
  convert hmeas using 1
  funext ω
  by_cases hτ : τ ω ≤ (h : EReal)
  · let a := max (0 : ℝ) (twoTagIntervalMinimum (e ω) (U ω) (V ω))
    let G := U ω ∈ Set.Ioo (0 : I) 1 ∧ V ω ∈ Set.Ioo (0 : I) 1 ∧
      U ω ≠ V ω ∧ a < (e ω) (U ω) ∧ a < (e ω) (V ω)
    have hG : G := by
      by_contra hn
      have htop : τ ω = ⊤ := by
        change (if G then (a : EReal) else ⊤) = ⊤
        simp [hn]
      rw [htop] at hτ
      simp at hτ
    have hbar : τ ω = (a : EReal) := by
      change (if G then (a : EReal) else ⊤) = (a : EReal)
      simp [hG]
    have hr : (τ ω).toReal =
        max (0 : ℝ) (twoTagIntervalMinimum (e ω) (U ω) (V ω)) := by
      rw [hbar]
      simp only [EReal.toReal_coe]
      rfl
    have hr0 : 0 ≤ (τ ω).toReal := by rw [hr]; positivity
    have hrh : (τ ω).toReal ≤ h := by
      have h' : max 0 (twoTagIntervalMinimum (e ω) (U ω) (V ω)) ≤ h := by
        have hτ' := hτ
        rw [hbar] at hτ'
        exact EReal.coe_le_coe_iff.mp hτ'
      simpa [hr] using h'
    have haH : a ≤ h := by
      change max (0 : ℝ) (twoTagIntervalMinimum (e ω) (U ω) (V ω)) ≤ h
      simpa only [hr] using hrh
    simp [τ, hτ]
    change sSup (taggedCell (e ω) (t155PairTags U V i ω) (τ ω).toReal) =
      ⨆ q : Set.Ici (0 : ℚ), term q ω
    rw [t155_taggedCell_sSup_eq_iSup_ratAbove_capped
      (e ω) (t155PairTags U V i ω) hr0 hrh]
    apply iSup_congr
    intro q
    have hcond : (τ ω ≤ (h : EReal) ∧
        τ ω < (((q : ℚ) : ℝ) : EReal)) ↔ (τ ω).toReal < ((q : ℚ) : ℝ) := by
      rw [hbar]
      simp only [EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff, EReal.toReal_coe]
      constructor
      · exact fun hx => hx.2
      · exact fun hx => ⟨haH, hx⟩
    by_cases hq : (τ ω).toReal < ((q : ℚ) : ℝ)
    · simp [term, hcond, hq, obs, t155BranchingPastState]
    · simp [term, hcond, hq, obs, t155BranchingPastState]
  · simp [τ, term, hτ]

/-- A stopped tagged-cell length, restricted to the stopped-at-`h` event, is measurable in
branching-past. -/
theorem measurable_t155_stoppedCellLength_on_le
    {Ω : Type*} [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U V : Ω → I) (h : ℝ) (hh : 0 ≤ h) (i : Fin 2) :
    Measurable[branchingPast e s (t155PairTags U V) ⟨h, hh⟩]
      (fun ω => if twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal) then
        taggedFragmentLength (e ω) (t155PairTags U V i ω)
          (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal else 0) := by
  let F := branchingPast e s (t155PairTags U V) ⟨h, hh⟩
  let τ : Ω → EReal := fun ω => twoTagStoppedBarrier (e ω) (U ω) (V ω)
  let lo : Ω → I := fun ω => if τ ω ≤ (h : EReal) then
    sInf (taggedCell (e ω) (t155PairTags U V i ω) (τ ω).toReal) else ⊤
  let hi : Ω → I := fun ω => if τ ω ≤ (h : EReal) then
    sSup (taggedCell (e ω) (t155PairTags U V i ω) (τ ω).toReal) else ⊥
  have hlo : Measurable[F] lo := by
    simpa [F, lo, τ] using measurable_t155_stoppedCell_sInf_on_le e s U V h hh i
  have hhi : Measurable[F] hi := by
    simpa [F, hi, τ] using measurable_t155_stoppedCell_sSup_on_le e s U V h hh i
  have hgap : Measurable[F] (fun ω => (hi ω : ℝ) - (lo ω : ℝ)) := by
    have hgap' : Measurable fun z : I × I => (z.2 : ℝ) - (z.1 : ℝ) := by fun_prop
    exact hgap'.comp (Measurable.prodMk hlo hhi)
  have hmax : Measurable[F] (fun ω => max 0 ((hi ω : ℝ) - (lo ω : ℝ))) :=
    measurable_const.max hgap
  have hcond : MeasurableSet[F] {ω | τ ω ≤ (h : EReal)} := by
    simpa [F, τ] using measurableSet_twoTagStoppedBarrier_le e s U V ⟨h, hh⟩
  have hmeas : Measurable[F] (fun ω =>
      if τ ω ≤ (h : EReal) then max 0 ((hi ω : ℝ) - (lo ω : ℝ)) else 0) :=
    Measurable.ite hcond hmax measurable_const
  convert hmeas using 1
  funext ω
  by_cases hτ : τ ω ≤ (h : EReal)
  · have hlo' : lo ω = sInf (taggedCell (e ω) (t155PairTags U V i ω) (τ ω).toReal) := by
      simp [lo, hτ]
    have hhi' : hi ω = sSup (taggedCell (e ω) (t155PairTags U V i ω) (τ ω).toReal) := by
      simp [hi, hτ]
    simp [τ, hτ]
    rw [hlo', hhi']
    exact t155_taggedFragmentLength_eq_endpoint_gap (e ω)
      (t155PairTags U V i ω) (τ ω).toReal
  · simp [τ, hτ]

/-- The pair of stopped cell lengths is branching-past measurable on every stopped-at-`h`
event. -/
theorem measurable_t155_twoTagStoppedCellLengths_on_le
    {Ω : Type*} [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U V : Ω → I) (h : ℝ) (hh : 0 ≤ h) :
    Measurable[branchingPast e s (t155PairTags U V) ⟨h, hh⟩]
      (fun ω => if twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal) then
        (taggedFragmentLength (e ω) (U ω)
            (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal,
          taggedFragmentLength (e ω) (V ω)
            (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal) else (0, 0)) := by
  let l₀ : Ω → ℝ := fun ω =>
    if twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal) then
      taggedFragmentLength (e ω) (U ω)
        (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal else 0
  let l₁ : Ω → ℝ := fun ω =>
    if twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal) then
      taggedFragmentLength (e ω) (V ω)
        (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal else 0
  have hl₀ : Measurable[branchingPast e s (t155PairTags U V) ⟨h, hh⟩] l₀ := by
    simpa [l₀, t155PairTags] using
      measurable_t155_stoppedCellLength_on_le e s U V h hh ⟨0, by omega⟩
  have hl₁ : Measurable[branchingPast e s (t155PairTags U V) ⟨h, hh⟩] l₁ := by
    simpa [l₁, t155PairTags] using
      measurable_t155_stoppedCellLength_on_le e s U V h hh ⟨1, by omega⟩
  have hpair := Measurable.prodMk hl₀ hl₁
  convert hpair using 1
  funext ω
  by_cases hτ : twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal) <;>
    simp [l₀, l₁, hτ]

/-- Every measurable stratum of the two stopped cell lengths, intersected with the event that
the stopping barrier is at most `h`, belongs to the branching-past sigma-algebra at `h`. -/
theorem measurableSet_t155_twoTagStoppedCellLengths_stratum
    {Ω : Type*} [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U V : Ω → I) (h : ℝ) (hh : 0 ≤ h) (B : Set (ℝ × ℝ))
    (hB : MeasurableSet B) :
    MeasurableSet[branchingPast e s (t155PairTags U V) ⟨h, hh⟩]
      ({ω | (taggedFragmentLength (e ω) (U ω)
          (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal,
        taggedFragmentLength (e ω) (V ω)
          (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal) ∈ B} ∩
        {ω | twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal)}) := by
  let Y : Ω → ℝ × ℝ := fun ω =>
    if twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal) then
      (taggedFragmentLength (e ω) (U ω)
          (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal,
        taggedFragmentLength (e ω) (V ω)
          (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal) else (0, 0)
  have hY : Measurable[branchingPast e s (t155PairTags U V) ⟨h, hh⟩] Y := by
    simpa [Y] using measurable_t155_twoTagStoppedCellLengths_on_le e s U V h hh
  have hτ : MeasurableSet[branchingPast e s (t155PairTags U V) ⟨h, hh⟩]
      {ω | twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal)} :=
    measurableSet_twoTagStoppedBarrier_le e s U V ⟨h, hh⟩
  have hEq :
      ({ω | (taggedFragmentLength (e ω) (U ω)
          (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal,
        taggedFragmentLength (e ω) (V ω)
          (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal) ∈ B} ∩
        {ω | twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal)}) =
      {ω | Y ω ∈ B} ∩
        {ω | twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal)} := by
    ext ω
    by_cases hω : twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal) <;>
      simp [Y, hω]
  rw [hEq]
  exact (hY hB).inter hτ

/-- With measurable paths and tags, the two stopped cell lengths are measurable in the ambient
sigma-algebra. -/
theorem measurable_t155_twoTagStoppedCellLengths
    {Ω : Type*} [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (U V : Ω → I)
    (he : Measurable e) (hU : Measurable U) (hV : Measurable V) :
    Measurable (fun ω =>
      (taggedFragmentLength (e ω) (U ω)
          (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal,
        taggedFragmentLength (e ω) (V ω)
          (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal)) := by
  classical
  have hmin := measurable_twoTagIntervalMinimum_comp e U V he hU hV
  have hevalU : Measurable fun ω => e ω (U ω) :=
    continuous_eval.measurable.comp (he.prodMk hU)
  have hevalV : Measurable fun ω => e ω (V ω) :=
    continuous_eval.measurable.comp (he.prodMk hV)
  have hUint : MeasurableSet {ω | U ω ∈ Set.Ioo (0 : I) 1} :=
    (isOpen_Ioo.measurableSet).preimage hU
  have hVint : MeasurableSet {ω | V ω ∈ Set.Ioo (0 : I) 1} :=
    (isOpen_Ioo.measurableSet).preimage hV
  have hUVeq : MeasurableSet {ω | U ω = V ω} :=
    isClosed_diagonal.measurableSet.preimage (hU.prodMk hV)
  have hUVneq : MeasurableSet {ω | U ω ≠ V ω} := by
    simpa [Set.compl_ofPred] using hUVeq.compl
  have hbase : Measurable fun ω => max 0
      (twoTagIntervalMinimum (e ω) (U ω) (V ω)) := measurable_const.max hmin
  have hUhigh : MeasurableSet {ω | max 0
      (twoTagIntervalMinimum (e ω) (U ω) (V ω)) < e ω (U ω)} :=
    measurableSet_lt hbase hevalU
  have hVhigh : MeasurableSet {ω | max 0
      (twoTagIntervalMinimum (e ω) (U ω) (V ω)) < e ω (V ω)} :=
    measurableSet_lt hbase hevalV
  let G : Ω → Prop := fun ω => U ω ∈ Set.Ioo (0 : I) 1 ∧
    V ω ∈ Set.Ioo (0 : I) 1 ∧ U ω ≠ V ω ∧
      max 0 (twoTagIntervalMinimum (e ω) (U ω) (V ω)) < e ω (U ω) ∧
      max 0 (twoTagIntervalMinimum (e ω) (U ω) (V ω)) < e ω (V ω)
  have hguard : MeasurableSet {ω | G ω} := by
    simpa [G, Set.ofPred_and] using
      hUint.inter (hVint.inter (hUVneq.inter (hUhigh.inter hVhigh)))
  have hbarrierValue : Measurable fun ω =>
      ((max 0 (twoTagIntervalMinimum (e ω) (U ω) (V ω))) : EReal) :=
    measurable_coe_real_ereal.comp hbase
  have hbarrier : Measurable fun ω => twoTagStoppedBarrier (e ω) (U ω) (V ω) := by
    have hpiece : Measurable fun ω =>
        if G ω then
          ((max 0 (twoTagIntervalMinimum (e ω) (U ω) (V ω))) : EReal) else ⊤ :=
      Measurable.ite hguard hbarrierValue measurable_const
    change Measurable (fun ω => if G ω then
      ((max 0 (twoTagIntervalMinimum (e ω) (U ω) (V ω))) : EReal) else ⊤)
    exact hpiece
  have hheight : Measurable fun ω =>
      (twoTagStoppedBarrier (e ω) (U ω) (V ω)).toReal :=
    measurable_ereal_toReal.comp hbarrier
  have hlenU := CellMeasurability.measurable_taggedFragmentLength.comp
    (he.prodMk (hU.prodMk hheight))
  have hlenV := CellMeasurability.measurable_taggedFragmentLength.comp
    (he.prodMk (hV.prodMk hheight))
  dsimp only [Function.comp_def] at hlenU hlenV
  exact hlenU.prodMk hlenV
/-- T128's two-tag child-law identity remains valid after restricting the good-branch event to a
measurable stratum in the stopped filtration. This is the form needed to freeze random cell-length
cutoffs on dyadic bands. -/
theorem apply_T128_to_twoTag_goodBranch_subset
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin 2 → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (h128 : GateStatements.excursion_strong_branching.{u})
    (hU : HasLaw (fun ω i => U i ω) (Measure.pi fun _ : Fin 2 => (volume : Measure I)) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
      (fun ω i => U i ω) P)
    (τ : Ω → EReal)
    (hτ : ∀ h : ℝ, ∀ hh : 0 ≤ h,
      MeasurableSet[branchingPast e s U ⟨h, hh⟩] {ω | τ ω ≤ h})
    (J : Finset (Fin 2)) (π : Fin 2 → Fin 2) (A B : Set Ω)
    (hA : MeasurableSet A)
    (hAτ : ∀ h : ℝ, ∀ hh : 0 ≤ h,
      MeasurableSet[branchingPast e s U ⟨h, hh⟩] (A ∩ {ω | τ ω ≤ h}))
    (hB : MeasurableSet B)
    (hBτ : ∀ h : ℝ, ∀ hh : 0 ≤ h,
      MeasurableSet[branchingPast e s U ⟨h, hh⟩] (B ∩ {ω | τ ω ≤ h}))
    (hAJ : ∀ ω ∈ A, ∃ h : ℝ, τ ω = h ∧ 0 ≤ h ∧
      (∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω) h) ∧
      ∀ i ∈ J, ∀ j ∈ J,
        U j ω ∈ taggedCell (e ω) (U i ω) h ↔ π i = π j)
    (φ : (J → ((I → ℝ) × (ℕ → Sign → Prop)) × ℝ) → ℝ≥0∞)
    (hφ : Measurable φ) :
    ∫⁻ ω in A ∩ B, φ (fun i =>
        if hlt : sInf (taggedCell (e ω) (U i ω) (τ ω).toReal) <
            sSup (taggedCell (e ω) (U i ω) (τ ω).toReal) then
          cellChild (e ω) (s ω) _ _ hlt (τ ω).toReal (U i ω)
        else ((0, fun _ _ => False), 0)) ∂P =
      P (A ∩ B) * ∫⁻ z, φ (fun i => (z.1 (π i), z.2 i))
        ∂((Measure.pi fun _ : Fin 2 => P.map fun ω =>
            ((fun t => e ω t : I → ℝ), cellSignRelation (e ω) (s ω) 0 1 zero_lt_one 0)).prod
          (Measure.pi fun _ : J => (volume : Measure ℝ).restrict (Set.Icc 0 1))) := by
  let A' : Set Ω := A ∩ B
  have hA' : MeasurableSet A' := hA.inter hB
  have hA'τ : ∀ h : ℝ, ∀ hh : 0 ≤ h,
      MeasurableSet[branchingPast e s U ⟨h, hh⟩]
        (A' ∩ {ω | τ ω ≤ h}) := by
    intro h hh
    have hleft := hAτ h hh
    have hright := hBτ h hh
    have hEq : A' ∩ {ω | τ ω ≤ h} =
        (A ∩ {ω | τ ω ≤ h}) ∩ (B ∩ {ω | τ ω ≤ h}) := by
      ext ω
      simp [A', and_assoc, and_left_comm, and_comm]
    rw [hEq]
    exact hleft.inter hright
  have hAJ' : ∀ ω ∈ A', ∃ h : ℝ, τ ω = h ∧ 0 ≤ h ∧
      (∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω) h) ∧
      ∀ i ∈ J, ∀ j ∈ J,
        U j ω ∈ taggedCell (e ω) (U i ω) h ↔ π i = π j := by
    intro ω hω
    exact hAJ ω hω.1
  have hresult := h128 P p hp0 hp1 e s 2 U he_meas he hs hes hU hU_ind τ hτ
    J π A' hA' hA'τ hAJ' φ hφ
  simpa only [A'] using hresult

/-- Rectangle tests determine a finite measure on the product space. This is the π-system
extension step used after applying T128 to length strata. -/
theorem t155_measure_eq_prod_of_rectangle_tests
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure (α × β)) [IsFiniteMeasure μ] (ν : Measure α) (γ : Measure β)
    [SFinite γ]
    (hrect : ∀ s t, MeasurableSet s → MeasurableSet t →
      μ (s ×ˢ t) = ν s * γ t) :
    μ = ν.prod γ := by
  apply Measure.ext_prod
  intro s t hs ht
  calc
    μ (s ×ˢ t) = ν s * γ t := hrect s t hs ht
    _ = (ν.prod γ) (s ×ˢ t) := (Measure.prod_prod s t).symm
/-- Measurable rectangle indicator tests for a joint random variable imply its mapped law is
the product of the first marginal and the prescribed second law. -/
theorem t155_map_eq_prod_of_rectangle_indicator_integrals
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure Ω) (g : Ω → α × β) (ν : Measure α) (γ : Measure β)
    [IsFiniteMeasure (Measure.map g μ)] [SFinite γ] (hg : Measurable g)
    (hrect : ∀ s t, MeasurableSet s → MeasurableSet t →
      ∫⁻ ω, (s ×ˢ t).indicator (fun _ => (1 : ℝ≥0∞)) (g ω) ∂μ = ν s * γ t) :
    Measure.map g μ = ν.prod γ := by
  apply t155_measure_eq_prod_of_rectangle_tests (Measure.map g μ) ν γ
  intro s t hs ht
  calc
    Measure.map g μ (s ×ˢ t) =
        ∫⁻ z, (s ×ˢ t).indicator (fun _ => (1 : ℝ≥0∞)) z ∂Measure.map g μ :=
      (lintegral_indicator_one (hs.prod ht)).symm
    _ = ∫⁻ ω, (s ×ˢ t).indicator (fun _ => (1 : ℝ≥0∞)) (g ω) ∂μ :=
      lintegral_map (measurable_const.indicator (hs.prod ht)) hg
    _ = ν s * γ t := hrect s t hs ht
/-- The product-law integral can be evaluated fiber by fiber; a uniform child bound therefore
integrates against the stopped-length marginal. -/
theorem t155_lintegral_prod_le_of_inner_bound
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) (γ : Measure β) [SFinite γ]
    (Ψ : α × β → ℝ≥0∞) (hΨ : Measurable Ψ)
    (F : α → ℝ≥0∞)
    (hinner : ∀ x, ∫⁻ y, Ψ (x, y) ∂γ ≤ F x) :
    ∫⁻ z, Ψ z ∂(ν.prod γ) ≤ ∫⁻ x, F x ∂ν := by
  rw [lintegral_prod Ψ hΨ.aemeasurable]
  exact lintegral_mono hinner

end LISPowerLaw.Proofs.TwoTagBranching

end
