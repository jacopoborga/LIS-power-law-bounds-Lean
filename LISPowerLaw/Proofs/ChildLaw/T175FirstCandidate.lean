module

public import Mathlib
public import LISPowerLaw.Proofs.ChildLaw.T175Stopping

@[expose] public section

namespace LISPowerLaw.Proofs.ChildLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- To test membership in the parent cell at every level below a positive height, it is enough
to test nonnegative rational levels below that height. -/
theorem taggedCell_parentMembership_iff_rationalLevels (f : C(I, ℝ))
    {u v : I} {h : ℝ} (hh : 0 < h) :
    (∀ l : ℝ, l < h → v ∈ taggedCell f u l) ↔
      ∀ q : Set.Ici (0 : ℚ), ((q : ℚ) : ℝ) < h →
        v ∈ taggedCell f u (q : ℚ) := by
  constructor
  · intro hparent q hq
    exact hparent (q : ℚ) hq
  · intro hparent l hl
    by_cases hl0 : l < 0
    · let q₀ : Set.Ici (0 : ℚ) := ⟨(0 : ℚ), by simp⟩
      have hq₀ : ((q₀ : ℚ) : ℝ) < h := by simpa [q₀] using hh
      have hv0 : v ∈ taggedCell f u (0 : ℝ) := by
        simpa [q₀] using hparent q₀ hq₀
      have hsub : excursionFragment f (0 : ℝ) ⊆ excursionFragment f l := by
        intro x hx
        exact ⟨hx.1, lt_of_le_of_lt (le_of_lt hl0) hx.2⟩
      exact connectedComponentIn_mono u hsub hv0
    · have hl0' : 0 ≤ l := le_of_not_gt hl0
      obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hl
      have hqnonnegReal : (0 : ℝ) ≤ (q : ℚ) := le_trans hl0' hqlo.le
      have hqnonneg : (0 : ℚ) ≤ q := by exact_mod_cast hqnonnegReal
      let q' : Set.Ici (0 : ℚ) := ⟨q, hqnonneg⟩
      have hvq : v ∈ taggedCell f u (q : ℚ) := hparent q' hqhi
      have hsub : excursionFragment f (q : ℚ) ⊆ excursionFragment f l := by
        intro x hx
        exact ⟨hx.1, lt_of_le_of_lt hqlo.le hx.2⟩
      exact connectedComponentIn_mono u hsub hvq

/-- Positive tagged-cell length forces the tag to lie in the strict interior of the unit interval. -/
theorem taggedFragmentLength_pos_implies_tagInterior (f : C(I, ℝ)) (t : I) (h : ℝ)
    (hlen : 0 < taggedFragmentLength f t h) : t ∈ Set.Ioo (0 : I) 1 := by
  have hcell : (taggedCell f t h).Nonempty := by
    by_contra hne
    have hempty : taggedCell f t h = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hzero : taggedFragmentLength f t h = 0 := by
      simp [taggedFragmentLength, hempty]
    rw [hzero] at hlen
    exact (lt_irrefl 0 hlen)
  change (connectedComponentIn (excursionFragment f h) t).Nonempty at hcell
  have htfrag : t ∈ excursionFragment f h := connectedComponentIn_nonempty_iff.mp hcell
  exact htfrag.1

/-- A finite positive split height is attained at a level with positive tagged-cell length,
so its root tag is automatically interior. -/
theorem positiveSplitHeight_finite_implies_root_interior
    (f : C(I, ℝ)) (s : ℕ → Sign) (t : I) (δ : Set.Ioi (0 : ℝ))
    (hfinite : positiveSplitHeight f s t δ < ⊤) : t ∈ Set.Ioo (0 : I) 1 := by
  obtain ⟨h, _, _, _, hlength, _, _⟩ :=
    LISPowerLaw.Proofs.LowerBoundCells.exists_attained_positiveSplitHeight hfinite
  apply taggedFragmentLength_pos_implies_tagInterior f t h
  exact lt_of_lt_of_le δ.property hlength

/-- The positive rational-probe mass in a candidate event already forces its tag into the
interior, even before decoding the pathwise candidate witness. -/
theorem branchingPastCandidateEvent_root_interior {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (j : ℕ) (i : Fin k) (ω : Ω)
    (hC : ω ∈ branchingPastCandidateEvent e s U b δ j i) :
    U i ω ∈ Set.Ioo (0 : I) 1 := by
  rcases hC with ⟨_, _, _, _, _, hhalf⟩
  let H : EReal := ratIntervalMinimumValue j
    ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩
  obtain ⟨q, hq⟩ := (lt_iSup_iff).mp hhalf
  by_cases hguard : H < (((q : ℚ) : ℝ) : EReal)
  · have hlenE : (1 / 2 : ℝ) <
        (taggedFragmentLength (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ)) : EReal) := by
      simpa [H, hguard] using hq
    have hlen : 0 < taggedFragmentLength (e ω) (U i ω)
        (min ((q : ℚ) : ℝ) (b : ℝ)) := by
      have hlen' := EReal.coe_lt_coe_iff.mp hlenE
      linarith
    exact taggedFragmentLength_pos_implies_tagInterior (e ω) (U i ω)
      (min ((q : ℚ) : ℝ) (b : ℝ)) hlen
  · have hzero : (1 / 2 : ℝ) < (0 : EReal) := by simpa [H, hguard] using hq
    exact False.elim (not_lt_of_ge
      (EReal.coe_le_coe_iff.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)) hzero)

/-- Nonnegativity of the raw path is measurable in `branchingPast` at every nonnegative cutoff:
the first coordinate records the path truncated above at that cutoff. -/
theorem branchingPast_pathNonnegative_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (b : Set.Ici (0 : ℝ)) :
    MeasurableSet[branchingPast e s U b]
      {ω | ∀ x : I, 0 ≤ e ω x} := by
  let m := branchingPast e s U b
  let tr (ω : Ω) : C(I, ℝ) :=
    ⟨fun x => min (e ω x) (b : ℝ), by fun_prop⟩
  have htr : Measurable[m] tr := by
    simpa [tr, m] using branchingPast_truncatedContinuousPath_measurable e s U b
  have hseteq : {f : C(I, ℝ) | ∀ x : I, 0 ≤ f x} =
      ⋂ x : I, {f : C(I, ℝ) | 0 ≤ f x} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  have hclosed : IsClosed {f : C(I, ℝ) | ∀ x : I, 0 ≤ f x} := by
    rw [hseteq]
    refine isClosed_iInter fun x => ?_
    have hx : IsClosed ((fun f : C(I, ℝ) => f x) ⁻¹' {y : ℝ | 0 ≤ y}) :=
      (isClosed_le continuous_const continuous_id).preimage (continuous_eval_const x)
    exact hx
  have hEq : {ω | ∀ x : I, 0 ≤ e ω x} =
      {ω | tr ω ∈ {f : C(I, ℝ) | ∀ x : I, 0 ≤ f x}} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hω x
      exact le_min (hω x) b.property
    · intro hω x
      exact le_trans (hω x) (min_le_left _ _)
  have hpre : MeasurableSet[m] {ω | tr ω ∈ {f : C(I, ℝ) | ∀ x : I, 0 ≤ f x}} :=
    hclosed.measurableSet.preimage htr
  rw [hEq]
  exact hpre

/-- The stopping-time representative used for the split height agrees with the geometric height
on nonnegative paths and is infinite on exceptional paths. -/
noncomputable def positiveSplitStoppingHeight {Ω : Type*}
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (t : Ω → I)
    (δ : Set.Ioi (0 : ℝ)) (ω : Ω) : EReal :=
  by
    classical
    exact if hpath : ∀ x : I, 0 ≤ e ω x then
      positiveSplitHeight (e ω) (s ω) (t ω) δ else ⊤
/-- The exact finite sublevel of the exceptional-set-modified split height is measurable in the
branching past. -/
theorem positiveSplitStoppingHeight_sublevel_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ)) (i : Fin k) :
    MeasurableSet[branchingPast e s U b]
      {ω | positiveSplitStoppingHeight e s (U i) δ ω ≤ (b : EReal)} := by
  classical
  let H := positiveSplitStoppingHeight e s (U i) δ
  let N : Set Ω := {ω | ∀ x : I, 0 ≤ e ω x}
  let C : Set Ω := {ω | ∃ j : ℕ, ω ∈ branchingPastCandidateEvent e s U b δ j i}
  have hN : MeasurableSet[branchingPast e s U b] N :=
    branchingPast_pathNonnegative_measurable e s U b
  have hC : MeasurableSet[branchingPast e s U b] C :=
    branchingPastCandidateEvents_union_measurable e s U b δ i
  have hEq : {ω | H ω ≤ (b : EReal)} = N ∩ C := by
    ext ω
    by_cases hpath : ∀ x : I, 0 ≤ e ω x
    · change positiveSplitStoppingHeight e s (U i) δ ω ≤ (b : EReal) ↔
        (∀ x : I, 0 ≤ e ω x) ∧
          ∃ j : ℕ, ω ∈ branchingPastCandidateEvent e s U b δ j i
      unfold positiveSplitStoppingHeight
      rw [dite_eq_left hpath]
      constructor
      · intro hb
        have hfinite := lt_of_le_of_lt hb (EReal.coe_lt_top (b : ℝ))
        have hinterior := positiveSplitHeight_finite_implies_root_interior
          (e ω) (s ω) (U i ω) δ hfinite
        exact ⟨hpath, (positiveSplitHeight_sublevel_iff_candidateEvents
          e s U b δ i ω hinterior hpath).mp hb⟩
      · rintro ⟨_, hc⟩
        obtain ⟨j, hj⟩ := hc
        have hinterior := branchingPastCandidateEvent_root_interior e s U b δ j i ω hj
        exact (positiveSplitHeight_sublevel_iff_candidateEvents
          e s U b δ i ω hinterior hpath).mpr ⟨j, hj⟩
    · change positiveSplitStoppingHeight e s (U i) δ ω ≤ (b : EReal) ↔
        (∀ x : I, 0 ≤ e ω x) ∧
          ∃ j : ℕ, ω ∈ branchingPastCandidateEvent e s U b δ j i
      unfold positiveSplitStoppingHeight
      rw [dite_eq_right hpath]
      constructor
      · intro hle
        exact False.elim ((not_le_of_gt (EReal.coe_lt_top (b : ℝ))) hle)
      · rintro ⟨hn, _⟩
        exact False.elim (hpath hn)
  rw [hEq]
  exact hN.inter hC
/-- For nonempty cells, equality of endpoint pairs is equivalent to sharing the cell. -/
theorem taggedCell_mem_iff_endpointPair_eq_of_nonempty (f : C(I, ℝ))
    {u v : I} {h : ℝ} (hu : (taggedCell f u h).Nonempty)
    (hv : (taggedCell f v h).Nonempty) :
    v ∈ taggedCell f u h ↔
      (sInf (taggedCell f u h), sSup (taggedCell f u h)) =
        (sInf (taggedCell f v h), sSup (taggedCell f v h)) :=
  taggedCell_mem_iff_endpointPair_eq f
    (connectedComponentIn_nonempty_iff.mp hu)
    (connectedComponentIn_nonempty_iff.mp hv)

/-- At a represented positive split height, sibling membership can be tested using only rational
levels below the height for the common parent, followed by membership in the strict excursion
fragment and exclusion from the height-level cell. -/
theorem positiveSplitSiblingPiece_mem_iff_rationalParentAt_height
    {f : C(I, ℝ)} {s : ℕ → Sign} {t u : I} {δ : Set.Ioi (0 : ℝ)} {h : ℝ}
    (hrepr : (h : EReal) = positiveSplitHeight f s t δ) (hh : 0 < h) :
    u ∈ positiveSplitSiblingPiece f s t δ ↔
      (∀ q : Set.Ici (0 : ℚ), ((q : ℚ) : ℝ) < h →
        u ∈ taggedCell f t (q : ℚ)) ∧
      u ∈ excursionFragment f h ∧ u ∉ taggedCell f t h := by
  rw [LISPowerLaw.Proofs.LowerBoundCells.positiveSplitSiblingPiece_eq_of_height hrepr]
  simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_Iio]
  rw [taggedCell_parentMembership_iff_rationalLevels f hh]
  constructor
  · rintro ⟨⟨hparent, hfrag⟩, hnotcell⟩
    exact ⟨hparent, hfrag, hnotcell⟩
  · rintro ⟨hparent, hfrag, hnotcell⟩
    exact ⟨⟨hparent, hfrag⟩, hnotcell⟩

/-- A tag lies strictly above a nonnegative height exactly when some capped rational probe at or
above the height still sees a nonempty tagged cell. -/
theorem excursionFragment_mem_iff_exists_nonempty_cappedRationalProbe
    (f : C(I, ℝ)) {v : I} {h b : ℝ} (hv : v ∈ Set.Ioo (0 : I) 1)
    (hh : 0 ≤ h) (hhb : h ≤ b) :
    v ∈ excursionFragment f h ↔
      ∃ q : Set.Ici (0 : ℚ), h ≤ min ((q : ℚ) : ℝ) b ∧
        (taggedCell f v (min ((q : ℚ) : ℝ) b)).Nonempty := by
  constructor
  · intro hfrag
    have hvh : h < f v := hfrag.2
    by_cases hEq : h = b
    · obtain ⟨q, hq⟩ := exists_rat_gt b
      have hq0Real : (0 : ℝ) ≤ (q : ℚ) := le_trans (by simpa [hEq] using hh) hq.le
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast hq0Real
      let q' : Set.Ici (0 : ℚ) := ⟨q, hq0⟩
      have hprobe : min ((q' : ℚ) : ℝ) b = h := by
        simp [q', hEq, min_eq_right (le_of_lt hq)]
      refine ⟨q', ?_, ?_⟩
      · rw [hprobe]
      · rw [hprobe]
        exact connectedComponentIn_nonempty_iff.mpr hfrag
    · have hhb' : h < b := lt_of_le_of_ne hhb hEq
      obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn (lt_min hhb' hvh)
      have hq0 : (0 : ℚ) ≤ q := by
        have hqreal : (0 : ℝ) < (q : ℚ) := lt_of_le_of_lt hh hqlo
        exact_mod_cast hqreal.le
      let q' : Set.Ici (0 : ℚ) := ⟨q, hq0⟩
      have hqleB : (q' : ℚ) ≤ b := le_of_lt (lt_of_lt_of_le hqhi (min_le_left b (f v)))
      have hprobe : min ((q' : ℚ) : ℝ) b = q := min_eq_left hqleB
      have hqhiV : (q : ℝ) < f v := lt_of_lt_of_le hqhi (min_le_right b (f v))
      have hfragQ : v ∈ excursionFragment f q := ⟨hfrag.1, hqhiV⟩
      refine ⟨q', ?_, ?_⟩
      · rw [hprobe]
        exact hqlo.le
      · rw [hprobe]
        exact connectedComponentIn_nonempty_iff.mpr hfragQ
  · rintro ⟨q, hhq, hnonempty⟩
    have hfragProbe : v ∈ excursionFragment f (min ((q : ℚ) : ℝ) b) :=
      connectedComponentIn_nonempty_iff.mp hnonempty
    exact ⟨hv, lt_of_le_of_lt hhq hfragProbe.2⟩

/-- On the first qualifying interval minimum, membership of a sample tag in the sibling piece is
measurable from the capped rational endpoint observations in `branchingPast`. -/
theorem branchingPastFirstCandidateSiblingMembership_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (i j : Fin k) (r : ℕ)
    (hinterior : ∀ ω a, U a ω ∈ Set.Ioo (0 : I) 1)
    (hnonneg : ∀ ω x, 0 ≤ e ω x) :
    MeasurableSet[branchingPast e s U b]
      {ω | ω ∈ branchingPastFirstCandidateEvent e s U b δ i r ∧
        U j ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (U i ω) δ} := by
  classical
  let m := branchingPast e s U b
  let H (ω : Ω) : EReal := ratIntervalMinimumValue r
    ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩
  let P (q : Set.Ici (0 : ℚ)) : Set Ω :=
    {ω | (((q : ℚ) : ℝ) : EReal) < H ω →
      (branchingPastState e s U b ω).2.2 i q =
          (branchingPastState e s U b ω).2.2 j q ∧
        (sInf (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
          sSup (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ))) ∧
        (sInf (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
          sSup (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ)))}
  let F (q : Set.Ici (0 : ℚ)) : Set Ω :=
    {ω | H ω ≤ (min ((q : ℚ) : ℝ) (b : ℝ) : EReal) ∧
      (sInf (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
        sSup (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ)))}
  let Bad (q : Set.Ici (0 : ℚ)) : Set Ω :=
    {ω | (branchingPastState e s U b ω).2.2 i q =
          (branchingPastState e s U b ω).2.2 j q ∧
        (sInf (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
          sSup (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ))) ∧
        (sInf (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
          sSup (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ)))}
  let N (q : Set.Ici (0 : ℚ)) : Set Ω :=
    {ω | H ω ≤ (min ((q : ℚ) : ℝ) (b : ℝ) : EReal)}ᶜ ∪ (Bad q)ᶜ
  have hH : Measurable[m] H := by
    simpa [H, m] using branchingPast_ratIntervalInfimum_measurable e s U b r
  have hP (q : Set.Ici (0 : ℚ)) : MeasurableSet[m] (P q) := by
    have hlt : MeasurableSet[m] {ω | (((q : ℚ) : ℝ) : EReal) < H ω} :=
      measurableSet_lt measurable_const hH
    have heq := branchingPast_endpointObservations_eq_measurable e s U b i j q
    have hi := branchingPast_endpointObservation_nonempty_measurable e s U b i q
    have hj := branchingPast_endpointObservation_nonempty_measurable e s U b j q
    change MeasurableSet[m] {ω | (((q : ℚ) : ℝ) : EReal) < H ω →
      (branchingPastState e s U b ω).2.2 i q =
          (branchingPastState e s U b ω).2.2 j q ∧
        (sInf (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
          sSup (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ))) ∧
        (sInf (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
          sSup (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ)))}
    rw [show {ω | (((q : ℚ) : ℝ) : EReal) < H ω →
        (branchingPastState e s U b ω).2.2 i q =
            (branchingPastState e s U b ω).2.2 j q ∧
          (sInf (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
            sSup (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ))) ∧
          (sInf (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
            sSup (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ)))} =
      {ω | (((q : ℚ) : ℝ) : EReal) < H ω}ᶜ ∪
        ({ω | (branchingPastState e s U b ω).2.2 i q =
            (branchingPastState e s U b ω).2.2 j q} ∩
          ({ω | (sInf (taggedCell (e ω) (U i ω)
              (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
              sSup (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ)))} ∩
            {ω | (sInf (taggedCell (e ω) (U j ω)
              (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
              sSup (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ)))})) by
      ext ω
      by_cases hq : (((q : ℚ) : ℝ) : EReal) < H ω <;> simp [hq]]
    exact hlt.compl.union (heq.inter (hi.inter hj))
  have hF (q : Set.Ici (0 : ℚ)) : MeasurableSet[m] (F q) := by
    have hcut : MeasurableSet[m]
        {ω | H ω ≤ (min ((q : ℚ) : ℝ) (b : ℝ) : EReal)} :=
      measurableSet_le hH measurable_const
    have hj := branchingPast_endpointObservation_nonempty_measurable e s U b j q
    change MeasurableSet[m] {ω | H ω ≤ (min ((q : ℚ) : ℝ) (b : ℝ) : EReal) ∧
      (sInf (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
        sSup (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ)))}
    rw [show {ω | H ω ≤ (min ((q : ℚ) : ℝ) (b : ℝ) : EReal) ∧
      (sInf (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
        sSup (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ)))} =
      {ω | H ω ≤ (min ((q : ℚ) : ℝ) (b : ℝ) : EReal)} ∩
        {ω | (sInf (taggedCell (e ω) (U j ω)
          (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
          sSup (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ)))} by
      ext ω
      simp]
    exact hcut.inter hj
  have hN (q : Set.Ici (0 : ℚ)) : MeasurableSet[m] (N q) := by
    have hcut : MeasurableSet[m]
        {ω | H ω ≤ (min ((q : ℚ) : ℝ) (b : ℝ) : EReal)} :=
      measurableSet_le hH measurable_const
    have heq := branchingPast_endpointObservations_eq_measurable e s U b i j q
    have hi := branchingPast_endpointObservation_nonempty_measurable e s U b i q
    have hj := branchingPast_endpointObservation_nonempty_measurable e s U b j q
    have hbad : MeasurableSet[m] (Bad q) := by
      change MeasurableSet[m]
        ({ω | (branchingPastState e s U b ω).2.2 i q =
            (branchingPastState e s U b ω).2.2 j q} ∩
          ({ω | (sInf (taggedCell (e ω) (U i ω)
              (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
              sSup (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ)))} ∩
            {ω | (sInf (taggedCell (e ω) (U j ω)
              (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
              sSup (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ)))}))
      exact heq.inter (hi.inter hj)
    have hnot : MeasurableSet[m] (Bad q)ᶜ := hbad.compl
    change MeasurableSet[m]
      ({ω | H ω ≤ (min ((q : ℚ) : ℝ) (b : ℝ) : EReal)}ᶜ ∪ (Bad q)ᶜ)
    exact hcut.compl.union hnot
  let R : Set Ω :=
    branchingPastFirstCandidateEvent e s U b δ i r ∩
      (⋂ q : Set.Ici (0 : ℚ), P q) ∩
      (⋃ q : Set.Ici (0 : ℚ), F q) ∩
      (⋂ q : Set.Ici (0 : ℚ), N q)
  have hR : MeasurableSet[m] R := by
    have hparent : MeasurableSet[m] (⋂ q : Set.Ici (0 : ℚ), P q) :=
      MeasurableSet.iInter hP
    have hfragment : MeasurableSet[m] (⋃ q : Set.Ici (0 : ℚ), F q) :=
      MeasurableSet.iUnion hF
    have hnotcell : MeasurableSet[m] (⋂ q : Set.Ici (0 : ℚ), N q) :=
      MeasurableSet.iInter hN
    change MeasurableSet[m]
      (branchingPastFirstCandidateEvent e s U b δ i r ∩
        (⋂ q : Set.Ici (0 : ℚ), P q) ∩
        (⋃ q : Set.Ici (0 : ℚ), F q) ∩
        (⋂ q : Set.Ici (0 : ℚ), N q))
    exact (((branchingPastFirstCandidateEvent_measurable e s U b δ i r).inter hparent).inter
      hfragment).inter hnotcell
  have hEq :
      {ω | ω ∈ branchingPastFirstCandidateEvent e s U b δ i r ∧
        U j ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (U i ω) δ} = R := by
    ext ω
    constructor
    · rintro ⟨hfirst, hsib⟩
      have hcand : ω ∈ branchingPastCandidateEvent e s U b δ r i := hfirst.1
      have hheight := positiveSplitHeight_eq_firstCandidateHeight
        e s U b δ ω i r (hinterior ω i) (hnonneg ω) hfirst
      have hheight' : H ω = positiveSplitHeight (e ω) (s ω) (U i ω) δ := by
        simpa [H] using hheight
      rcases hcand with ⟨_, hpos, hcut, _, _, _⟩
      have hnotTop : H ω ≠ ⊤ := by
        intro htop
        simp [H, htop] at hcut
      have hnotBot : H ω ≠ ⊥ := by
        intro hbot
        simp [H, hbot] at hpos
      have hrealcast : ((H ω).toReal : EReal) = H ω := EReal.coe_toReal hnotTop hnotBot
      have hrepr : ((H ω).toReal : EReal) =
          positiveSplitHeight (e ω) (s ω) (U i ω) δ := hrealcast.trans hheight'
      have hh : 0 < (H ω).toReal := by
        apply EReal.coe_lt_coe_iff.mp
        rw [hrealcast]
        exact hpos
      have hhb : (H ω).toReal ≤ (b : ℝ) := by
        apply EReal.coe_le_coe_iff.mp
        rw [hrealcast]
        exact hcut
      have hdecomp :=
        (positiveSplitSiblingPiece_mem_iff_rationalParentAt_height hrepr hh).mp hsib
      have hparent : ω ∈ ⋂ q : Set.Ici (0 : ℚ), P q := by
        rw [Set.mem_iInter]
        intro q
        change (((q : ℚ) : ℝ) : EReal) < H ω → _
        intro hq
        have hqReal : ((q : ℚ) : ℝ) < (H ω).toReal := by
          apply EReal.coe_lt_coe_iff.mp
          rw [hrealcast]
          exact hq
        have hcell := hdecomp.1 q hqReal
        have hqle : ((q : ℚ) : ℝ) ≤ (b : ℝ) := hqReal.le.trans hhb
        have hprobe : min ((q : ℚ) : ℝ) (b : ℝ) = (q : ℚ) := min_eq_left hqle
        have hmem : U j ω ∈ taggedCell (e ω) (U i ω)
            (min ((q : ℚ) : ℝ) (b : ℝ)) := by simpa [hprobe] using hcell
        have huFrag : U i ω ∈ excursionFragment (e ω)
            (min ((q : ℚ) : ℝ) (b : ℝ)) :=
          connectedComponentIn_nonempty_iff.mp ⟨U j ω, hmem⟩
        have hvFrag : U j ω ∈ excursionFragment (e ω)
            (min ((q : ℚ) : ℝ) (b : ℝ)) :=
          connectedComponentIn_subset _ _ hmem
        have hu : U i ω ∈ taggedCell (e ω) (U i ω)
            (min ((q : ℚ) : ℝ) (b : ℝ)) := mem_connectedComponentIn huFrag
        have hv : U j ω ∈ taggedCell (e ω) (U j ω)
            (min ((q : ℚ) : ℝ) (b : ℝ)) := mem_connectedComponentIn hvFrag
        have hpairs := (taggedCell_mem_iff_endpointPair_eq_of_nonempty (e ω)
          ⟨U i ω, hu⟩ ⟨U j ω, hv⟩).mp hmem
        have hpairsObs : (branchingPastState e s U b ω).2.2 i q =
            (branchingPastState e s U b ω).2.2 j q := by
          simpa [branchingPastState] using hpairs
        have horderI : (sInf (taggedCell (e ω) (U i ω)
            (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
            sSup (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ))) :=
          taggedCell_nonempty_iff_endpointOrder _ _ _ |>.mp ⟨U i ω, hu⟩
        have horderJ : (sInf (taggedCell (e ω) (U j ω)
            (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
            sSup (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ))) :=
          taggedCell_nonempty_iff_endpointOrder _ _ _ |>.mp ⟨U j ω, hv⟩
        exact ⟨hpairsObs, horderI, horderJ⟩
      have hfragment : ω ∈ ⋃ q : Set.Ici (0 : ℚ), F q := by
        obtain ⟨q, hhq, hnonempty⟩ :=
          (excursionFragment_mem_iff_exists_nonempty_cappedRationalProbe (e ω)
            (hinterior ω j) hh.le hhb).mp hdecomp.2.1
        have hprobe : ω ∈ F q := by
          refine ⟨?_, taggedCell_nonempty_iff_endpointOrder _ _ _ |>.mp hnonempty⟩
          rw [← hrealcast]
          exact EReal.coe_le_coe_iff.mpr hhq
        exact Set.mem_iUnion.mpr ⟨q, hprobe⟩
      have hnotcell : ω ∈ ⋂ q : Set.Ici (0 : ℚ), N q := by
        rw [Set.mem_iInter]
        intro q
        change ω ∈ {ω | H ω ≤ (min ((q : ℚ) : ℝ) (b : ℝ) : EReal)}ᶜ ∪ (Bad q)ᶜ
        by_cases hprobe : H ω ≤ (min ((q : ℚ) : ℝ) (b : ℝ) : EReal)
        · right
          intro hbad
          rcases hbad with ⟨hpairsObs, horderI, horderJ⟩
          have hrealProbe : (H ω).toReal ≤ min ((q : ℚ) : ℝ) (b : ℝ) :=
            EReal.coe_le_coe_iff.mp (by rw [hrealcast]; exact hprobe)
          have huN : (taggedCell (e ω) (U i ω)
              (min ((q : ℚ) : ℝ) (b : ℝ))).Nonempty :=
            taggedCell_nonempty_iff_endpointOrder _ _ _ |>.mpr horderI
          have hvN : (taggedCell (e ω) (U j ω)
              (min ((q : ℚ) : ℝ) (b : ℝ))).Nonempty :=
            taggedCell_nonempty_iff_endpointOrder _ _ _ |>.mpr horderJ
          have hpairs :
              (sInf (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ))),
                sSup (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ)))) =
              (sInf (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ))),
                sSup (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ)))) := by
            simpa [branchingPastState] using hpairsObs
          have hcell := (taggedCell_mem_iff_exists_rational_endpointProbe (e ω)
            hh.le hhb).2 ⟨q, hrealProbe, hpairs, huN, hvN⟩
          exact hdecomp.2.2 hcell
        · exact Or.inl hprobe
      change ω ∈ R
      exact ⟨⟨⟨hfirst, hparent⟩, hfragment⟩, hnotcell⟩
    · intro hRω
      rcases hRω with ⟨⟨⟨hfirst, hparent⟩, hfragment⟩, hnotcell⟩
      have hheight := positiveSplitHeight_eq_firstCandidateHeight
        e s U b δ ω i r (hinterior ω i) (hnonneg ω) hfirst
      have hcand := hfirst.1
      have hheight' : H ω = positiveSplitHeight (e ω) (s ω) (U i ω) δ := by
        simpa [H] using hheight
      rcases hcand with ⟨_, hpos, hcut, _, _, _⟩
      have hnotTop : H ω ≠ ⊤ := by
        intro htop
        simp [H, htop] at hcut
      have hnotBot : H ω ≠ ⊥ := by
        intro hbot
        simp [H, hbot] at hpos
      have hrealcast : ((H ω).toReal : EReal) = H ω := EReal.coe_toReal hnotTop hnotBot
      have hrepr := hrealcast.trans hheight'
      have hh : 0 < (H ω).toReal := by
        apply EReal.coe_lt_coe_iff.mp
        rw [hrealcast]
        exact hpos
      have hhb : (H ω).toReal ≤ (b : ℝ) := by
        apply EReal.coe_le_coe_iff.mp
        rw [hrealcast]
        exact hcut
      have hparentRat : ∀ q : Set.Ici (0 : ℚ),
          ((q : ℚ) : ℝ) < (H ω).toReal →
            U j ω ∈ taggedCell (e ω) (U i ω) (q : ℚ) := by
        intro q hq
        have hPq := Set.mem_iInter.mp hparent q
        have hqE : (((q : ℚ) : ℝ) : EReal) < H ω := by
          rw [← hrealcast]
          exact EReal.coe_lt_coe_iff.mpr hq
        rcases hPq hqE with ⟨hpairsObs, horderI, horderJ⟩
        have hqle : ((q : ℚ) : ℝ) ≤ (b : ℝ) := hq.le.trans hhb
        have hprobe : min ((q : ℚ) : ℝ) (b : ℝ) = (q : ℚ) := min_eq_left hqle
        have hpairs :
            (sInf (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ))),
              sSup (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ)))) =
            (sInf (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ))),
              sSup (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ)))) := by
          simpa [branchingPastState] using hpairsObs
        have huN : (taggedCell (e ω) (U i ω)
            (min ((q : ℚ) : ℝ) (b : ℝ))).Nonempty :=
          taggedCell_nonempty_iff_endpointOrder _ _ _ |>.mpr horderI
        have hvN : (taggedCell (e ω) (U j ω)
            (min ((q : ℚ) : ℝ) (b : ℝ))).Nonempty :=
          taggedCell_nonempty_iff_endpointOrder _ _ _ |>.mpr horderJ
        have hmem := (taggedCell_mem_iff_endpointPair_eq_of_nonempty (e ω)
          huN hvN).mpr hpairs
        simpa [hprobe] using hmem
      have hparentReal : ∀ l : ℝ, l < (H ω).toReal →
          U j ω ∈ taggedCell (e ω) (U i ω) l := by
        intro l hl
        exact (taggedCell_parentMembership_iff_rationalLevels (e ω) hh).mpr
          hparentRat l hl
      have hfrag : U j ω ∈ excursionFragment (e ω) (H ω).toReal := by
        obtain ⟨q, hFq⟩ := Set.mem_iUnion.mp hfragment
        rcases hFq with ⟨hqE, hqorder⟩
        have hrealQ : (H ω).toReal ≤ min ((q : ℚ) : ℝ) (b : ℝ) :=
          EReal.coe_le_coe_iff.mp (by rw [hrealcast]; exact hqE)
        have hprobe : (taggedCell (e ω) (U j ω)
            (min ((q : ℚ) : ℝ) (b : ℝ))).Nonempty :=
          taggedCell_nonempty_iff_endpointOrder _ _ _ |>.mpr hqorder
        exact (excursionFragment_mem_iff_exists_nonempty_cappedRationalProbe (e ω)
          (hinterior ω j) hh.le hhb).2 ⟨q, hrealQ, hprobe⟩
      have hnotCell : U j ω ∉ taggedCell (e ω) (U i ω) (H ω).toReal := by
        intro hcell
        obtain ⟨q, hq, hpairs, huN, hvN⟩ :=
          (taggedCell_mem_iff_exists_rational_endpointProbe (e ω) hh.le hhb).mp hcell
        have hNq := Set.mem_iInter.mp hnotcell q
        have hNq' : ω ∈ {ω | H ω ≤ (min ((q : ℚ) : ℝ) (b : ℝ) : EReal)}ᶜ ∪
            (Bad q)ᶜ := by simpa [N] using hNq
        have hprobe : H ω ≤ (min ((q : ℚ) : ℝ) (b : ℝ) : EReal) := by
          rw [← hrealcast]
          exact EReal.coe_le_coe_iff.mpr hq
        have hbad :
            (branchingPastState e s U b ω).2.2 i q =
              (branchingPastState e s U b ω).2.2 j q ∧
            (sInf (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
              sSup (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ))) ∧
            (sInf (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
              sSup (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ))) := by
          refine ⟨?_, ?_, ?_⟩
          · simpa [branchingPastState] using hpairs
          · exact taggedCell_nonempty_iff_endpointOrder _ _ _ |>.mp huN
          · exact taggedCell_nonempty_iff_endpointOrder _ _ _ |>.mp hvN
        rcases hNq' with hnotCut | hnotBad
        · exact (hnotCut hprobe).elim
        · exact hnotBad hbad
      have hsib :=
        (positiveSplitSiblingPiece_mem_iff_rationalParentAt_height hrepr hh).mpr
          ⟨hparentRat, hfrag, hnotCell⟩
      exact ⟨hfirst, hsib⟩
  exact hEq ▸ hR

/-- The exact sibling-piece sample count on a finite split sublevel is measurable in the
branching past. The first-candidate sibling-membership lemma supplies each point event. -/
theorem positiveSplitHeight_siblingCount_sublevel_measurable_of_pathConditions
    {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (n + 1) → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (hinterior : ∀ ω i, U i ω ∈ Set.Ioo (0 : I) 1)
    (hnonneg : ∀ ω x, 0 ≤ e ω x) (k : ℕ) :
    MeasurableSet[branchingPast e s U b]
      {ω | positiveSplitHeight (e ω) (s ω) (U 0 ω) δ ≤ (b : EReal) ∧
        Set.ncard {i : Fin n | U i.succ ω ∈
          positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k} := by
  classical
  let m := branchingPast e s U b
  let C (r : ℕ) : Set Ω := branchingPastFirstCandidateEvent e s U b δ 0 r
  let A (r : ℕ) : Set Ω :=
    {ω | ω ∈ C r ∧ Set.ncard {i : Fin n | U i.succ ω ∈
      positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k}
  have hC (r : ℕ) : MeasurableSet[m] (C r) := by
    simpa [C, m] using branchingPastFirstCandidateEvent_measurable e s U b δ 0 r
  have hA (r : ℕ) : MeasurableSet[m] (A r) := by
    let E (i : Fin n) : Set Ω :=
      {ω | ω ∈ C r ∧ U i.succ ω ∈ positiveSplitSiblingPiece
        (e ω) (s ω) (U 0 ω) δ}
    have hE (i : Fin n) : MeasurableSet[m] (E i) := by
      simpa [E, C, m] using
        branchingPastFirstCandidateSiblingMembership_measurable e s U b δ 0 i.succ r
          (fun ω a => hinterior ω a) hnonneg
    have hcount : MeasurableSet[m]
        {ω | Set.ncard {i : Fin n | ω ∈ E i} = k} :=
      measurableSet_ncard_membership_eq E hE k
    have hset : A r = C r ∩ {ω | Set.ncard {i : Fin n | ω ∈ E i} = k} := by
      ext ω
      by_cases hc : ω ∈ C r <;> simp [A, E, hc]
    rw [hset]
    exact (hC r).inter hcount
  have hUnion :
      {ω | positiveSplitHeight (e ω) (s ω) (U 0 ω) δ ≤ (b : EReal) ∧
        Set.ncard {i : Fin n | U i.succ ω ∈
          positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k} = ⋃ r : ℕ, A r := by
    ext ω
    constructor
    · rintro ⟨hbound, hcount⟩
      obtain ⟨r, hfirst⟩ := positiveSplitHeight_exists_firstCandidate
        e s U b δ ω 0 (hinterior ω 0) (hnonneg ω) hbound
      apply Set.mem_iUnion.mpr
      refine ⟨r, ?_⟩
      change ω ∈ C r ∧ _
      exact ⟨by simpa [C] using hfirst, hcount⟩
    · intro hω
      rcases Set.mem_iUnion.mp hω with ⟨r, hr⟩
      change ω ∈ C r ∧ _ at hr
      rcases hr with ⟨hfirst, hcount⟩
      have hheight := positiveSplitHeight_eq_firstCandidateHeight
        e s U b δ ω 0 r (hinterior ω 0) (hnonneg ω) hfirst
      rcases (show ω ∈ branchingPastCandidateEvent e s U b δ r 0 from
        (show ω ∈ branchingPastFirstCandidateEvent e s U b δ 0 r from by
          simpa [C] using hfirst).1) with ⟨_, _, hcut, _, _, _⟩
      refine ⟨?_, ?_⟩
      · calc
          positiveSplitHeight (e ω) (s ω) (U 0 ω) δ =
              ratIntervalMinimumValue r
                ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ := by
            simpa using hheight.symm
          _ ≤ (b : EReal) := hcut
      · exact hcount
  change MeasurableSet[m]
    {ω | positiveSplitHeight (e ω) (s ω) (U 0 ω) δ ≤ (b : EReal) ∧
      Set.ncard {i : Fin n | U i.succ ω ∈
        positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k}
  rw [hUnion]
  exact MeasurableSet.iUnion hA

/-- Under pointwise path conditions, the sublevel event together with the exact child-cell count
is a countable union of first-candidate events and their observable counts. -/
theorem positiveSplitHeight_tagCellCount_sublevel_measurable_of_pathConditions
    {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (n + 1) → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (hinterior : ∀ ω i, U i ω ∈ Set.Ioo (0 : I) 1)
    (hnonneg : ∀ ω x, 0 ≤ e ω x) (k : ℕ) :
    MeasurableSet[branchingPast e s U b]
      {ω | positiveSplitHeight (e ω) (s ω) (U 0 ω) δ ≤ (b : EReal) ∧
        Set.ncard {i : Fin n | U i.succ ω ∈ taggedCell (e ω) (U 0 ω)
          (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal} = k} := by
  classical
  let m := branchingPast e s U b
  let H (r : ℕ) (ω : Ω) : EReal := ratIntervalMinimumValue r
    ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩
  let C (r : ℕ) : Set Ω := branchingPastFirstCandidateEvent e s U b δ 0 r
  let B (r : ℕ) : Set Ω :=
    {ω | ω ∈ branchingPastCandidateEvent e s U b δ r 0 ∧
      Set.ncard {i : Fin n | U i.succ ω ∈ taggedCell (e ω) (U 0 ω) (H r ω).toReal} = k}
  let A (r : ℕ) : Set Ω :=
    {ω | ω ∈ C r ∧
      Set.ncard {i : Fin n | U i.succ ω ∈ taggedCell (e ω) (U 0 ω) (H r ω).toReal} = k}
  have hC (r : ℕ) : MeasurableSet[m] (C r) := by
    simpa [C, m] using branchingPastFirstCandidateEvent_measurable e s U b δ 0 r
  have hB (r : ℕ) : MeasurableSet[m] (B r) := by
    simpa [B, H, m] using branchingPastCandidateTagCellCount_measurable
      e s U b δ r k
  have hA (r : ℕ) : MeasurableSet[m] (A r) := by
    have hEq : A r = C r ∩ B r := by
      ext ω
      constructor
      · rintro ⟨hc, hcount⟩
        have hc' : ω ∈ branchingPastFirstCandidateEvent e s U b δ 0 r := by
          simpa [C] using hc
        refine ⟨hc, ?_⟩
        change ω ∈ branchingPastCandidateEvent e s U b δ r 0 ∧ _
        exact ⟨hc'.1, hcount⟩
      · rintro ⟨hc, hCandCount⟩
        exact ⟨hc, hCandCount.2⟩
    rw [hEq]
    exact (hC r).inter (hB r)
  have hUnion :
      {ω | positiveSplitHeight (e ω) (s ω) (U 0 ω) δ ≤ (b : EReal) ∧
        Set.ncard {i : Fin n | U i.succ ω ∈ taggedCell (e ω) (U 0 ω)
          (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal} = k} = ⋃ r : ℕ, A r := by
    ext ω
    constructor
    · rintro ⟨hbound, hcount⟩
      obtain ⟨r, hfirst⟩ := positiveSplitHeight_exists_firstCandidate
        e s U b δ ω 0 (hinterior ω 0) (hnonneg ω) hbound
      have hheight := positiveSplitHeight_eq_firstCandidateHeight
        e s U b δ ω 0 r (hinterior ω 0) (hnonneg ω) hfirst
      have htoReal : (H r ω).toReal =
          (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal := by
        simpa [H] using congrArg EReal.toReal hheight
      apply Set.mem_iUnion.mpr
      refine ⟨r, ?_⟩
      change ω ∈ C r ∧
        Set.ncard {i : Fin n | U i.succ ω ∈ taggedCell (e ω) (U 0 ω) (H r ω).toReal} = k
      refine ⟨?_, ?_⟩
      · simpa [C] using hfirst
      · rw [htoReal]
        exact hcount
    · intro hω
      rcases Set.mem_iUnion.mp hω with ⟨r, hr⟩
      change ω ∈ C r ∧
        Set.ncard {i : Fin n | U i.succ ω ∈ taggedCell (e ω) (U 0 ω) (H r ω).toReal} = k at hr
      rcases hr with ⟨hfirst, hcount⟩
      have hheight := positiveSplitHeight_eq_firstCandidateHeight
        e s U b δ ω 0 r (hinterior ω 0) (hnonneg ω) hfirst
      have hCand := (show ω ∈ branchingPastCandidateEvent e s U b δ r 0 from
        (show ω ∈ branchingPastFirstCandidateEvent e s U b δ 0 r from by
          simpa [C] using hfirst).1)
      rcases hCand with ⟨_, _, hcut, _, _, _⟩
      refine ⟨?_, ?_⟩
      · calc
          positiveSplitHeight (e ω) (s ω) (U 0 ω) δ = H r ω := by
            simpa [H] using hheight.symm
          _ ≤ (b : EReal) := hcut
      · have htoReal : (H r ω).toReal =
            (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal := by
          simpa [H] using congrArg EReal.toReal hheight
        rw [← htoReal]
        exact hcount
  rw [hUnion]
  exact MeasurableSet.iUnion hA

/-- The T172 identity from the attained height turns the observable child-cell count into the
exact `positiveSplitTagPiece` count on every finite split sublevel. -/
theorem positiveSplitHeight_tagPieceCount_sublevel_measurable_of_pathConditions
    {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (n + 1) → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (hinterior : ∀ ω i, U i ω ∈ Set.Ioo (0 : I) 1)
    (hnonneg : ∀ ω x, 0 ≤ e ω x) (k : ℕ) :
    MeasurableSet[branchingPast e s U b]
      {ω | positiveSplitHeight (e ω) (s ω) (U 0 ω) δ ≤ (b : EReal) ∧
        Set.ncard {i : Fin n | U i.succ ω ∈ positiveSplitTagPiece
          (e ω) (s ω) (U 0 ω) δ} = k} := by
  let E : Set Ω := {ω | positiveSplitHeight (e ω) (s ω) (U 0 ω) δ ≤ (b : EReal) ∧
    Set.ncard {i : Fin n | U i.succ ω ∈ positiveSplitTagPiece
      (e ω) (s ω) (U 0 ω) δ} = k}
  let F : Set Ω := {ω | positiveSplitHeight (e ω) (s ω) (U 0 ω) δ ≤ (b : EReal) ∧
    Set.ncard {i : Fin n | U i.succ ω ∈ taggedCell (e ω) (U 0 ω)
      (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal} = k}
  have hEF : E = F := by
    ext ω
    by_cases hbound : positiveSplitHeight (e ω) (s ω) (U 0 ω) δ ≤ (b : EReal)
    · obtain ⟨h, hpos, hbranch, hgap, hlength, hhalf, hrepr⟩ :=
        LISPowerLaw.Proofs.LowerBoundCells.exists_attained_positiveSplitHeight
          (lt_of_le_of_lt hbound (by simp))
      have hreal : (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal = h := by
        rw [← hrepr]
        simp
      have hcells : positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ =
          taggedCell (e ω) (U 0 ω)
            (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal := by
        rw [LISPowerLaw.Proofs.LowerBoundCells.positiveSplitTagPiece_eq_taggedCell hrepr,
          ← hreal]
      simp only [E, F, Set.mem_ofPred_eq, hbound, true_and]
      rw [hcells]
    · simp [E, F, hbound]
  change MeasurableSet[branchingPast e s U b] E
  rw [hEF]
  exact positiveSplitHeight_tagCellCount_sublevel_measurable_of_pathConditions
    e s U b δ hinterior hnonneg k

/-- The joint tag and sibling count event, restricted to a finite height sublevel, is measurable
in the branching past. This is the count-event input needed for the joint stopping-time premise. -/
theorem positiveSplitHeight_twoCounts_sublevel_measurable_of_pathConditions
    {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (n + 1) → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (hinterior : ∀ ω i, U i ω ∈ Set.Ioo (0 : I) 1)
    (hnonneg : ∀ ω x, 0 ≤ e ω x) (k₁ k₂ : ℕ) :
    MeasurableSet[branchingPast e s U b]
      {ω | positiveSplitHeight (e ω) (s ω) (U 0 ω) δ ≤ (b : EReal) ∧
        Set.ncard {i : Fin n | U i.succ ω ∈ positiveSplitTagPiece
          (e ω) (s ω) (U 0 ω) δ} = k₁ ∧
        Set.ncard {i : Fin n | U i.succ ω ∈ positiveSplitSiblingPiece
          (e ω) (s ω) (U 0 ω) δ} = k₂} := by
  have htag := positiveSplitHeight_tagPieceCount_sublevel_measurable_of_pathConditions
    e s U b δ hinterior hnonneg k₁
  have hsib := positiveSplitHeight_siblingCount_sublevel_measurable_of_pathConditions
    e s U b δ hinterior hnonneg k₂
  let A : Set Ω := {ω | positiveSplitHeight (e ω) (s ω) (U 0 ω) δ ≤ (b : EReal) ∧
    Set.ncard {i : Fin n | U i.succ ω ∈ positiveSplitTagPiece
      (e ω) (s ω) (U 0 ω) δ} = k₁ ∧
    Set.ncard {i : Fin n | U i.succ ω ∈ positiveSplitSiblingPiece
      (e ω) (s ω) (U 0 ω) δ} = k₂}
  let T : Set Ω := {ω | positiveSplitHeight (e ω) (s ω) (U 0 ω) δ ≤ (b : EReal) ∧
    Set.ncard {i : Fin n | U i.succ ω ∈ positiveSplitTagPiece
      (e ω) (s ω) (U 0 ω) δ} = k₁}
  let S : Set Ω := {ω | positiveSplitHeight (e ω) (s ω) (U 0 ω) δ ≤ (b : EReal) ∧
    Set.ncard {i : Fin n | U i.succ ω ∈ positiveSplitSiblingPiece
      (e ω) (s ω) (U 0 ω) δ} = k₂}
  have hAS : A = T ∩ S := by
    ext ω
    simp only [A, T, S, Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  change MeasurableSet[branchingPast e s U b] A
  rw [hAS]
  exact htag.inter hsib

/-- Exact T128 stopping-time premise for the exceptional-set-modified split height. -/
theorem positiveSplitStoppingHeight_hτ {Ω : Type*} {k : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin k → Ω → I)
    (δ : Set.Ioi (0 : ℝ)) (i : Fin k) :
    ∀ h : ℝ, ∀ hh : 0 ≤ h,
      MeasurableSet[branchingPast e s U ⟨h, hh⟩]
        {ω | positiveSplitStoppingHeight e s (U i) δ ω ≤ (h : EReal)} := by
  intro h hh
  exact positiveSplitStoppingHeight_sublevel_measurable e s U ⟨h, hh⟩ δ i

end LISPowerLaw.Proofs.ChildLaw

end
