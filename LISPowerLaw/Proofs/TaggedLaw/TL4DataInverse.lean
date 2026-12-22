module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Proofs.TagBranching.CellIntervals
public import LISPowerLaw.Proofs.TagBranching.Definitions
public import LISPowerLaw.Proofs.TagBranching.OutsideData

public import LISPowerLaw.Proofs.TaggedLaw.TL4DataCore

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- The inverse of a continuous strictly increasing clock crosses level `u` by height `h`
exactly when the clock at `h` is at least `u`. -/
theorem sInf_strictMono_inverse_le_iff (f : ℝ → ℝ≥0∞) (u : ℝ≥0) (h : ℝ)
    (hh0 : 0 ≤ h) (H : ℝ) (hhH : h < H)
    (hmono : MonotoneOn f (Set.Ici (0 : ℝ)))
    (hstrict : ∀ x : ℝ, h < x → x ≤ H → f h < f x)
    (hright : ∀ v : ℝ≥0∞, f h < v → ∃ δ > 0, ∀ x : ℝ,
      h ≤ x → x ≤ h + δ → f x < v)
    (hne : {x : ℝ | ∃ _hx : 0 ≤ x, (u : ℝ≥0∞) < f x}.Nonempty) :
    sInf {x : ℝ | ∃ _hx : 0 ≤ x, (u : ℝ≥0∞) < f x} ≤ h ↔
      (u : ℝ≥0∞) ≤ f h := by
  let S : Set ℝ := {x : ℝ | ∃ _hx : 0 ≤ x, (u : ℝ≥0∞) < f x}
  have hBdd : BddBelow S := ⟨0, fun x hx => hx.choose⟩
  change sInf S ≤ h ↔ (u : ℝ≥0∞) ≤ f h
  constructor
  · intro hinf
    by_contra hnot
    have hfu : f h < (u : ℝ≥0∞) := lt_of_not_ge hnot
    obtain ⟨δ, hδ, hbelow⟩ := hright (u : ℝ≥0∞) hfu
    let r : ℝ := h + δ
    have hr : h < r := by dsimp [r]; linarith
    have hrS : ∀ x ∈ S, r ≤ x := by
      intro x hx
      rcases hx with ⟨hx0, hux⟩
      by_contra hxr
      have hxr' : x ≤ r := le_of_not_ge hxr
      by_cases hxh : x ≤ h
      · have hfx : f x ≤ f h := by
          exact hmono (by simpa [Set.mem_Ici] using hx0)
            (by exact le_trans hx0 hxh) hxh
        exact (not_lt_of_ge hfx) (hfu.trans hux)
      · have hxh' : h < x := lt_of_not_ge hxh
        exact (not_lt_of_ge (le_of_lt (hbelow x hxh'.le (by simpa [r] using hxr')))) hux
    have hrle : r ≤ sInf S := le_csInf hne hrS
    exact (lt_irrefl h (hr.trans_le (hrle.trans hinf)))
  · intro huf
    by_contra hnot
    have hhs : h < sInf S := lt_of_not_ge hnot
    have hhy : h < min (sInf S) H := lt_min hhs hhH
    obtain ⟨x, hx⟩ := exists_between hhy
    have hx0 : 0 ≤ x := le_trans hh0 hx.1.le
    have hstrictx : f h < f x := hstrict x hx.1 (le_of_lt hx.2 |>.trans (min_le_right _ _))
    have hxmem : x ∈ S := ⟨hx0, lt_of_le_of_lt huf hstrictx⟩
    exact (not_lt_of_ge (csInf_le hBdd hxmem))
      (lt_of_lt_of_le hx.2 (min_le_left _ _))

/-- At a living tagged height, the inverse clock is below the height exactly when its
operational time is no larger than the clock value there. -/
theorem taggedInverseClock_le_iff_of_active (e : C(I, ℝ)) (t : I) (u : ℝ≥0)
    (h : ℝ) (hh0 : 0 ≤ h) (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    sInf {h' : ℝ | ∃ hh' : 0 ≤ h',
      (u : ℝ≥0∞) < taggedLampertiClock e t ⟨h', hh'⟩} ≤ h ↔
      (u : ℝ≥0∞) ≤ taggedLampertiClock e t ⟨h, hh0⟩ := by
  let H := (h + e t) / 2
  let f : ℝ → ℝ≥0∞ := fun x =>
    taggedLampertiClock e t ⟨max x 0, le_max_right x 0⟩
  have hhH : h < H := by dsimp [H]; linarith
  have hHE : H < e t := by dsimp [H]; linarith
  have hfh : f h = taggedLampertiClock e t ⟨h, hh0⟩ := by
    simp [f, max_eq_left hh0]
  have hnonempty : {x : ℝ | ∃ _ : 0 ≤ x, (u : ℝ≥0∞) < f x}.Nonempty := by
    obtain ⟨x, hx0, hx⟩ := (LISPowerLaw.taggedLampertiClock_set_nonempty e t u).1
    refine ⟨x, hx0, ?_⟩
    simpa [f, max_eq_left hx0] using hx
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := by simpa [Set.mem_Ici] using hx
    have hy0 : 0 ≤ y := by simpa [Set.mem_Ici] using hy
    simpa [f, max_eq_left hx0, max_eq_left hy0] using
      taggedLampertiClock_mono_tlaw e t hxy
  have hstrict : ∀ x : ℝ, h < x → x ≤ H → f h < f x := by
    intro x hxh hxH
    have hx0 : 0 ≤ x := le_trans hh0 hxh.le
    simpa [f, max_eq_left hh0, max_eq_left hx0] using
      taggedLampertiClock_strict_of_active e t hh0 hxh (lt_of_le_of_lt hxH hHE) ht
  have hright : ∀ v : ℝ≥0∞, f h < v → ∃ δ > 0, ∀ x : ℝ,
      h ≤ x → x ≤ h + δ → f x < v := by
    intro v hfv
    rw [hfh] at hfv
    obtain ⟨δ, hδ, hsmall⟩ :=
      taggedLampertiClock_right_near e t h H hh0 hhH hHE ht v hfv
    refine ⟨δ, hδ, ?_⟩
    intro x hx hxδ
    have hx0 : 0 ≤ x := le_trans hh0 hx
    simpa [f, max_eq_left hx0] using hsmall x hx hxδ
  have hmain := sInf_strictMono_inverse_le_iff f u h hh0 H hhH
    hmono hstrict hright hnonempty
  have hS : {x : ℝ | ∃ hx : 0 ≤ x, (u : ℝ≥0∞) < f x} =
      {x : ℝ | ∃ hx : 0 ≤ x, (u : ℝ≥0∞) < taggedLampertiClock e t ⟨x, hx⟩} := by
    ext x
    constructor
    · rintro ⟨hx, hux⟩
      refine ⟨hx, ?_⟩
      simpa [f, max_eq_left hx] using hux
    · rintro ⟨hx, hux⟩
      refine ⟨hx, ?_⟩
      simpa [f, max_eq_left hx] using hux
  rw [hS] at hmain
  simpa [f, max_eq_left hh0] using hmain

/-- Strictly below a live height, the inverse clock is below that height exactly below its
clock value. -/
theorem taggedInverseClock_lt_iff_of_active (e : C(I, ℝ)) (t : I) (u : ℝ≥0)
    (h : ℝ) (hh0 : 0 ≤ h) (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    sInf {h' : ℝ | ∃ hh' : 0 ≤ h',
      (u : ℝ≥0∞) < taggedLampertiClock e t ⟨h', hh'⟩} < h ↔
      (u : ℝ≥0∞) < taggedLampertiClock e t ⟨h, hh0⟩ := by
  let S : Set ℝ := {x : ℝ | ∃ hx : 0 ≤ x,
    (u : ℝ≥0∞) < taggedLampertiClock e t ⟨x, hx⟩}
  have hS_nonempty := (LISPowerLaw.taggedLampertiClock_set_nonempty e t u).1
  have hS_bdd : BddBelow S := ⟨0, fun x hx => hx.choose⟩
  change sInf S < h ↔ _
  constructor
  · intro hinf
    obtain ⟨x, ⟨hx0, hxu⟩, hxh⟩ := exists_lt_of_csInf_lt hS_nonempty hinf
    have hmono := taggedLampertiClock_mono_tlaw e t (a := ⟨x, hx0⟩)
      (b := ⟨h, hh0⟩) (le_of_lt hxh)
    exact lt_of_lt_of_le hxu hmono
  · intro huc
    by_cases hzero : h = 0
    · subst h
      simp [taggedLampertiClock] at huc
    · have hpos : 0 < h := lt_of_le_of_ne hh0 (Ne.symm hzero)
      obtain ⟨δ, hδ, hsmall⟩ :=
        taggedLampertiClock_left_near e t h hpos hh ht u huc
      let ε := min δ (h / 2)
      have hε : 0 < ε := by dsimp [ε]; exact lt_min hδ (by linarith)
      have hεδ : ε ≤ δ := by dsimp [ε]; exact min_le_left _ _
      have hεh : ε ≤ h / 2 := by dsimp [ε]; exact min_le_right _ _
      let x := h - ε / 2
      have hx0 : 0 ≤ x := by dsimp [x]; nlinarith
      have hxlower : h - δ ≤ x := by dsimp [x]; linarith
      have hxupper : x ≤ h := by dsimp [x]; linarith
      have hxS : x ∈ S := ⟨hx0, hsmall x hx0 hxlower hxupper⟩
      exact lt_of_le_of_lt (csInf_le hS_bdd hxS) (by dsimp [x]; linarith)
/-- The height-`h` cell is alive exactly when its endpoint observation is a nonempty interval. -/
theorem oneTagPastDataMap_active_iff {Ω : Type*} (e : Ω → C(I, ℝ)) (U : Ω → I)
    (h : ℝ) (q : Set.Ici (0 : ℚ)) (hq : h ≤ (q : ℝ)) (ω : Ω) :
    (((oneTagPastDataMap e U h ω).2 q).1 : ℝ) <
        (((oneTagPastDataMap e U h ω).2 q).2 : ℝ) ↔
      U ω ∈ Set.Ioo (0 : I) 1 ∧ h < e ω (U ω) := by
  change ((sInf (TagBranching.cellOf (e ω) (U ω) (min ((q : ℚ) : ℝ) h)) : I) : ℝ) <
      ((sSup (TagBranching.cellOf (e ω) (U ω) (min ((q : ℚ) : ℝ) h)) : I) : ℝ) ↔ _
  rw [min_eq_right hq]
  constructor
  · intro hwidth
    have hne : (TagBranching.cellOf (e ω) (U ω) h).Nonempty := by
      by_contra hne
      have hempty : TagBranching.cellOf (e ω) (U ω) h = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hne
      rw [hempty, sInf_empty] at hwidth
      have hsup : sSup (∅ : Set I) = (⊥ : I) := by simp
      rw [hsup] at hwidth
      norm_num at hwidth
    have htag : U ω ∈ {x : I | x ∈ Set.Ioo (0 : I) 1 ∧ h < e ω x} :=
      (connectedComponentIn_nonempty_iff).mp hne
    exact htag
  · rintro ⟨ht, hh⟩
    exact_mod_cast TagBranching.cellLo_lt_cellHi_of_superlevel ht hh

/-- Below an active cut, clipping the path and moving the tag to the observed cell midpoint
preserves the tagged fragment length. -/
theorem taggedFragmentLength_clipped_midpoint_eq (e : C(I, ℝ)) (t : I) (h s : ℝ)
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) (hsh : s < h) :
    taggedFragmentLength (TagBranching.clippedPath e h)
      (TagBranching.outsideAnchor (TagBranching.outside e t h)) s =
        taggedFragmentLength e t s := by
  let m := TagBranching.outsideAnchor (TagBranching.outside e t h)
  have hm : m ∈ TagBranching.cellOf e t h := by
    exact TagBranching.outsideAnchor_mem_cellOf e t h ht hh
  have hms : m ∈ TagBranching.cellOf e t s :=
    TagBranching.cellOf_mono_level e t hsh.le hm
  have hsame : TagBranching.cellOf e t s = TagBranching.cellOf e m s :=
    connectedComponentIn_eq hms
  have hclip : TagBranching.cellOf (TagBranching.clippedPath e h) m s =
      TagBranching.cellOf e m s :=
    TagBranching.cellOf_clippedPath_eq_of_lt e m hsh
  change ((volume : Measure I)
      (LISPowerLaw.taggedCell (TagBranching.clippedPath e h) m s)).toReal = _
  unfold LISPowerLaw.taggedFragmentLength
  rw [← TagBranching.cellOf_eq_taggedCell, hclip, hsame.symm,
    TagBranching.cellOf_eq_taggedCell]

/-- A midpoint of a tagged cell at `q` remains a valid tag for every lower clipped level. -/
theorem taggedFragmentLength_clipped_midpoint_eq_of_level (e : C(I, ℝ)) (t : I)
    (H q s : ℝ) (ht : t ∈ Set.Ioo (0 : I) 1) (hqH : q < H) (hqE : q < e t)
    (hsq : s ≤ q) :
    taggedFragmentLength (TagBranching.clippedPath e H)
      (TagBranching.outsideAnchor (TagBranching.outside e t q)) s =
        taggedFragmentLength e t s := by
  let m := TagBranching.outsideAnchor (TagBranching.outside e t q)
  have hm : m ∈ TagBranching.cellOf e t q :=
    TagBranching.outsideAnchor_mem_cellOf e t q ht hqE
  have hms : m ∈ TagBranching.cellOf e t s := by
    by_cases hsq' : s = q
    · simpa [hsq'] using hm
    · exact TagBranching.cellOf_mono_level e t (le_of_lt (lt_of_le_of_ne hsq hsq')) hm
  have hsame : TagBranching.cellOf e t s = TagBranching.cellOf e m s :=
    connectedComponentIn_eq hms
  have hclip : TagBranching.cellOf (TagBranching.clippedPath e H) m s =
      TagBranching.cellOf e m s :=
    TagBranching.cellOf_clippedPath_eq_of_lt e m (lt_of_le_of_lt hsq hqH)
  change ((volume : Measure I)
      (LISPowerLaw.taggedCell (TagBranching.clippedPath e H) m s)).toReal = _
  unfold LISPowerLaw.taggedFragmentLength
  rw [← TagBranching.cellOf_eq_taggedCell, hclip, hsame.symm,
    TagBranching.cellOf_eq_taggedCell]

/-- Clipping at `H` and moving the tag to a level-`q` cell midpoint preserves all clock values
through `q` when `q < H`. -/
theorem taggedLampertiClock_clipped_midpoint_eq_of_level (e : C(I, ℝ)) (t : I)
    (H q k : ℝ) (hk0 : 0 ≤ k) (hkq : k ≤ q) (hqH : q < H) (hqE : q < e t)
    (ht : t ∈ Set.Ioo (0 : I) 1) :
    taggedLampertiClock (TagBranching.clippedPath e H)
        (TagBranching.outsideAnchor (TagBranching.outside e t q)) ⟨k, hk0⟩ =
      taggedLampertiClock e t ⟨k, hk0⟩ := by
  have hkernel : (fun s : ℝ =>
      if s ∈ Set.Ioc (0 : ℝ) k then
        if taggedFragmentLength (TagBranching.clippedPath e H)
            (TagBranching.outsideAnchor (TagBranching.outside e t q)) s = 0 then
          (⊤ : ℝ≥0∞) else ENNReal.ofReal (1 / Real.sqrt
            (taggedFragmentLength (TagBranching.clippedPath e H)
              (TagBranching.outsideAnchor (TagBranching.outside e t q)) s))
      else 0) =ᵐ[volume]
      (fun s : ℝ => if s ∈ Set.Ioc (0 : ℝ) k then
        if taggedFragmentLength e t s = 0 then (⊤ : ℝ≥0∞) else
          ENNReal.ofReal (1 / Real.sqrt (taggedFragmentLength e t s)) else 0) := by
    apply Filter.Eventually.of_forall
    intro s
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) k
    · have hsk : s ≤ q := le_trans hs.2 hkq
      have hlen := taggedFragmentLength_clipped_midpoint_eq_of_level e t H q s ht hqH hqE hsk
      simp [hs, hlen]
    · simp [hs]
  rw [taggedLampertiClock, taggedLampertiClock,
    ← lintegral_indicator (measurableSet_Ioc),
    ← lintegral_indicator (measurableSet_Ioc)]
  simpa only [Set.indicator_apply] using lintegral_congr_ae hkernel

/-- An active tagged clock is strictly larger at every later nonnegative height. -/
theorem taggedLampertiClock_gt_of_active (e : C(I, ℝ)) (t : I) {q x : ℝ}
    (hq0 : 0 ≤ q) (hqx : q < x) (hqE : q < e t)
    (ht : t ∈ Set.Ioo (0 : I) 1) :
    taggedLampertiClock e t ⟨q, hq0⟩ <
      taggedLampertiClock e t ⟨x, le_trans hq0 hqx.le⟩ := by
  let b := min x ((q + e t) / 2)
  have hqb : q < b := by
    dsimp [b]
    exact lt_min hqx (by linarith)
  have hbE : b < e t := by
    dsimp [b]
    exact min_lt_of_right_lt (by linarith)
  have hbx : b ≤ x := min_le_left _ _
  have hstrict := taggedLampertiClock_strict_of_active e t hq0 hqb hbE ht
  exact lt_of_lt_of_le hstrict (taggedLampertiClock_mono_tlaw e t hbx)

/-- The reverse Lamperti coordinate is recovered from a lower observed cell and clipped path. -/
theorem taggedLampertiXi_clipped_midpoint_eq_of_level (e : C(I, ℝ)) (t : I)
    (H q : ℝ) (r : ℝ≥0) (hq0 : 0 ≤ q)
    (hrq : (r : ℝ≥0∞) ≤ taggedLampertiClock e t ⟨q, hq0⟩) (hqH : q < H)
    (hqE : q < e t) (ht : t ∈ Set.Ioo (0 : I) 1) :
    taggedLampertiXi (TagBranching.clippedPath e H)
      (TagBranching.outsideAnchor (TagBranching.outside e t q)) r =
        taggedLampertiXi e t r := by
  let e' := TagBranching.clippedPath e H
  let t' := TagBranching.outsideAnchor (TagBranching.outside e t q)
  let S : Set ℝ := {x : ℝ | ∃ hx : 0 ≤ x,
    (r : ℝ≥0∞) < taggedLampertiClock e t ⟨x, hx⟩}
  let S' : Set ℝ := {x : ℝ | ∃ hx : 0 ≤ x,
    (r : ℝ≥0∞) < taggedLampertiClock e' t' ⟨x, hx⟩}
  have hclockQ : taggedLampertiClock e t ⟨q, hq0⟩ =
      taggedLampertiClock e' t' ⟨q, hq0⟩ := by
    exact (taggedLampertiClock_clipped_midpoint_eq_of_level e t H q q
      hq0 le_rfl hqH hqE ht).symm
  have hactive' : q < e' t' := by
    have hm := TagBranching.outsideAnchor_mem_cellOf e t q ht hqE
    have hqem : q < e t' := (TagBranching.cellOf_subset_superlevel e t q hm).2
    change q < min (e t') H
    exact lt_min hqem hqH
  have ht' : t' ∈ Set.Ioo (0 : I) 1 := by
    have hm := TagBranching.outsideAnchor_mem_cellOf e t q ht hqE
    exact (TagBranching.cellOf_subset_superlevel e t q hm).1
  have hS_eq : S = S' := by
    ext x
    constructor <;> intro hx
    · rcases hx with ⟨hx0, hxr⟩
      by_cases hxq : x ≤ q
      · have hclock := taggedLampertiClock_clipped_midpoint_eq_of_level
          e t H q x hx0 hxq hqH hqE ht
        refine ⟨hx0, ?_⟩
        exact hxr.trans_eq hclock.symm
      · have hqx : q < x := lt_of_not_ge hxq
        have hqle : (r : ℝ≥0∞) ≤ taggedLampertiClock e' t' ⟨q, hq0⟩ := by
          exact hrq.trans_eq hclockQ
        by_cases heq : (r : ℝ≥0∞) = taggedLampertiClock e t ⟨q, hq0⟩
        · have _hgt := taggedLampertiClock_gt_of_active e t hq0 hqx hqE ht
          have hgt' := taggedLampertiClock_gt_of_active e' t' hq0 hqx hactive' ht'
          have hxmem : (r : ℝ≥0∞) < taggedLampertiClock e' t' ⟨x, hx0⟩ := by
            rw [heq, hclockQ]
            exact hgt'
          exact ⟨hx0, hxmem⟩
        · have hlt : (r : ℝ≥0∞) < taggedLampertiClock e t ⟨q, hq0⟩ :=
            lt_of_le_of_ne hrq heq
          have hlt' : (r : ℝ≥0∞) < taggedLampertiClock e' t' ⟨q, hq0⟩ := by
            exact hlt.trans_eq hclockQ
          have hmono' := taggedLampertiClock_mono_tlaw e' t'
            (a := ⟨q, hq0⟩) (b := ⟨x, hx0⟩) (le_of_lt hqx)
          exact ⟨hx0, lt_of_lt_of_le hlt' hmono'⟩
    · rcases hx with ⟨hx0, hxr⟩
      by_cases hxq : x ≤ q
      · have hclock := taggedLampertiClock_clipped_midpoint_eq_of_level
          e t H q x hx0 hxq hqH hqE ht
        refine ⟨hx0, ?_⟩
        exact hxr.trans_eq hclock
      · have hqx : q < x := lt_of_not_ge hxq
        have hqle : (r : ℝ≥0∞) ≤ taggedLampertiClock e t ⟨q, hq0⟩ :=
          hrq
        by_cases heq : (r : ℝ≥0∞) = taggedLampertiClock e t ⟨q, hq0⟩
        · have _hgt := taggedLampertiClock_gt_of_active e' t' hq0 hqx hactive' ht'
          have hxmem : (r : ℝ≥0∞) < taggedLampertiClock e t ⟨x, hx0⟩ := by
            rw [heq]
            exact taggedLampertiClock_gt_of_active e t hq0 hqx hqE ht
          exact ⟨hx0, hxmem⟩
        · have hlt : (r : ℝ≥0∞) < taggedLampertiClock e t ⟨q, hq0⟩ :=
            lt_of_le_of_ne hqle heq
          have hlt' : (r : ℝ≥0∞) < taggedLampertiClock e t ⟨q, hq0⟩ := hlt
          have hmono := taggedLampertiClock_mono_tlaw e t
            (a := ⟨q, hq0⟩) (b := ⟨x, hx0⟩) (le_of_lt hqx)
          exact ⟨hx0, lt_of_lt_of_le hlt' hmono⟩
  have hstar : sInf S = sInf S' := by rw [hS_eq]
  unfold LISPowerLaw.taggedLampertiXi
  change (if taggedFragmentLength e' t' (sInf S') = 0 then ⊤ else
      ((-Real.log (taggedFragmentLength e' t' (sInf S')) : ℝ) : EReal)) = _
  rw [← hstar]
  have hstarle : sInf S ≤ q := by
    by_cases hlt : (r : ℝ≥0∞) < taggedLampertiClock e t ⟨q, hq0⟩
    · exact csInf_le (LISPowerLaw.taggedLampertiClock_set_nonempty e t r).2
        ⟨hq0, hlt⟩
    · have heq : (r : ℝ≥0∞) = taggedLampertiClock e t ⟨q, hq0⟩ := le_antisymm hrq (le_of_not_gt hlt)
      have hS_i : S = Set.Ioi q := by
        ext x
        constructor
        · rintro ⟨hx0, hxr⟩
          by_contra hxq
          have hle := taggedLampertiClock_mono_tlaw e t
            (a := ⟨x, hx0⟩) (b := ⟨q, hq0⟩) (le_of_not_gt hxq)
          rw [heq] at hxr
          exact (not_lt_of_ge hle) hxr
        · intro hqx
          change q < x at hqx
          exact ⟨le_trans hq0 hqx.le,
            (heq ▸ taggedLampertiClock_gt_of_active e t hq0 hqx hqE ht)⟩
      rw [hS_i, csInf_Ioi]
  have hstarle' : sInf S' ≤ q := by rw [← hstar]; exact hstarle
  have hlen := taggedFragmentLength_clipped_midpoint_eq_of_level e t H q (sInf S)
    ht hqH hqE hstarle
  rw [hlen]

/-- At the clipping height, the clipped and original tagged clocks agree through that height. -/
theorem taggedLampertiClock_clipped_midpoint_eq_of_cut (e : C(I, ℝ)) (t : I)
    (h k : ℝ) (hk0 : 0 ≤ k) (hkh : k ≤ h) (hh : h < e t)
    (ht : t ∈ Set.Ioo (0 : I) 1) :
    taggedLampertiClock (TagBranching.clippedPath e h)
        (TagBranching.outsideAnchor (TagBranching.outside e t h)) ⟨k, hk0⟩ =
      taggedLampertiClock e t ⟨k, hk0⟩ := by
  have hnot : ∀ᵐ s : ℝ ∂(volume : Measure ℝ), s ≠ h := by
    simp [ae_iff, measure_singleton]
  have hkernel : (fun s : ℝ =>
      if s ∈ Set.Ioc (0 : ℝ) k then
        if taggedFragmentLength (TagBranching.clippedPath e h)
            (TagBranching.outsideAnchor (TagBranching.outside e t h)) s = 0 then
          (⊤ : ℝ≥0∞) else ENNReal.ofReal (1 / Real.sqrt
            (taggedFragmentLength (TagBranching.clippedPath e h)
              (TagBranching.outsideAnchor (TagBranching.outside e t h)) s))
      else 0) =ᵐ[volume]
      (fun s : ℝ => if s ∈ Set.Ioc (0 : ℝ) k then
        if taggedFragmentLength e t s = 0 then (⊤ : ℝ≥0∞) else
          ENNReal.ofReal (1 / Real.sqrt (taggedFragmentLength e t s)) else 0) := by
    filter_upwards [hnot] with s hs
    by_cases hsset : s ∈ Set.Ioc (0 : ℝ) k
    · have hsh : s < h := lt_of_le_of_ne (le_trans hsset.2 hkh) hs
      have hlen := taggedFragmentLength_clipped_midpoint_eq e t h s ht hh hsh
      simp [hsset, hlen]
    · simp [hsset]
  rw [taggedLampertiClock, taggedLampertiClock,
    ← lintegral_indicator (measurableSet_Ioc),
    ← lintegral_indicator (measurableSet_Ioc)]
  simpa only [Set.indicator_apply] using lintegral_congr_ae hkernel

/-- Before the inverse clock reaches the cut, clipping the path preserves its reverse Lamperti
coordinate. -/
theorem taggedLampertiXi_clipped_midpoint_eq_of_cut (e : C(I, ℝ)) (t : I)
    (h : ℝ) (r : ℝ≥0) (hh0 : 0 ≤ h) (hh : h < e t)
    (hr : (r : ℝ≥0∞) < taggedLampertiClock e t ⟨h, hh0⟩)
    (ht : t ∈ Set.Ioo (0 : I) 1) :
    taggedLampertiXi (TagBranching.clippedPath e h)
      (TagBranching.outsideAnchor (TagBranching.outside e t h)) r =
        taggedLampertiXi e t r := by
  let e' := TagBranching.clippedPath e h
  let t' := TagBranching.outsideAnchor (TagBranching.outside e t h)
  let S : Set ℝ := {x : ℝ | ∃ hx : 0 ≤ x,
    (r : ℝ≥0∞) < taggedLampertiClock e t ⟨x, hx⟩}
  let S' : Set ℝ := {x : ℝ | ∃ hx : 0 ≤ x,
    (r : ℝ≥0∞) < taggedLampertiClock e' t' ⟨x, hx⟩}
  have hclockH : taggedLampertiClock e t ⟨h, hh0⟩ =
      taggedLampertiClock e' t' ⟨h, hh0⟩ := by
    exact (taggedLampertiClock_clipped_midpoint_eq_of_cut e t h h hh0 le_rfl hh ht).symm
  have hS_eq : S = S' := by
    ext x
    constructor <;> intro hx
    · rcases hx with ⟨hx0, hxr⟩
      by_cases hxh : x ≤ h
      · have hclock := taggedLampertiClock_clipped_midpoint_eq_of_cut
          e t h x hx0 hxh hh ht
        exact ⟨hx0, hxr.trans_eq hclock.symm⟩
      · have hxh' : h < x := lt_of_not_ge hxh
        have hxhClock : (r : ℝ≥0∞) < taggedLampertiClock e t ⟨h, hh0⟩ := hr
        have hxClock' : (r : ℝ≥0∞) < taggedLampertiClock e' t' ⟨h, hh0⟩ := by
          rw [← hclockH]
          exact hxhClock
        exact ⟨hx0, lt_of_lt_of_le hxClock'
          (taggedLampertiClock_mono_tlaw e' t' (a := ⟨h, hh0⟩)
            (b := ⟨x, hx0⟩) (le_of_lt hxh'))⟩
    · rcases hx with ⟨hx0, hxr⟩
      by_cases hxh : x ≤ h
      · have hclock := taggedLampertiClock_clipped_midpoint_eq_of_cut
          e t h x hx0 hxh hh ht
        exact ⟨hx0, hxr.trans_eq hclock⟩
      · have hxh' : h < x := lt_of_not_ge hxh
        exact ⟨hx0, lt_of_lt_of_le hr
          (taggedLampertiClock_mono_tlaw e t (a := ⟨h, hh0⟩)
            (b := ⟨x, hx0⟩) (le_of_lt hxh'))⟩
  have hstar : sInf S = sInf S' := by rw [hS_eq]
  unfold LISPowerLaw.taggedLampertiXi
  change (if taggedFragmentLength e' t' (sInf S') = 0 then ⊤ else
      ((-Real.log (taggedFragmentLength e' t' (sInf S')) : ℝ) : EReal)) = _
  rw [← hstar]
  have hstarlt : sInf S < h := by
    have hhpos : 0 < h := by
      by_contra hn
      have hz : h = 0 := le_antisymm (not_lt.mp hn) hh0
      have hheight : (⟨h, hh0⟩ : Set.Ici (0 : ℝ)) = ⟨0, by norm_num⟩ := by
        apply Subtype.ext
        exact hz
      rw [hheight] at hr
      simp [taggedLampertiClock] at hr
    obtain ⟨δ, hδ, hsmall⟩ := taggedLampertiClock_left_near e t h
      hhpos
      hh ht r hr
    let x := h - min δ (h / 2) / 2
    have hε : 0 < min δ (h / 2) := lt_min hδ (by linarith)
    have hx0 : 0 ≤ x := by dsimp [x]; nlinarith [min_le_right δ (h / 2)]
    have hxlow : h - δ ≤ x := by dsimp [x]; linarith [min_le_left δ (h / 2)]
    have hxhigh : x ≤ h := by dsimp [x]; linarith
    have hxS : x ∈ S := ⟨hx0, hsmall x hx0 hxlow hxhigh⟩
    exact lt_of_le_of_lt (csInf_le (LISPowerLaw.taggedLampertiClock_set_nonempty e t r).2 hxS)
      (by dsimp [x]; linarith)
  have hlen := taggedFragmentLength_clipped_midpoint_eq e t h (sInf S)
    ht hh hstarlt
  rw [hlen]


end LISPowerLaw.Proofs.TaggedLaw

end
