module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Proofs.TaggedLaw.TL4
public import LISPowerLaw.Proofs.TaggedLaw.TL5

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

private noncomputable def xiFromPast (Ξ : (I → ℝ) × I → ℝ≥0 → EReal)
    (u : ℝ≥0) (q : Set.Ici (0 : ℚ)) (d : OneTagPastData) : Set.Iic u → EReal :=
  fun r => Ξ (d.1,
    TagBranching.outsideAnchor
      ((((d.2 q).1 : I) : ℝ), (((d.2 q).2 : I) : ℝ), d.1)) (r : ℝ≥0)

private theorem measurable_xiFromPast (Ξ : (I → ℝ) × I → ℝ≥0 → EReal)
    (hΞ : Measurable Ξ) (u : ℝ≥0) (q : Set.Ici (0 : ℚ)) :
    Measurable fun d : OneTagPastData => xiFromPast Ξ u q d := by
  apply Measurable.of_eval
  intro r
  have hpath : Measurable fun d : OneTagPastData => d.1 := measurable_fst
  let anchor : OneTagPastData → I := fun d => TagBranching.outsideAnchor
    ((((d.2 q).1 : I) : ℝ), (((d.2 q).2 : I) : ℝ), d.1)
  have hanchor : Measurable anchor := by
    have f : Measurable fun d : OneTagPastData =>
        ((((d.2 q).1 : I) : ℝ), (((d.2 q).2 : I) : ℝ)) := by fun_prop
    have hm : Measurable fun d : OneTagPastData =>
        ((((d.2 q).1 : I) : ℝ) + (((d.2 q).2 : I) : ℝ)) / 2 :=
      (f.fst.add f.snd).div_const 2
    have hproj := (@continuous_projIcc ℝ _ 0 1 zero_le_one _ _).measurable.comp hm
    change Measurable (fun d : OneTagPastData => Set.projIcc 0 1 zero_le_one
      (((((d.2 q).1 : I) : ℝ) + (((d.2 q).2 : I) : ℝ)) / 2))
    exact hproj
  have hpair : Measurable fun d : OneTagPastData => (d.1, anchor d) := hpath.prodMk hanchor
  have hXiFun : Measurable fun d : OneTagPastData => Ξ
      (d.1, anchor d) := hΞ.comp hpair
  simpa [xiFromPast, anchor, TagBranching.outsideAnchor] using
    Measurable.eval (a := (r : ℝ≥0)) hXiFun

private noncomputable def xiPastBoundaryValue
    (q : Set.Ici (0 : ℚ)) (d : OneTagPastData) : EReal :=
  let w : ℝ := (((d.2 q).2 : I) : ℝ) - (((d.2 q).1 : I) : ℝ)
  if w = 0 then ⊤ else ((-Real.log w : ℝ) : EReal)

private theorem measurable_xiPastBoundaryValue (q : Set.Ici (0 : ℚ)) :
    Measurable (xiPastBoundaryValue q) := by
  let w : OneTagPastData → ℝ := fun d =>
    (((d.2 q).2 : I) : ℝ) - (((d.2 q).1 : I) : ℝ)
  have hw : Measurable w := by fun_prop
  have hz : MeasurableSet {d : OneTagPastData | w d = 0} :=
    measurableSet_eq_fun hw measurable_const
  have hv : Measurable fun d : OneTagPastData => ((-Real.log (w d) : ℝ) : EReal) :=
    measurable_coe_real_ereal.comp (measurable_neg.comp (Real.measurable_log.comp hw))
  change Measurable (fun d : OneTagPastData =>
    if w d = 0 then (⊤ : EReal) else ((-Real.log (w d) : ℝ) : EReal))
  exact Measurable.ite hz measurable_const hv

private noncomputable def xiFromPastBoundary (Ξ : (I → ℝ) × I → ℝ≥0 → EReal)
    (u : ℝ≥0) (q : Set.Ici (0 : ℚ)) (d : OneTagPastData) : Set.Iic u → EReal :=
  fun r => if (r : ℝ≥0) = u then xiPastBoundaryValue q d else xiFromPast Ξ u q d r

private theorem measurable_xiFromPastBoundary (Ξ : (I → ℝ) × I → ℝ≥0 → EReal)
    (hΞ : Measurable Ξ) (u : ℝ≥0) (q : Set.Ici (0 : ℚ)) :
    Measurable fun d : OneTagPastData => xiFromPastBoundary Ξ u q d := by
  apply Measurable.of_eval
  intro r
  by_cases hr : (r : ℝ≥0) = u
  · simp [xiFromPastBoundary, hr]
    exact measurable_xiPastBoundaryValue q
  · simp [xiFromPastBoundary, hr]
    exact Measurable.eval (a := r) (measurable_xiFromPast Ξ hΞ u q)

private theorem active_of_taggedFragmentLength_pos (f : C(I, ℝ)) (t : I) (x : ℝ)
    (hpos : 0 < taggedFragmentLength f t x) :
    t ∈ Set.Ioo (0 : I) 1 ∧ x < f t := by
  have hne : (LISPowerLaw.taggedCell f t x).Nonempty := by
    by_contra hne
    have hempty : LISPowerLaw.taggedCell f t x = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    have hzero : taggedFragmentLength f t x = 0 := by
      simp [taggedFragmentLength, hempty]
    rw [hzero] at hpos
    exact (lt_irrefl 0 hpos)
  have htag := (connectedComponentIn_nonempty_iff).mp
    (show (TagBranching.cellOf f t x).Nonempty from by
      rw [TagBranching.cellOf_eq_taggedCell]
      exact hne)
  exact htag

/-- TL4b: events of `σ(ξ_r, r ≤ u)` on the survival event lie in the past at the inverse clock. -/
theorem measurableSet_xiPast_inter_alive {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (U : Ω → I) (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hU : Measurable U) (u : ℝ≥0) (B : Set Ω)
    (hB : MeasurableSet[MeasurableSpace.comap
      (fun ω (r : Set.Iic u) => taggedLampertiXi (e ω) (U ω) r) inferInstance] B)
    (h : ℝ) (hh : 0 ≤ h) :
    MeasurableSet[TagBranching.oneTagPast e U ⟨h, hh⟩]
      (B ∩ {ω | taggedLampertiXi (e ω) (U ω) u ≠ ⊤} ∩
        {ω | sInf {h' : ℝ | ∃ hh' : 0 ≤ h',
          (u : ℝ≥0∞) < taggedLampertiClock (e ω) (U ω) ⟨h', hh'⟩} ≤ h}) := by
  classical
  have _he_meas_used := he_meas
  have _hU_used := hU
  let ξhist : Ω → Set.Iic u → EReal := fun ω r =>
    taggedLampertiXi (e ω) (U ω) r
  change MeasurableSet[MeasurableSpace.comap ξhist inferInstance] B at hB
  obtain ⟨C, hC, hBC⟩ := MeasurableSpace.measurableSet_comap.mp hB
  obtain ⟨Ξ, hΞ, hΞid⟩ := exists_measurable_xiMap
  let data : Ω → OneTagPastData := oneTagPastDataMap e U h
  let Q := Set.Ici (0 : ℚ)
  have hq_count : Countable Q := inferInstance
  -- Each rational cut strictly below `h` gives a measurable data set on which the
  -- reconstructed stopped history is the original history.
  let qset : Set Q := {q | (q : ℝ) < h}
  let Aq : Set OneTagPastData := ⋃ q ∈ qset,
    {d | (((d.2 q).1 : ℝ) < ((d.2 q).2 : ℝ)) ∧
      (u : ℝ≥0∞) ≤ oneTagPastClock (q : ℝ) d ∧ xiFromPast Ξ u q d ∈ C}
  have hAq : MeasurableSet Aq := by
    change MeasurableSet (⋃ q ∈ qset,
      {d : OneTagPastData | (((d.2 q).1 : ℝ) < ((d.2 q).2 : ℝ)) ∧
        (u : ℝ≥0∞) ≤ oneTagPastClock (q : ℝ) d ∧ xiFromPast Ξ u q d ∈ C})
    apply MeasurableSet.iUnion
    intro q
    apply MeasurableSet.iUnion
    intro hq
    by_cases hqh : (q : ℝ) < h
    · change (q : ℝ) < h at hq
      have hactive : MeasurableSet {d : OneTagPastData |
          ((d.2 q).1 : ℝ) < ((d.2 q).2 : ℝ)} := by
        exact measurableSet_lt (by fun_prop) (by fun_prop)
      have hclock : MeasurableSet {d : OneTagPastData |
          (u : ℝ≥0∞) ≤ oneTagPastClock (q : ℝ) d} := by
        exact measurableSet_le measurable_const (measurable_oneTagPastClock (q : ℝ))
      have hhist : MeasurableSet {d : OneTagPastData | xiFromPast Ξ u q d ∈ C} :=
        hC.preimage (measurable_xiFromPast Ξ hΞ u q)
      exact hactive.inter (hclock.inter hhist)
    · change (q : ℝ) < h at hq
      exact (hqh hq).elim
  obtain ⟨qR, hqR⟩ := exists_rat_gt h
  have hqR0 : 0 ≤ (qR : ℚ) := by exact_mod_cast hh.trans hqR.le
  let qB : Q := ⟨qR, hqR0⟩
  have hqBh : h ≤ (qB : ℝ) := hqR.le
  let Ab : Set OneTagPastData := {d |
    ((d.2 qB).1 : ℝ) < ((d.2 qB).2 : ℝ) ∧
      oneTagPastClock h d = (u : ℝ≥0∞) ∧ xiFromPastBoundary Ξ u qB d ∈ C}
  have hAb : MeasurableSet Ab := by
    have hactive : MeasurableSet {d : OneTagPastData |
        ((d.2 qB).1 : ℝ) < ((d.2 qB).2 : ℝ)} := by
      exact measurableSet_lt (by fun_prop) (by fun_prop)
    have hclock : MeasurableSet {d : OneTagPastData |
        oneTagPastClock h d = (u : ℝ≥0∞)} :=
      measurableSet_eq_fun (measurable_oneTagPastClock h) measurable_const
    have hhist : MeasurableSet {d : OneTagPastData |
        xiFromPastBoundary Ξ u qB d ∈ C} :=
      hC.preimage (measurable_xiFromPastBoundary Ξ hΞ u qB)
    exact hactive.inter (hclock.inter hhist)
  let A : Set OneTagPastData := Aq ∪ Ab
  have hA : MeasurableSet A := hAq.union hAb
  clear hq_count
  let τ : Ω → ℝ := fun ω => sInf {x : ℝ | ∃ hx : 0 ≤ x,
    (u : ℝ≥0∞) < taggedLampertiClock (e ω) (U ω) ⟨x, hx⟩}
  have hτ0 (ω : Ω) : 0 ≤ τ ω := by
    apply le_csInf ((LISPowerLaw.taggedLampertiClock_set_nonempty (e ω) (U ω) u).1)
    rintro x ⟨hx, _⟩
    exact hx
  have htarget : data ⁻¹' A = B ∩
      {ω | taggedLampertiXi (e ω) (U ω) u ≠ ⊤} ∩ {ω | τ ω ≤ h} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hd
      rcases hd with hdq | hdb
      · obtain ⟨q, hdq⟩ := Set.mem_iUnion.mp hdq
        obtain ⟨hqmem, hdq⟩ := Set.mem_iUnion.mp hdq
        change (q : ℝ) < h at hqmem
        rcases hdq with ⟨hactiveData, hclock, hhist⟩
        have hq0 : 0 ≤ (q : ℝ) := by exact_mod_cast q.property
        have hactive : U ω ∈ Set.Ioo (0 : I) 1 ∧ (q : ℝ) < (e ω) (U ω) := by
          apply (oneTagPastDataMap_active_iff e U (q : ℝ) q le_rfl ω).mp
          simpa [data, oneTagPastDataMap, min_eq_left hqmem.le] using hactiveData
        have hclockActual : oneTagPastClock (q : ℝ) (data ω) =
            taggedLampertiClock (e ω) (U ω) ⟨(q : ℝ), hq0⟩ := by
          simpa [data, oneTagPastDataMap] using oneTagPastClock_eq_taggedLampertiClock_of_cut
            (e ω) (U ω) h (q : ℝ) hq0 hqmem.le hactive.2 hactive.1
        have hclock' : (u : ℝ≥0∞) ≤ taggedLampertiClock (e ω) (U ω)
            ⟨(q : ℝ), hq0⟩ := hclock.trans_eq hclockActual
        have hτq : τ ω ≤ (q : ℝ) := by
          exact (taggedInverseClock_le_iff_of_active (e ω) (U ω) u (q : ℝ)
            hq0 hactive.1 hactive.2).2 hclock'
        have hlenq : 0 < taggedFragmentLength (e ω) (U ω) (q : ℝ) := by
          rw [taggedFragmentLength_eq_endpointWidth_of_active (e ω) (U ω) (q : ℝ)
            hactive.1 hactive.2]
          exact sub_pos.mpr (TagBranching.cellLo_lt_cellHi_of_superlevel hactive.1 hactive.2)
        have hlenτ : 0 < taggedFragmentLength (e ω) (U ω) (τ ω) :=
          lt_of_lt_of_le hlenq (LISPowerLaw.taggedFragmentLength_antitone
            (e ω) (U ω) hτq)
        have hlenneτ : taggedFragmentLength (e ω) (U ω) (τ ω) ≠ 0 := hlenτ.ne'
        have halive : taggedLampertiXi (e ω) (U ω) u ≠ ⊤ := by
          simp [taggedLampertiXi, τ, hlenneτ]
        have hhistEq : xiFromPast Ξ u q (data ω) = ξhist ω := by
          funext r
          have hrclock : (r : ℝ≥0∞) ≤ taggedLampertiClock (e ω) (U ω)
              ⟨(q : ℝ), hq0⟩ := by
            have hrU : (r : ℝ≥0) ≤ u := r.property
            exact le_trans (ENNReal.coe_le_coe.mpr hrU) hclock'
          change Ξ ((data ω).1, TagBranching.outsideAnchor
            (((((data ω).2 q).1 : I) : ℝ), ((((data ω).2 q).2 : I) : ℝ),
              (data ω).1)) (r : ℝ≥0) = ξhist ω r
          have hpath : (data ω).1 = ⇑(TagBranching.clippedPath (e ω) h) := by
            ext x
            rfl
          have htag : TagBranching.outsideAnchor
              (((((data ω).2 q).1 : I) : ℝ), ((((data ω).2 q).2 : I) : ℝ),
                (data ω).1) = TagBranching.outsideAnchor
              (TagBranching.outside (e ω) (U ω) (q : ℝ)) := by
            simp [TagBranching.outsideAnchor, data, oneTagPastDataMap,
              min_eq_left hqmem.le, TagBranching.outside,
              TagBranching.cellLo, TagBranching.cellHi]
          rw [htag, hpath, hΞid (TagBranching.clippedPath (e ω) h)
            (TagBranching.outsideAnchor (TagBranching.outside (e ω) (U ω) (q : ℝ)))]
          convert taggedLampertiXi_clipped_midpoint_eq_of_level (e ω) (U ω) h
            (q : ℝ) (r : ℝ≥0) hq0 hrclock hqmem hactive.2 hactive.1 using 1
        have hτh : τ ω ≤ h := hτq.trans (le_of_lt hqmem)
        refine ⟨⟨?_, halive⟩, hτh⟩
        · rw [← hBC]
          change ξhist ω ∈ C
          exact hhistEq ▸ hhist
      · rcases hdb with ⟨hactiveData, hclockEq, hhist⟩
        have hactive : U ω ∈ Set.Ioo (0 : I) 1 ∧ h < (e ω) (U ω) := by
          apply (oneTagPastDataMap_active_iff e U h qB hqBh ω).mp
          simpa [data, oneTagPastDataMap, min_eq_right hqBh] using hactiveData
        have hclockActual : oneTagPastClock h (data ω) =
            taggedLampertiClock (e ω) (U ω) ⟨h, hh⟩ := by
          simpa [data, oneTagPastDataMap] using oneTagPastClock_eq_taggedLampertiClock_of_active
            (e ω) (U ω) h hh hactive.1 hactive.2
        have hclockU : (u : ℝ≥0∞) = taggedLampertiClock (e ω) (U ω) ⟨h, hh⟩ :=
          hclockEq.symm.trans hclockActual
        have hτh : τ ω ≤ h := by
          exact (taggedInverseClock_le_iff_of_active (e ω) (U ω) u h hh
            hactive.1 hactive.2).2 hclockU.le
        have hτeq : τ ω = h := by
          apply le_antisymm hτh
          by_contra hnot
          have hlt : τ ω < h := lt_of_not_ge hnot
          have hu_lt : (u : ℝ≥0∞) < taggedLampertiClock (e ω) (U ω) ⟨h, hh⟩ :=
            (taggedInverseClock_lt_iff_of_active (e ω) (U ω) u h hh
              hactive.1 hactive.2).mp hlt
          exact (ne_of_lt hu_lt) hclockU
        have hlenh : 0 < taggedFragmentLength (e ω) (U ω) h := by
          rw [taggedFragmentLength_eq_endpointWidth_of_active (e ω) (U ω) h
            hactive.1 hactive.2]
          exact sub_pos.mpr (TagBranching.cellLo_lt_cellHi_of_superlevel hactive.1 hactive.2)
        have hlenneτ : taggedFragmentLength (e ω) (U ω) (τ ω) ≠ 0 := by
          rw [hτeq]
          exact hlenh.ne'
        have halive : taggedLampertiXi (e ω) (U ω) u ≠ ⊤ := by
          simp [taggedLampertiXi, τ, hlenneτ]
        have hhistEq : xiFromPastBoundary Ξ u qB (data ω) = ξhist ω := by
          funext r
          by_cases hru : (r : ℝ≥0) = u
          · have hrEq : r = ⟨u, le_rfl⟩ := Subtype.ext hru
            subst r
            have hwidth : (((data ω).2 qB).2 : ℝ) - (((data ω).2 qB).1 : ℝ) =
                taggedFragmentLength (e ω) (U ω) h := by
              have hw := taggedFragmentLength_eq_endpointWidth_of_active
                (e ω) (U ω) h hactive.1 hactive.2
              simpa [data, oneTagPastDataMap, min_eq_right hqBh,
                TagBranching.cellLo, TagBranching.cellHi] using hw.symm
            simp [xiFromPastBoundary, xiPastBoundaryValue, ξhist,
              taggedLampertiXi, τ, hτeq, hlenh.ne', hwidth]
          · have hrlt : (r : ℝ≥0∞) < taggedLampertiClock (e ω) (U ω) ⟨h, hh⟩ := by
              have hru' : (r : ℝ≥0) < u := lt_of_le_of_ne r.property hru
              exact (ENNReal.coe_lt_coe.mpr hru').trans_le hclockU.le
            simp only [xiFromPastBoundary, ite_eq_right hru]
            change Ξ ((data ω).1, TagBranching.outsideAnchor
              (((((data ω).2 qB).1 : I) : ℝ), ((((data ω).2 qB).2 : I) : ℝ),
                (data ω).1)) (r : ℝ≥0) = ξhist ω r
            have hpath : (data ω).1 = ⇑(TagBranching.clippedPath (e ω) h) := by
              ext x
              rfl
            have htag : TagBranching.outsideAnchor
                (((((data ω).2 qB).1 : I) : ℝ), ((((data ω).2 qB).2 : I) : ℝ),
                  (data ω).1) = TagBranching.outsideAnchor
                (TagBranching.outside (e ω) (U ω) h) := by
              simp [TagBranching.outsideAnchor, data, oneTagPastDataMap,
                min_eq_right hqBh, TagBranching.outside,
                TagBranching.cellLo, TagBranching.cellHi]
            rw [htag, hpath, hΞid (TagBranching.clippedPath (e ω) h)
              (TagBranching.outsideAnchor (TagBranching.outside (e ω) (U ω) h))]
            simpa [ξhist] using taggedLampertiXi_clipped_midpoint_eq_of_cut
              (e ω) (U ω) h (r : ℝ≥0) hh hactive.2 hrlt hactive.1
        refine ⟨⟨?_, halive⟩, hτh⟩
        · rw [← hBC]
          change ξhist ω ∈ C
          exact hhistEq ▸ hhist
    · rintro ⟨⟨hBω, halive⟩, hτh⟩
      have hlenne : taggedFragmentLength (e ω) (U ω) (τ ω) ≠ 0 := by
        intro hz
        have hxi : taggedLampertiXi (e ω) (U ω) u = ⊤ := by
          simp [taggedLampertiXi, τ, hz]
        exact halive hxi
      have hlenτ : 0 < taggedFragmentLength (e ω) (U ω) (τ ω) := by
        have hnneg : 0 ≤ taggedFragmentLength (e ω) (U ω) (τ ω) := ENNReal.toReal_nonneg
        exact lt_of_le_of_ne hnneg (Ne.symm hlenne)
      have hactiveτ := active_of_taggedFragmentLength_pos (e ω) (U ω) (τ ω) hlenτ
      by_cases hτlt : τ ω < h
      · obtain ⟨qR, hqlo, hqhi⟩ := exists_rat_btwn (lt_min hτlt hactiveτ.2)
        have hq0q : 0 ≤ qR := by exact_mod_cast (hτ0 ω).trans hqlo.le
        let q : Q := ⟨qR, hq0q⟩
        have hq0 : 0 ≤ (q : ℝ) := by exact_mod_cast q.property
        have hqτ : τ ω < (q : ℝ) := hqlo
        have hqh : (q : ℝ) < h := hqhi.trans_le (min_le_left _ _)
        have hqE : (q : ℝ) < (e ω) (U ω) := hqhi.trans_le (min_le_right _ _)
        have hclock : (u : ℝ≥0∞) ≤ oneTagPastClock (q : ℝ) (data ω) := by
          have hu : (u : ℝ≥0∞) < taggedLampertiClock (e ω) (U ω) ⟨q, hq0⟩ :=
            (taggedInverseClock_lt_iff_of_active (e ω) (U ω) u (q : ℝ) hq0
              hactiveτ.1 hqE).mp hqτ
          have heq := oneTagPastClock_eq_taggedLampertiClock_of_cut
            (e ω) (U ω) h (q : ℝ) hq0 hqh.le hqE hactiveτ.1
          exact hu.le.trans_eq heq.symm
        have hclockActual : oneTagPastClock (q : ℝ) (data ω) =
            taggedLampertiClock (e ω) (U ω) ⟨(q : ℝ), hq0⟩ := by
          simpa [data, oneTagPastDataMap] using oneTagPastClock_eq_taggedLampertiClock_of_cut
            (e ω) (U ω) h (q : ℝ) hq0 hqh.le hqE hactiveτ.1
        have hclock' : (u : ℝ≥0∞) ≤ taggedLampertiClock (e ω) (U ω)
            ⟨(q : ℝ), hq0⟩ := hclock.trans_eq hclockActual
        have hactiveData : ((data ω).2 q).1 < ((data ω).2 q).2 := by
          have hact := TagBranching.cellLo_lt_cellHi_of_superlevel hactiveτ.1 hqE
          simpa [data, oneTagPastDataMap, min_eq_left hqh.le,
            TagBranching.cellLo, TagBranching.cellHi] using hact
        have hhistEq : xiFromPast Ξ u q (data ω) = ξhist ω := by
          funext r
          have hrU : (r : ℝ≥0) ≤ u := r.property
          have hrclock : (r : ℝ≥0∞) ≤ taggedLampertiClock (e ω) (U ω)
              ⟨(q : ℝ), hq0⟩ := le_trans (ENNReal.coe_le_coe.mpr hrU) hclock'
          change Ξ ((data ω).1, TagBranching.outsideAnchor
            (((((data ω).2 q).1 : I) : ℝ), ((((data ω).2 q).2 : I) : ℝ),
              (data ω).1)) (r : ℝ≥0) = ξhist ω r
          have hpath : (data ω).1 = ⇑(TagBranching.clippedPath (e ω) h) := by
            ext x
            rfl
          have htag : TagBranching.outsideAnchor
              (((((data ω).2 q).1 : I) : ℝ), ((((data ω).2 q).2 : I) : ℝ),
                (data ω).1) = TagBranching.outsideAnchor
              (TagBranching.outside (e ω) (U ω) (q : ℝ)) := by
            simp [TagBranching.outsideAnchor, data, oneTagPastDataMap,
              min_eq_left hqh.le, TagBranching.outside,
              TagBranching.cellLo, TagBranching.cellHi]
          rw [htag, hpath, hΞid (TagBranching.clippedPath (e ω) h)
            (TagBranching.outsideAnchor (TagBranching.outside (e ω) (U ω) (q : ℝ)))]
          convert taggedLampertiXi_clipped_midpoint_eq_of_level (e ω) (U ω) h
            (q : ℝ) (r : ℝ≥0) hq0 hrclock hqh hqE hactiveτ.1 using 1
        have hC : ξhist ω ∈ C := by
          have hpre : ω ∈ ξhist ⁻¹' C := hBC.symm ▸ hBω
          exact hpre
        have hhist : xiFromPast Ξ u q (data ω) ∈ C := by rw [hhistEq]; exact hC
        have hqmem : q ∈ qset := by exact hqh
        apply Or.inl
        apply Set.mem_iUnion.mpr
        refine ⟨q, ?_⟩
        apply Set.mem_iUnion.mpr
        exact ⟨hqmem, ⟨hactiveData, hclock, hhist⟩⟩
      · have hτeq : τ ω = h := le_antisymm hτh (le_of_not_gt hτlt)
        have hclock_le : (u : ℝ≥0∞) ≤ taggedLampertiClock (e ω) (U ω) ⟨h, hh⟩ := by
          exact (taggedInverseClock_le_iff_of_active (e ω) (U ω) u h hh
            hactiveτ.1 (by simpa [hτeq] using hactiveτ.2)).mp (by simpa [hτeq])
        have hclockActual : oneTagPastClock h (data ω) =
            taggedLampertiClock (e ω) (U ω) ⟨h, hh⟩ := by
          simpa [data, oneTagPastDataMap] using oneTagPastClock_eq_taggedLampertiClock_of_active
            (e ω) (U ω) h hh hactiveτ.1 (by simpa [hτeq] using hactiveτ.2)
        have hclockU_le : taggedLampertiClock (e ω) (U ω) ⟨h, hh⟩ ≤ (u : ℝ≥0∞) := by
          by_contra hnot
          have hstrict : (u : ℝ≥0∞) < taggedLampertiClock (e ω) (U ω) ⟨h, hh⟩ :=
            lt_of_not_ge hnot
          have hτstrict := (taggedInverseClock_lt_iff_of_active (e ω) (U ω) u h hh
            hactiveτ.1 (by simpa [hτeq] using hactiveτ.2)).mpr hstrict
          change τ ω < h at hτstrict
          rw [hτeq] at hτstrict
          exact (lt_irrefl h) hτstrict
        have hclockU : (u : ℝ≥0∞) = taggedLampertiClock (e ω) (U ω) ⟨h, hh⟩ :=
          le_antisymm hclock_le hclockU_le
        have hclock_eq : oneTagPastClock h (data ω) = (u : ℝ≥0∞) :=
          hclockActual.trans hclockU.symm
        have hactiveData : ((data ω).2 qB).1 < ((data ω).2 qB).2 := by
          have hact := TagBranching.cellLo_lt_cellHi_of_superlevel hactiveτ.1
            (by simpa [hτeq] using hactiveτ.2)
          have hwidth : (((data ω).2 qB).2 : ℝ) - (((data ω).2 qB).1 : ℝ) > 0 := by
            simpa [data, oneTagPastDataMap, min_eq_right hqBh,
              TagBranching.cellLo, TagBranching.cellHi] using sub_pos.mpr hact
          exact_mod_cast (sub_pos.mp hwidth)
        have hhistEq : xiFromPastBoundary Ξ u qB (data ω) = ξhist ω := by
          funext r
          by_cases hru : (r : ℝ≥0) = u
          · have hrEq : r = ⟨u, le_rfl⟩ := Subtype.ext hru
            subst r
            have hw := taggedFragmentLength_eq_endpointWidth_of_active (e ω) (U ω) h
              hactiveτ.1 (by simpa [hτeq] using hactiveτ.2)
            have hwidth : (((data ω).2 qB).2 : ℝ) - (((data ω).2 qB).1 : ℝ) =
                taggedFragmentLength (e ω) (U ω) h := by
              simpa [data, oneTagPastDataMap, min_eq_right hqBh,
                TagBranching.cellLo, TagBranching.cellHi] using hw.symm
            simp [xiFromPastBoundary, xiPastBoundaryValue, ξhist,
              taggedLampertiXi, τ, hτeq, hwidth]
          · have hrlt : (r : ℝ≥0∞) < taggedLampertiClock (e ω) (U ω) ⟨h, hh⟩ := by
              have hru' : (r : ℝ≥0) < u := lt_of_le_of_ne r.property hru
              exact (ENNReal.coe_lt_coe.mpr hru').trans_le hclockU.le
            simp only [xiFromPastBoundary, ite_eq_right hru]
            change Ξ ((data ω).1, TagBranching.outsideAnchor
              (((((data ω).2 qB).1 : I) : ℝ), ((((data ω).2 qB).2 : I) : ℝ),
                (data ω).1)) (r : ℝ≥0) = ξhist ω r
            have hpath : (data ω).1 = ⇑(TagBranching.clippedPath (e ω) h) := by
              ext x
              rfl
            have htag : TagBranching.outsideAnchor
                (((((data ω).2 qB).1 : I) : ℝ), ((((data ω).2 qB).2 : I) : ℝ),
                  (data ω).1) = TagBranching.outsideAnchor
                (TagBranching.outside (e ω) (U ω) h) := by
              simp [TagBranching.outsideAnchor, data, oneTagPastDataMap,
                min_eq_right hqBh, TagBranching.outside,
                TagBranching.cellLo, TagBranching.cellHi]
            rw [htag, hpath,
              hΞid (TagBranching.clippedPath (e ω) h)
                (TagBranching.outsideAnchor (TagBranching.outside (e ω) (U ω) h))]
            simpa [ξhist] using taggedLampertiXi_clipped_midpoint_eq_of_cut
              (e ω) (U ω) h (r : ℝ≥0) hh (by simpa [hτeq] using hactiveτ.2)
              hrlt hactiveτ.1
        have hC : ξhist ω ∈ C := by
          have hpre : ω ∈ ξhist ⁻¹' C := hBC.symm ▸ hBω
          exact hpre
        have hhist : xiFromPastBoundary Ξ u qB (data ω) ∈ C := by rw [hhistEq]; exact hC
        apply Or.inr
        exact ⟨hactiveData, hclock_eq, hhist⟩
  change MeasurableSet[MeasurableSpace.comap data inferInstance]
    (B ∩ {ω | taggedLampertiXi (e ω) (U ω) u ≠ ⊤} ∩ {ω | τ ω ≤ h})
  exact MeasurableSpace.measurableSet_comap.mpr ⟨A, hA, htarget⟩

end LISPowerLaw.Proofs.TaggedLaw

end
