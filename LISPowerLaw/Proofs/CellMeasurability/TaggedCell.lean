module

public import Mathlib
public import LISPowerLaw.Frozen.D61_excursionFragment
public import LISPowerLaw.Frozen.D62_taggedCell
public import LISPowerLaw.Proofs.ExcursionRegularity.Split

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.ExcursionRegularity
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.CellMeasurability

private theorem mem_taggedCell_iff_segment (f : C(I, ℝ)) (t v : I) (h : ℝ) :
    v ∈ taggedCell f t h ↔ Set.uIcc t v ⊆ excursionFragment f h := by
  constructor
  · intro hv
    have hpre : IsPreconnected (taggedCell f t h) := by
      change IsPreconnected (connectedComponentIn (excursionFragment f h) t)
      exact isPreconnected_connectedComponentIn
    have hord : (taggedCell f t h).OrdConnected := isPreconnected_iff_ordConnected.mp hpre
    have htF : t ∈ excursionFragment f h := by
      have : (connectedComponentIn (excursionFragment f h) t).Nonempty := ⟨v, hv⟩
      exact connectedComponentIn_nonempty_iff.mp this
    have ht : t ∈ taggedCell f t h := by
      change t ∈ connectedComponentIn (excursionFragment f h) t
      exact mem_connectedComponentIn htF
    exact (hord.uIcc_subset ht hv).trans (connectedComponentIn_subset _ _)
  · intro hsub
    have hpre : Set.uIcc t v ⊆ excursionFragment f h := hsub
    have hconn : IsPreconnected (Set.uIcc t v) := isPreconnected_uIcc
    have htF : t ∈ excursionFragment f h := hsub Set.left_mem_uIcc
    have hvComp : v ∈ connectedComponentIn (excursionFragment f h) t := by
      apply hconn.subset_connectedComponentIn (x := t) (F := excursionFragment f h)
      · exact Set.left_mem_uIcc
      · exact hsub
      · exact Set.right_mem_uIcc
    change v ∈ connectedComponentIn (excursionFragment f h) t
    exact hvComp

private noncomputable def unitSegmentParam (t v : I) : C(I, I) :=
  affineIntervalParam (min t v) (max t v)

private theorem continuous_unitSegmentParam :
    Continuous (fun p : I × I => unitSegmentParam p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (I × I) × I =>
    affineIntervalParam (min p.1.1 p.1.2) (max p.1.1 p.1.2) p.2)
  apply Continuous.subtype_mk
  fun_prop

private noncomputable def pathOnUnitSegment (z : C(I, ℝ) × I × I) : C(I, ℝ) :=
  z.1.comp (unitSegmentParam z.2.1 z.2.2)

private theorem continuous_pathOnUnitSegment :
    Continuous pathOnUnitSegment := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hparam : Continuous fun z : (C(I, ℝ) × I × I) × I =>
      unitSegmentParam z.1.2.1 z.1.2.2 z.2 := by
    have hp : Continuous fun z : (C(I, ℝ) × I × I) × I =>
        (z.1.2.1, z.1.2.2) := by fun_prop
    exact continuous_eval.comp ((continuous_unitSegmentParam.comp hp).prodMk continuous_snd)
  exact continuous_eval.comp
    ((continuous_fst.comp continuous_fst).prodMk hparam)

private theorem measurable_unitSegmentFirstArgmin :
    Measurable fun z : C(I, ℝ) × I × I =>
      affineIntervalFirstArgmin z.1 (min z.2.1 z.2.2) (max z.2.1 z.2.2) := by
  let u : C(I, ℝ) × I × I → C(I, I) := fun z => unitSegmentParam z.2.1 z.2.2
  let φ : C(I, ℝ) × I × I → C(I, ℝ) := pathOnUnitSegment
  have hu : Continuous u := by
    have hp : Continuous fun z : C(I, ℝ) × I × I => (z.2.1, z.2.2) := by fun_prop
    exact continuous_unitSegmentParam.comp hp
  have hφ : Continuous φ := continuous_pathOnUnitSegment
  have hm : Measurable fun z : C(I, ℝ) × I × I =>
      LISPowerLaw.firstArgmin (φ z) :=
    LISPowerLaw.Brownian.measurable_firstArgmin.comp hφ.measurable
  have hmeval : Measurable fun z : C(I, ℝ) × I × I =>
      u z (LISPowerLaw.firstArgmin (φ z)) :=
    continuous_eval.measurable.comp (hu.measurable.prodMk hm)
  change Measurable fun z : C(I, ℝ) × I × I =>
    u z (LISPowerLaw.firstArgmin (φ z))
  exact hmeval

private theorem unitSegment_param_range (t v : I) :
    Set.range (unitSegmentParam t v) = Set.uIcc t v := by
  let a := min t v
  let b := max t v
  have hab : a ≤ b := min_le_max
  have hIcc : Set.uIcc t v = Set.Icc a b := by
    rcases le_total t v with htv | hvt
    · rw [Set.uIcc_of_le htv]
      simp [a, b, min_eq_left htv, max_eq_right htv]
    · rw [Set.uIcc_comm, Set.uIcc_of_le hvt]
      simp [a, b, min_eq_right hvt, max_eq_left hvt]
  rw [unitSegmentParam, hIcc]
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    have hs := affineIntervalParam_bounds a b s hab
    simpa only [Set.mem_Icc] using hs
  · intro hx
    have hax : (a : ℝ) ≤ (x : ℝ) := hx.1
    have hxb : (x : ℝ) ≤ (b : ℝ) := hx.2
    by_cases hab' : (a : ℝ) < (b : ℝ)
    · obtain ⟨s, hs⟩ :=
        LISPowerLaw.Proofs.ExcursionRegularity.exists_affineIntervalParam_eq a b x hab' hax hxb
      exact ⟨s, hs⟩
    · have habEq : a = b := Subtype.ext (le_antisymm (by exact_mod_cast hab) (not_lt.mp hab'))
      subst b
      have hxb' : (x : ℝ) ≤ (a : ℝ) := by simpa [habEq] using hxb
      have hxEq : x = a := Subtype.ext (le_antisymm hxb' hax)
      subst x
      refine ⟨0, ?_⟩
      apply Subtype.ext
      simp [affineIntervalParam, a]

private theorem segment_subset_Ioo_iff (t v : I) :
    Set.uIcc t v ⊆ Set.Ioo (0 : I) 1 ↔
      t ∈ Set.Ioo (0 : I) 1 ∧ v ∈ Set.Ioo (0 : I) 1 := by
  constructor
  · intro h
    exact ⟨h Set.left_mem_uIcc, h Set.right_mem_uIcc⟩
  · rintro ⟨ht, hv⟩ x hx
    rcases le_total t v with htv | hvt
    · have hx' : t ≤ x ∧ x ≤ v := by
        simpa only [Set.uIcc_of_le htv, Set.mem_Icc] using hx
      exact ⟨lt_of_lt_of_le ht.1 hx'.1, lt_of_le_of_lt hx'.2 hv.2⟩
    · have hx' : v ≤ x ∧ x ≤ t := by
        have hxcomm : x ∈ Set.uIcc v t := by simpa only [Set.uIcc_comm] using hx
        simpa only [Set.uIcc_of_le hvt, Set.mem_Icc] using hxcomm
      exact ⟨lt_of_lt_of_le hv.1 hx'.1, lt_of_le_of_lt hx'.2 ht.2⟩

private theorem segment_above_iff_minSelector (f : C(I, ℝ)) (t v : I) (h : ℝ) :
    (∀ x ∈ Set.uIcc t v, h < f x) ↔
      h < f (affineIntervalFirstArgmin f (min t v) (max t v)) := by
  let a := min t v
  let b := max t v
  let u := unitSegmentParam t v
  let m := LISPowerLaw.firstArgmin (f.comp u)
  have hmin := LISPowerLaw.Proofs.ExcursionRegularity.firstArgmin_is_minimum (f.comp u)
  constructor
  · intro hall
    have hmrange : u m ∈ Set.uIcc t v := by
      rw [← unitSegment_param_range t v]
      exact ⟨m, rfl⟩
    exact hall (u m) hmrange
  · intro hm x hx
    obtain ⟨s, hs⟩ := (unitSegment_param_range t v).symm.subset hx
    have hms := hmin s
    change h < f (u m) at hm
    have hle : f (u m) ≤ f x := by
      calc
        f (u m) ≤ f (u s) := hms
        _ = f x := congrArg f hs
    exact lt_of_lt_of_le hm hle

private theorem taggedCell_mem_iff_minSelector (f : C(I, ℝ)) (t v : I) (h : ℝ) :
    v ∈ taggedCell f t h ↔
      t ∈ Set.Ioo (0 : I) 1 ∧ v ∈ Set.Ioo (0 : I) 1 ∧
        h < f (affineIntervalFirstArgmin f (min t v) (max t v)) := by
  rw [mem_taggedCell_iff_segment, excursionFragment]
  constructor
  · intro hsub
    have hIoo : Set.uIcc t v ⊆ Set.Ioo (0 : I) 1 := fun x hx => (hsub hx).1
    have hval : ∀ x ∈ Set.uIcc t v, h < f x := fun x hx => (hsub hx).2
    have hends := (segment_subset_Ioo_iff t v).mp hIoo
    have hmin := (segment_above_iff_minSelector f t v h).mp hval
    exact ⟨hends.1, hends.2, hmin⟩
  · rintro ⟨ht, hv, hh⟩ x hx
    have hIoo : Set.uIcc t v ⊆ Set.Ioo (0 : I) 1 :=
      (segment_subset_Ioo_iff t v).mpr ⟨ht, hv⟩
    have hval : ∀ y ∈ Set.uIcc t v, h < f y :=
      (segment_above_iff_minSelector f t v h).mpr hh
    have hxIoo := hIoo hx
    have hxval := hval x hx
    exact ⟨hxIoo, hxval⟩

private theorem taggedCellEvent_eq :
    {z : C(I, ℝ) × I × ℝ × I |
      z.2.2.2 ∈ taggedCell z.1 z.2.1 z.2.2.1} =
      {z | z.2.1 ∈ Set.Ioo (0 : I) 1 ∧ z.2.2.2 ∈ Set.Ioo (0 : I) 1 ∧
        z.2.2.1 < z.1 (affineIntervalFirstArgmin z.1
          (min z.2.1 z.2.2.2) (max z.2.1 z.2.2.2))} := by
  ext z
  exact taggedCell_mem_iff_minSelector z.1 z.2.1 z.2.2.2 z.2.2.1

private theorem measurable_cellSelector :
    Measurable fun z : C(I, ℝ) × I × ℝ × I =>
      affineIntervalFirstArgmin z.1 (min z.2.1 z.2.2.2) (max z.2.1 z.2.2.2) := by
  let base : C(I, ℝ) × I × ℝ × I → C(I, ℝ) × I × I :=
    fun z => Prod.mk z.1 (Prod.mk z.2.1 z.2.2.2)
  have hbase : Measurable base := by fun_prop
  have hsel := measurable_unitSegmentFirstArgmin.comp hbase
  simpa only [base, Function.comp_def] using hsel

private theorem measurable_cellMinValue :
    Measurable fun z : C(I, ℝ) × I × ℝ × I =>
      z.1 (affineIntervalFirstArgmin z.1 (min z.2.1 z.2.2.2) (max z.2.1 z.2.2.2)) := by
  exact continuous_eval.measurable.comp (measurable_fst.prodMk measurable_cellSelector)

theorem measurableSet_mem_taggedCell :
    MeasurableSet {z : C(I, ℝ) × I × ℝ × I |
      z.2.2.2 ∈ taggedCell z.1 z.2.1 z.2.2.1} := by
  have hsel := measurable_cellSelector
  have heval := measurable_cellMinValue
  have hz1 : Measurable fun z : C(I, ℝ) × I × ℝ × I => z.2 := measurable_snd
  have hz2 : Measurable fun z : C(I, ℝ) × I × ℝ × I => z.2.2 := measurable_snd.comp hz1
  have hz3 : Measurable fun z : C(I, ℝ) × I × ℝ × I => z.2.2.2 := measurable_snd.comp hz2
  have hseg : MeasurableSet {z : C(I, ℝ) × I × ℝ × I |
      z.2.2.2 ∈ Set.Ioo (0 : I) 1} :=
    measurableSet_preimage hz3 measurableSet_Ioo
  have hheight : MeasurableSet {z : C(I, ℝ) × I × ℝ × I |
      z.2.2.1 < z.1 (affineIntervalFirstArgmin z.1
        (min z.2.1 z.2.2.2) (max z.2.1 z.2.2.2))} :=
    measurableSet_lt (measurable_fst.comp hz2) heval
  rw [taggedCellEvent_eq]
  have ht : MeasurableSet {z : C(I, ℝ) × I × ℝ × I | z.2.1 ∈ Set.Ioo (0 : I) 1} := by
    exact measurableSet_preimage (measurable_fst.comp measurable_snd) isOpen_Ioo.measurableSet
  exact ht.inter (hseg.inter hheight)

end LISPowerLaw.Proofs.CellMeasurability

end
