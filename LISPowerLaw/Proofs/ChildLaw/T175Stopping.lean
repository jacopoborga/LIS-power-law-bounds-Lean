module

public import Mathlib
public import LISPowerLaw.Proofs.ChildLaw.T175Core

@[expose] public section

namespace LISPowerLaw.Proofs.ChildLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- A uniform unit-interval tag is almost surely strictly interior. -/
theorem ae_hasLaw_unitInterval_interior {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (U : Ω → I)
    (hU : HasLaw U (volume : Measure I) P) :
    ∀ᵐ ω ∂P, U ω ∈ Set.Ioo (0 : I) 1 := by
  have hzero : P {ω | U ω = 0} = 0 := by
    have hmap := congrArg (fun μ : Measure I => μ ({0} : Set I)) hU.map_eq
    rw [Measure.map_apply_of_aemeasurable hU.aemeasurable (measurableSet_singleton 0)] at hmap
    rw [measure_singleton] at hmap
    simpa only [Set.preimage, Set.mem_singleton_iff] using hmap
  have hone : P {ω | U ω = 1} = 0 := by
    have hmap := congrArg (fun μ : Measure I => μ ({1} : Set I)) hU.map_eq
    rw [Measure.map_apply_of_aemeasurable hU.aemeasurable (measurableSet_singleton 1)] at hmap
    rw [measure_singleton] at hmap
    simpa only [Set.preimage, Set.mem_singleton_iff] using hmap
  apply ae_iff.mpr
  apply measure_mono_null (s := {ω | ¬ U ω ∈ Set.Ioo (0 : I) 1})
    (t := {ω | U ω = 0} ∪ {ω | U ω = 1})
  · intro ω hω
    change ¬ (0 < U ω ∧ U ω < 1) at hω
    rcases not_and_or.mp hω with hlo | hhi
    · change U ω = 0 ∨ U ω = 1
      exact Or.inl (le_antisymm (not_lt.mp hlo) (U ω).property.1)
    · change U ω = 0 ∨ U ω = 1
      exact Or.inr (le_antisymm (U ω).property.2 (not_lt.mp hhi))
  · rw [measure_union_null hzero hone]

/-- A finite collection of uniform unit-interval tags is almost surely all interior. -/
theorem ae_finTags_interior_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (U : Fin k → Ω → I)
    (hU : ∀ i, HasLaw (fun ω => U i ω) (volume : Measure I) P) :
    ∀ᵐ ω ∂P, ∀ i, U i ω ∈ Set.Ioo (0 : I) 1 := by
  apply ae_all_iff.mpr
  intro i
  exact ae_hasLaw_unitInterval_interior (fun ω => U i ω) (hU i)

/-- For two tags in the excursion fragment, membership in one another's tagged cell is
equivalent to equality of the cell endpoints. This is the deterministic bridge from cell
membership to the endpoint observations recorded by `branchingPast`. -/
theorem taggedCell_mem_iff_endpointPair_eq (f : C(I, ℝ)) {u v : I} {r : ℝ}
    (hu : u ∈ excursionFragment f r) (hv : v ∈ excursionFragment f r) :
    v ∈ taggedCell f u r ↔
      (sInf (taggedCell f u r), sSup (taggedCell f u r)) =
        (sInf (taggedCell f v r), sSup (taggedCell f v r)) := by
  have huCell : u ∈ taggedCell f u r := by
    change u ∈ connectedComponentIn (excursionFragment f r) u
    exact mem_connectedComponentIn hu
  have hvCell : v ∈ taggedCell f v r := by
    change v ∈ connectedComponentIn (excursionFragment f r) v
    exact mem_connectedComponentIn hv
  constructor
  · intro hvInU
    have hcells : taggedCell f v r = taggedCell f u r :=
      FragmentCells.taggedCell_eq_of_mem hvInU
    exact Prod.ext (congrArg sInf hcells).symm (congrArg sSup hcells).symm
  · intro hpairs
    have hInf : sInf (taggedCell f u r) = sInf (taggedCell f v r) :=
      congrArg Prod.fst hpairs
    have hSup : sSup (taggedCell f u r) = sSup (taggedCell f v r) :=
      congrArg Prod.snd hpairs
    have hcells : taggedCell f u r = taggedCell f v r := by
      rw [childLaw_taggedCell_eq_Ioo_endpoints f u r ⟨u, huCell⟩,
        childLaw_taggedCell_eq_Ioo_endpoints f v r ⟨v, hvCell⟩, hInf, hSup]
    rw [hcells]
    exact hvCell
/-- A tagged cell is nonempty exactly when its recorded lower endpoint is strictly below its
upper endpoint; empty cells have the reversed extremal endpoint pair. -/
theorem taggedCell_nonempty_iff_endpointOrder (f : C(I, ℝ)) (t : I) (h : ℝ) :
    (taggedCell f t h).Nonempty ↔ sInf (taggedCell f t h) < sSup (taggedCell f t h) := by
  constructor
  · rintro ⟨x, hx⟩
    have hcell := childLaw_taggedCell_eq_Ioo_endpoints f t h ⟨x, hx⟩
    rw [hcell] at hx
    exact hx.1.trans hx.2
  · intro hlt
    by_contra hne
    have hempty : taggedCell f t h = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp [hempty] at hlt

/-- Equality of two endpoint observations at one rational probe is measurable in `branchingPast`.
-/
theorem branchingPast_endpointObservations_eq_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (h : Set.Ici (0 : ℝ)) (i j : Fin k)
    (q : Set.Ici (0 : ℚ)) :
    MeasurableSet[branchingPast e s U h]
      {ω | (branchingPastState e s U h ω).2.2 i q =
        (branchingPastState e s U h ω).2.2 j q} := by
  have hi := branchingPast_cellEndpointObservation_measurable e s U h i q
  have hj := branchingPast_cellEndpointObservation_measurable e s U h j q
  exact measurableSet_eq_fun hi hj

/-- Nonemptiness of a probed tagged cell is measurable from its ordered endpoint pair. -/
theorem branchingPast_endpointObservation_nonempty_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (h : Set.Ici (0 : ℝ)) (i : Fin k)
    (q : Set.Ici (0 : ℚ)) :
    MeasurableSet[branchingPast e s U h]
      {ω | (sInf (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (h : ℝ))) : I) <
        sSup (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (h : ℝ)))} := by
  let O : Ω → I × I := fun ω => (branchingPastState e s U h ω).2.2 i q
  have hobs : Measurable[branchingPast e s U h] O := by
    simpa [O] using branchingPast_cellEndpointObservation_measurable e s U h i q
  have hlow := measurable_fst.comp hobs
  have hhigh := measurable_snd.comp hobs
  change MeasurableSet[branchingPast e s U h] {ω | (O ω).1 < (O ω).2}
  exact measurableSet_lt hlow hhigh

/-- An exact finite count of measurable membership events is measurable. -/
theorem measurableSet_ncard_membership_eq {Ω : Type*} {m : MeasurableSpace Ω}
    {n : ℕ} (A : Fin n → Set Ω) (hA : ∀ i, MeasurableSet[m] (A i)) (k : ℕ) :
    MeasurableSet[m] {ω | Set.ncard {i : Fin n | ω ∈ A i} = k} := by
  classical
  let selected (ω : Ω) : Finset (Fin n) := Finset.univ.filter fun i => ω ∈ A i
  let pattern (S : Finset (Fin n)) : Set Ω :=
    {ω | (∀ i ∈ S, ω ∈ A i) ∧ ∀ i ∉ S, ω ∉ A i}
  have hcard (ω : Ω) : Set.ncard {i : Fin n | ω ∈ A i} = (selected ω).card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext i
    simp [selected]
  have hpattern (S : Finset (Fin n)) : MeasurableSet (pattern S) := by
    have hrepr : pattern S = (⋂ i ∈ S, A i) ∩ (⋂ i ∈ Sᶜ, (A i)ᶜ) := by
      ext ω
      simp [pattern]
    rw [hrepr]
    exact S.measurableSet_biInter (fun i hi => hA i) |>.inter
      (Sᶜ.measurableSet_biInter fun i hi => (hA i).compl)
  let patterns : Finset (Finset (Fin n)) := Finset.univ.filter fun S => S.card = k
  have heq : {ω | Set.ncard {i : Fin n | ω ∈ A i} = k} = ⋃ S ∈ patterns, pattern S := by
    ext ω
    constructor
    · intro hω
      have hω' : (selected ω).card = k := by simpa [hcard ω] using hω
      refine Set.mem_iUnion.mpr ⟨selected ω, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
      · simp [patterns, hω']
      · simp only [pattern, Set.mem_ofPred_eq]
        constructor
        · intro i hi
          exact (Finset.mem_filter.mp hi).2
        · intro i hi
          simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hi
    · intro hω
      rcases Set.mem_iUnion.mp hω with ⟨S, hω⟩
      rcases Set.mem_iUnion.mp hω with ⟨hScard, hωS⟩
      have hselected : selected ω = S := by
        ext i
        constructor
        · intro hi
          by_contra hnot
          have hS := hωS.2 i hnot
          exact hS ((Finset.mem_filter.mp hi).2)
        · intro hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hωS.1 i hi⟩
      change Set.ncard {i : Fin n | ω ∈ A i} = k
      rw [hcard ω, hselected]
      exact (Finset.mem_filter.mp hScard).2
  rw [heq]
  exact patterns.measurableSet_biUnion fun S hS => hpattern S

/-- A same-cell relation at a nonnegative height can be witnessed by one rational probe no
higher than the cutoff. For two tags already in the fragment, this gives a countable endpoint
description of membership at a real split height. -/
theorem taggedCell_mem_iff_exists_rational_endpointProbe (f : C(I, ℝ))
    {u v : I} {h b : ℝ} (hh0 : 0 ≤ h) (hhb : h ≤ b)
    :
    v ∈ taggedCell f u h ↔
      ∃ q : Set.Ici (0 : ℚ), h ≤ min ((q : ℚ) : ℝ) b ∧
        (sInf (taggedCell f u (min ((q : ℚ) : ℝ) b)),
          sSup (taggedCell f u (min ((q : ℚ) : ℝ) b))) =
        (sInf (taggedCell f v (min ((q : ℚ) : ℝ) b)),
          sSup (taggedCell f v (min ((q : ℚ) : ℝ) b))) ∧
        (taggedCell f u (min ((q : ℚ) : ℝ) b)).Nonempty ∧
        (taggedCell f v (min ((q : ℚ) : ℝ) b)).Nonempty := by
  constructor
  · intro hvAtH
    have hu : u ∈ excursionFragment f h :=
      connectedComponentIn_nonempty_iff.mp ⟨v, hvAtH⟩
    have hv : v ∈ excursionFragment f h :=
      connectedComponentIn_subset _ _ hvAtH
    by_cases hEq : h = b
    · obtain ⟨q, hq⟩ := exists_rat_gt b
      have hq0Real : (0 : ℝ) ≤ (q : ℚ) := by
        exact le_trans (by simpa [hEq] using hh0) hq.le
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast hq0Real
      let q' : Set.Ici (0 : ℚ) := ⟨q, hq0⟩
      have hr : min ((q' : ℚ) : ℝ) b = h := by
        simp [q', hEq, min_eq_right (le_of_lt hq)]
      have hcells : taggedCell f v h = taggedCell f u h :=
        FragmentCells.taggedCell_eq_of_mem hvAtH
      have hpairs :
          (sInf (taggedCell f u (min ((q' : ℚ) : ℝ) b)),
            sSup (taggedCell f u (min ((q' : ℚ) : ℝ) b))) =
          (sInf (taggedCell f v (min ((q' : ℚ) : ℝ) b)),
            sSup (taggedCell f v (min ((q' : ℚ) : ℝ) b))) := by
        rw [hr]
        exact Prod.ext (congrArg sInf hcells).symm (congrArg sSup hcells).symm
      refine ⟨q', ?_, ?_, ?_, ?_⟩
      · simp [hr]
      · exact hpairs
      · simpa [hr] using ⟨u, by
          change u ∈ connectedComponentIn (excursionFragment f h) u
          exact mem_connectedComponentIn hu⟩
      · simpa [hr] using ⟨v, by
          change v ∈ connectedComponentIn (excursionFragment f h) v
          exact mem_connectedComponentIn hv⟩
    · have hhb' : h < b := lt_of_le_of_ne hhb hEq
      have huCell : u ∈ taggedCell f u h := by
        change u ∈ connectedComponentIn (excursionFragment f h) u
        exact mem_connectedComponentIn hu
      have hsegment : Set.uIcc u v ⊆ taggedCell f u h :=
        (FragmentCells.ordConnected_taggedCell f u h).uIcc_subset huCell hvAtH
      have hsegmentFrag : Set.uIcc u v ⊆ excursionFragment f h :=
        fun x hx => connectedComponentIn_subset _ _ (hsegment hx)
      obtain ⟨x, hx, hxmin⟩ := isCompact_uIcc.exists_isMinOn
        ⟨u, Set.left_mem_uIcc⟩ f.continuous.continuousOn
      have hxfrag := hsegmentFrag hx
      have hminpos : h < f x := hxfrag.2
      obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn (lt_min hhb' hminpos)
      have hq0Real : (0 : ℝ) < (q : ℚ) := lt_of_le_of_lt hh0 hqlo
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast hq0Real.le
      let q' : Set.Ici (0 : ℚ) := ⟨q, hq0⟩
      have hqle : ((q' : ℚ) : ℝ) ≤ b := by
        exact le_of_lt (lt_of_lt_of_le hqhi (min_le_left b (f x)))
      have hr : min ((q' : ℚ) : ℝ) b = (q' : ℚ) := min_eq_left hqle
      have hsegmentProbe : Set.uIcc u v ⊆ excursionFragment f (q' : ℚ) := by
        intro y hy
        have hyfrag := hsegmentFrag hy
        refine ⟨hyfrag.1, ?_⟩
        have hxy : f x ≤ f y := (isMinOn_iff.mp hxmin) y hy
        exact lt_of_lt_of_le (lt_of_lt_of_le hqhi (min_le_right b (f x))) hxy
      have hvAtQ : v ∈ taggedCell f u (q' : ℚ) :=
        isPreconnected_uIcc.subset_connectedComponentIn Set.left_mem_uIcc
          hsegmentProbe Set.right_mem_uIcc
      have hcells : taggedCell f v (q' : ℚ) = taggedCell f u (q' : ℚ) :=
        FragmentCells.taggedCell_eq_of_mem hvAtQ
      have hhq : h ≤ min ((q' : ℚ) : ℝ) b := by
        rw [hr]
        exact hqlo.le
      have hpairs :
          (sInf (taggedCell f u (min ((q' : ℚ) : ℝ) b)),
            sSup (taggedCell f u (min ((q' : ℚ) : ℝ) b))) =
          (sInf (taggedCell f v (min ((q' : ℚ) : ℝ) b)),
            sSup (taggedCell f v (min ((q' : ℚ) : ℝ) b))) := by
        rw [hr]
        exact Prod.ext (congrArg sInf hcells).symm (congrArg sSup hcells).symm
      refine ⟨q', hhq, hpairs, ?_, ?_⟩
      · simpa [hr] using ⟨u, by
          change u ∈ connectedComponentIn (excursionFragment f (q' : ℚ)) u
          exact mem_connectedComponentIn (hsegmentProbe Set.left_mem_uIcc)⟩
      · simpa [hr] using ⟨v, by
          change v ∈ connectedComponentIn (excursionFragment f (q' : ℚ)) v
          exact mem_connectedComponentIn (hsegmentProbe Set.right_mem_uIcc)⟩
  · rintro ⟨q, hhq, hpairs, huq, hvq⟩
    have hInf : sInf (taggedCell f u (min ((q : ℚ) : ℝ) b)) =
        sInf (taggedCell f v (min ((q : ℚ) : ℝ) b)) := congrArg Prod.fst hpairs
    have hSup : sSup (taggedCell f u (min ((q : ℚ) : ℝ) b)) =
        sSup (taggedCell f v (min ((q : ℚ) : ℝ) b)) := congrArg Prod.snd hpairs
    have hcells : taggedCell f u (min ((q : ℚ) : ℝ) b) =
        taggedCell f v (min ((q : ℚ) : ℝ) b) := by
      rw [childLaw_taggedCell_eq_Ioo_endpoints f u _ huq,
        childLaw_taggedCell_eq_Ioo_endpoints f v _ hvq, hInf, hSup]
    have hvAtProbe : v ∈ taggedCell f u (min ((q : ℚ) : ℝ) b) := by
      rw [hcells]
      obtain ⟨x, hx⟩ := hvq
      exact FragmentCells.taggedCell_eq_of_mem (show v ∈ taggedCell f v _ from by
        change v ∈ connectedComponentIn (excursionFragment f _) v
        exact mem_connectedComponentIn
          (connectedComponentIn_nonempty_iff.mp ⟨x, hx⟩)) |>.symm ▸
            (mem_connectedComponentIn
              (connectedComponentIn_nonempty_iff.mp ⟨x, hx⟩))
    have hle : h ≤ min ((q : ℚ) : ℝ) b := hhq
    exact connectedComponentIn_mono u (by
      intro x hx
      exact ⟨hx.1, lt_of_le_of_lt hle hx.2⟩) hvAtProbe
/-- The observable candidate event at a fixed rational-interval minimum and tag. -/
noncomputable def branchingPastCandidateEvent {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (j : ℕ) (i : Fin k) : Set Ω :=
  {ω | (branchingPastState e s U b ω).2.1 j Sign.plus ∧
    (0 : EReal) < ratIntervalMinimumValue j
      ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ ∧
    ratIntervalMinimumValue j
      ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ ≤ (b : ℝ) ∧
    ((δ : ℝ) : EReal) +
        (⨆ q : Set.Ici (0 : ℚ),
          if ratIntervalMinimumValue j
              ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ <
                (((q : ℚ) : ℝ) : EReal) then
            (taggedFragmentLength (e ω) (U i ω)
              (min ((q : ℚ) : ℝ) (b : ℝ)) : EReal)
          else 0) ≤
      (⨅ q : Set.Ici (0 : ℚ),
        if (((q : ℚ) : ℝ) : EReal) < ratIntervalMinimumValue j
            ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ then
          (taggedFragmentLength (e ω) (U i ω)
            (min ((q : ℚ) : ℝ) (b : ℝ)) : EReal)
        else 1) ∧
    ((δ : ℝ) : EReal) ≤
      (⨆ q : Set.Ici (0 : ℚ),
        if ratIntervalMinimumValue j
            ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ <
              (((q : ℚ) : ℝ) : EReal) then
          (taggedFragmentLength (e ω) (U i ω)
            (min ((q : ℚ) : ℝ) (b : ℝ)) : EReal)
        else 0) ∧
    ((1 / 2 : ℝ) : EReal) <
      (⨆ q : Set.Ici (0 : ℚ),
        if ratIntervalMinimumValue j
            ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ <
              (((q : ℚ) : ℝ) : EReal) then
          (taggedFragmentLength (e ω) (U i ω)
            (min ((q : ℚ) : ℝ) (b : ℝ)) : EReal)
        else 0)}

/-- The fixed-index candidate event is measurable in the signed excursion past. -/
theorem branchingPastCandidateEvent_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (j : ℕ) (i : Fin k) :
    MeasurableSet[branchingPast e s U b] (branchingPastCandidateEvent e s U b δ j i) := by
  classical
  let H : Ω → EReal := fun ω => ratIntervalMinimumValue j
    ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩
  let L : Ω → EReal := fun ω =>
    ⨅ q : Set.Ici (0 : ℚ),
      if (((q : ℚ) : ℝ) : EReal) < H ω then
        (taggedFragmentLength (e ω) (U i ω)
          (min ((q : ℚ) : ℝ) (b : ℝ)) : EReal)
      else 1
  let R : Ω → EReal := fun ω =>
    ⨆ q : Set.Ici (0 : ℚ),
      if H ω < (((q : ℚ) : ℝ) : EReal) then
        (taggedFragmentLength (e ω) (U i ω)
          (min ((q : ℚ) : ℝ) (b : ℝ)) : EReal)
      else 0
  have hH : Measurable[branchingPast e s U b] H := by
    simpa [H] using branchingPast_ratIntervalInfimum_measurable e s U b j
  have hL : Measurable[branchingPast e s U b] L := by
    simpa [L, H] using branchingPast_leftLengthObservable_measurable e s U b j i
  have hR : Measurable[branchingPast e s U b] R := by
    simpa [R, H] using branchingPast_rightLengthObservable_measurable e s U b j i
  have hsign : MeasurableSet[branchingPast e s U b]
      {ω | (branchingPastState e s U b ω).2.1 j Sign.plus} :=
    branchingPast_minSignObservation_event_measurable e s U b j Sign.plus
  have hpos : MeasurableSet[branchingPast e s U b] {ω | (0 : EReal) < H ω} :=
    measurableSet_lt measurable_const hH
  have hcut : MeasurableSet[branchingPast e s U b] {ω | H ω ≤ (b : ℝ)} :=
    measurableSet_le hH measurable_const
  have hsum : Measurable[branchingPast e s U b] (fun ω => (δ : ℝ) + R ω) :=
    measurable_const.add hR
  have hgap : MeasurableSet[branchingPast e s U b]
      {ω | (δ : ℝ) + R ω ≤ L ω} := measurableSet_le hsum hL
  have hdelta : MeasurableSet[branchingPast e s U b]
      {ω | (δ : ℝ) ≤ R ω} := measurableSet_le measurable_const hR
  have hhalf : MeasurableSet[branchingPast e s U b]
      {ω | ((1 / 2 : ℝ) : EReal) < R ω} := measurableSet_lt measurable_const hR
  change MeasurableSet[branchingPast e s U b]
    ({ω | (branchingPastState e s U b ω).2.1 j Sign.plus} ∩
      ({ω | (0 : EReal) < H ω} ∩
        ({ω | H ω ≤ (b : ℝ)} ∩
          ({ω | (δ : ℝ) + R ω ≤ L ω} ∩
            ({ω | (δ : ℝ) ≤ R ω} ∩ {ω | ((1 / 2 : ℝ) : EReal) < R ω})))))
  exact hsign.inter (hpos.inter (hcut.inter (hgap.inter (hdelta.inter hhalf))))

/-- A candidate is first when no smaller rational-interval minimum is also a qualifying
candidate for the distinguished tag. -/
noncomputable def branchingPastFirstCandidateEvent {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (i : Fin k) (r : ℕ) : Set Ω :=
  {ω | ω ∈ branchingPastCandidateEvent e s U b δ r i ∧
    ∀ j : ℕ,
      ratIntervalMinimumValue j
          ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ <
        ratIntervalMinimumValue r
          ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ →
      ω ∉ branchingPastCandidateEvent e s U b δ j i}

/-- The first-candidate event is measurable in the signed excursion past. -/
theorem branchingPastFirstCandidateEvent_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (i : Fin k) (r : ℕ) :
    MeasurableSet[branchingPast e s U b]
      (branchingPastFirstCandidateEvent e s U b δ i r) := by
  let H (j : ℕ) : Ω → EReal := fun ω => ratIntervalMinimumValue j
    ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩
  have hH (j : ℕ) : Measurable[branchingPast e s U b] (H j) := by
    simpa [H] using branchingPast_ratIntervalInfimum_measurable e s U b j
  have hnotlower (j : ℕ) : MeasurableSet[branchingPast e s U b]
      {ω | H j ω < H r ω →
        ω ∉ branchingPastCandidateEvent e s U b δ j i} := by
    have hlt : MeasurableSet[branchingPast e s U b] {ω | H j ω < H r ω} :=
      measurableSet_lt (hH j) (hH r)
    have hnot : MeasurableSet[branchingPast e s U b]
        {ω | ω ∉ branchingPastCandidateEvent e s U b δ j i} :=
      (branchingPastCandidateEvent_measurable e s U b δ j i).compl
    rw [show {ω | H j ω < H r ω →
        ω ∉ branchingPastCandidateEvent e s U b δ j i} =
      {ω | H j ω < H r ω}ᶜ ∪
        {ω | ω ∉ branchingPastCandidateEvent e s U b δ j i} by
      ext ω
      by_cases hlt' : H j ω < H r ω
      · simp [hlt']
      · simp [hlt']]
    exact hlt.compl.union hnot
  have hall : MeasurableSet[branchingPast e s U b]
      {ω | ∀ j : ℕ, H j ω < H r ω →
        ω ∉ branchingPastCandidateEvent e s U b δ j i} := by
    rw [show {ω | ∀ j : ℕ, H j ω < H r ω →
        ω ∉ branchingPastCandidateEvent e s U b δ j i} =
      ⋂ j : ℕ, {ω | H j ω < H r ω →
        ω ∉ branchingPastCandidateEvent e s U b δ j i} by
      ext ω
      simp]
    exact MeasurableSet.iInter hnotlower
  change MeasurableSet[branchingPast e s U b]
    (branchingPastCandidateEvent e s U b δ r i ∩
      {ω | ∀ j : ℕ, H j ω < H r ω →
        ω ∉ branchingPastCandidateEvent e s U b δ j i})
  exact (branchingPastCandidateEvent_measurable e s U b δ r i).inter hall

/-- Once a rational-interval minimum is a qualifying split candidate, membership of another
tag in its cell is measurable from the endpoint observations at rational probes. -/
theorem branchingPastCandidateSameCell_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (r : ℕ) (i j : Fin k) :
    MeasurableSet[branchingPast e s U b]
      {ω | ω ∈ branchingPastCandidateEvent e s U b δ r i ∧
        U j ω ∈ taggedCell (e ω) (U i ω)
          (ratIntervalMinimumValue r
            ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩).toReal} := by
  classical
  let H : Ω → EReal := fun ω => ratIntervalMinimumValue r
    ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩
  have hH : Measurable[branchingPast e s U b] H := by
    simpa [H] using branchingPast_ratIntervalInfimum_measurable e s U b r
  let Q (q : Set.Ici (0 : ℚ)) : Set Ω :=
    {ω | H ω ≤ (min ((q : ℚ) : ℝ) (b : ℝ) : EReal) ∧
      (branchingPastState e s U b ω).2.2 i q =
        (branchingPastState e s U b ω).2.2 j q ∧
      (sInf (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
        sSup (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ))) ∧
      (sInf (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
        sSup (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ)))}
  have hQ (q : Set.Ici (0 : ℚ)) :
      MeasurableSet[branchingPast e s U b] (Q q) := by
    have hcut : MeasurableSet[branchingPast e s U b]
        {ω | H ω ≤ (min ((q : ℚ) : ℝ) (b : ℝ) : EReal)} :=
      measurableSet_le hH measurable_const
    have hpair := branchingPast_endpointObservations_eq_measurable e s U b i j q
    have hi := branchingPast_endpointObservation_nonempty_measurable e s U b i q
    have hj := branchingPast_endpointObservation_nonempty_measurable e s U b j q
    change MeasurableSet[branchingPast e s U b]
      ({ω | H ω ≤ (min ((q : ℚ) : ℝ) (b : ℝ) : EReal)} ∩
        ({ω | (branchingPastState e s U b ω).2.2 i q =
            (branchingPastState e s U b ω).2.2 j q} ∩
          ({ω | (sInf (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
              sSup (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ)))} ∩
            {ω | (sInf (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
              sSup (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ)))})))
    exact hcut.inter (hpair.inter (hi.inter hj))
  let R : Set Ω := {ω | ω ∈ branchingPastCandidateEvent e s U b δ r i ∧
    ∃ q : Set.Ici (0 : ℚ), ω ∈ Q q}
  have hR : MeasurableSet[branchingPast e s U b] R := by
    change MeasurableSet[branchingPast e s U b]
      {ω | ω ∈ branchingPastCandidateEvent e s U b δ r i ∧
        ∃ q : Set.Ici (0 : ℚ), ω ∈ Q q}
    have hqexists : MeasurableSet[branchingPast e s U b]
        {ω | ∃ q : Set.Ici (0 : ℚ), ω ∈ Q q} := by
      rw [← show (⋃ q : Set.Ici (0 : ℚ), Q q) =
          {ω | ∃ q : Set.Ici (0 : ℚ), ω ∈ Q q} by ext ω; simp]
      exact MeasurableSet.iUnion hQ
    exact (branchingPastCandidateEvent_measurable e s U b δ r i).inter hqexists
  have hEq :
      {ω | ω ∈ branchingPastCandidateEvent e s U b δ r i ∧
        U j ω ∈ taggedCell (e ω) (U i ω) (H ω).toReal} = R := by
    ext ω
    constructor
    · rintro ⟨hcand, hcell⟩
      have hcandOrig := hcand
      rcases hcand with ⟨hobs, hpos, hcut, hgap, hdelta, hhalf⟩
      obtain ⟨m, hm, hbelow, _, hvalue⟩ :=
        branchingPast_minSignObservation_value e s U b r ω hobs
      have hposM : 0 < e ω m := by
        apply EReal.coe_lt_coe_iff.mp
        simpa [H, hvalue] using hpos
      have hbelowM : e ω m ≤ (b : ℝ) := by
        apply EReal.coe_le_coe_iff.mp
        simpa [H, hvalue] using hcut
      have hreal : (H ω).toReal = e ω m := by
        change (ratIntervalMinimumValue r
          ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩).toReal = e ω m
        rw [hvalue]
        simp
      have hcellM : U j ω ∈ taggedCell (e ω) (U i ω) (e ω m) := by
        simpa [hreal] using hcell
      obtain ⟨q, hqcut, hpairs, hni, hnj⟩ :=
        (taggedCell_mem_iff_exists_rational_endpointProbe (e ω)
          hposM.le hbelowM).mp hcellM
      refine ⟨hcandOrig, q, ?_⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [H, hvalue] using EReal.coe_le_coe_iff.mpr hqcut
      · simpa [branchingPastState] using hpairs
      · exact (taggedCell_nonempty_iff_endpointOrder _ _ _).mp hni
      · exact (taggedCell_nonempty_iff_endpointOrder _ _ _).mp hnj
    · rintro ⟨hcand, q, hq⟩
      change ω ∈ Q q at hq
      rcases hq with ⟨hqcut, hpairs, hni, hnj⟩
      have hcandOrig := hcand
      rcases hcand with ⟨hobs, hpos, hcut, _, _, _⟩
      obtain ⟨m, hm, hbelow, _, hvalue⟩ :=
        branchingPast_minSignObservation_value e s U b r ω hobs
      have hposM : 0 < e ω m := by
        apply EReal.coe_lt_coe_iff.mp
        simpa [H, hvalue] using hpos
      have hbelowM : e ω m ≤ (b : ℝ) := by
        apply EReal.coe_le_coe_iff.mp
        simpa [H, hvalue] using hcut
      have hqcutM : e ω m ≤ min ((q : ℚ) : ℝ) (b : ℝ) := by
        apply EReal.coe_le_coe_iff.mp
        simpa [H, hvalue] using hqcut
      have hpairM :
          (sInf (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ))),
            sSup (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ)))) =
          (sInf (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ))),
            sSup (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ)))) := by
        simpa [branchingPastState] using hpairs
      have hniM : (taggedCell (e ω) (U i ω)
          (min ((q : ℚ) : ℝ) (b : ℝ))).Nonempty :=
        (taggedCell_nonempty_iff_endpointOrder _ _ _).mpr hni
      have hnjM : (taggedCell (e ω) (U j ω)
          (min ((q : ℚ) : ℝ) (b : ℝ))).Nonempty :=
        (taggedCell_nonempty_iff_endpointOrder _ _ _).mpr hnj
      have hcellM : U j ω ∈ taggedCell (e ω) (U i ω) (e ω m) :=
        (taggedCell_mem_iff_exists_rational_endpointProbe (e ω)
          hposM.le hbelowM).2 ⟨q, hqcutM, hpairM, hniM, hnjM⟩
      have hreal : (H ω).toReal = e ω m := by
        change (ratIntervalMinimumValue r
          ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩).toReal = e ω m
        rw [hvalue]
        simp
      exact ⟨hcandOrig, by simpa [hreal] using hcellM⟩
  rw [hEq]
  exact hR

/-- At a fixed candidate height, the exact number of sample tags in the distinguished tag's
child cell is measurable in the signed past. -/
theorem branchingPastCandidateTagCellCount_measurable {Ω : Type*} {n : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (n + 1) → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (r k : ℕ) :
    MeasurableSet[branchingPast e s U b]
      {ω | ω ∈ branchingPastCandidateEvent e s U b δ r 0 ∧
        Set.ncard {i : Fin n | U i.succ ω ∈ taggedCell (e ω) (U 0 ω)
          (ratIntervalMinimumValue r
            ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩).toReal} = k} := by
  classical
  let m := branchingPast e s U b
  let H : Ω → EReal := fun ω => ratIntervalMinimumValue r
    ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩
  let C : Set Ω := branchingPastCandidateEvent e s U b δ r 0
  let A (i : Fin n) : Set Ω :=
    {ω | ω ∈ C ∧ U i.succ ω ∈ taggedCell (e ω) (U 0 ω) (H ω).toReal}
  have hA : ∀ i, MeasurableSet[m] (A i) := by
    intro i
    simpa [A, C, m, H] using
      branchingPastCandidateSameCell_measurable e s U b δ r 0 i.succ
  have hcount : MeasurableSet[m]
      {ω | Set.ncard {i : Fin n | ω ∈ A i} = k} :=
    measurableSet_ncard_membership_eq A hA k
  have hC : MeasurableSet[m] C := by
    exact branchingPastCandidateEvent_measurable e s U b δ r 0
  have hset :
      {ω | ω ∈ C ∧ Set.ncard {i : Fin n | U i.succ ω ∈
        taggedCell (e ω) (U 0 ω) (H ω).toReal} = k} =
      C ∩ {ω | Set.ncard {i : Fin n | ω ∈ A i} = k} := by
    ext ω
    by_cases hc : ω ∈ C <;> simp [A, hc]
  change MeasurableSet[m]
    {ω | ω ∈ C ∧ Set.ncard {i : Fin n | U i.succ ω ∈
      taggedCell (e ω) (U 0 ω) (H ω).toReal} = k}
  rw [hset]
  exact hC.inter hcount

/-- On nonnegative paths and interior tags, the observable candidate event is exactly the
attained split-height candidate condition at its witnessed rational-interval minimum. -/
theorem branchingPastCandidateEvent_iff_candidateWitness {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin k → Ω → I)
    (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ)) (j : ℕ) (i : Fin k) (ω : Ω)
    (ht : U i ω ∈ Set.Ioo (0 : I) 1) (hf : ∀ x : I, 0 ≤ e ω x) :
    ω ∈ branchingPastCandidateEvent e s U b δ j i ↔
      ∃ m : I, m ∈ Set.Ioo (0 : I) 1 ∧
        IsUniqueMinOn (e ω) (ratInterval j).1 (ratInterval j).2 m ∧
        MinSign (e ω) (s ω) m Sign.plus ∧ 0 < e ω m ∧ e ω m ≤ (b : ℝ) ∧
        (δ : ℝ) ≤ taggedFragmentLengthLeft (e ω) (U i ω) (e ω m) -
          taggedFragmentLength (e ω) (U i ω) (e ω m) ∧
        (δ : ℝ) ≤ taggedFragmentLength (e ω) (U i ω) (e ω m) ∧
        1 / 2 < taggedFragmentLength (e ω) (U i ω) (e ω m) := by
  constructor
  · intro hC
    rcases hC with ⟨hobs, hpos, hcut, hgap, hlen, hhalf⟩
    rcases hobs with ⟨m, hm, hmin, hbelow, hsign⟩
    have hval := ratIntervalMinimumValue_truncation_eq hmin hbelow
    have hpos' : 0 < e ω m := by
      apply EReal.coe_lt_coe_iff.mp
      simpa [hval] using hpos
    have hleft := branchingPast_leftLengthObservable_value e U b j i ω m
      hmin hbelow hpos'.le ht hf
    have hright := branchingPast_rightLengthObservable_value e U b j i ω m
      hmin hbelow hpos'.le
    have hgap' : (δ : ℝ) + taggedFragmentLength (e ω) (U i ω) (e ω m) ≤
        taggedFragmentLengthLeft (e ω) (U i ω) (e ω m) := by
      apply EReal.coe_le_coe_iff.mp
      rw [EReal.coe_add, ← hleft, ← hright]
      exact hgap
    have hlen' : (δ : ℝ) ≤ taggedFragmentLength (e ω) (U i ω) (e ω m) := by
      apply EReal.coe_le_coe_iff.mp
      rw [← hright]
      exact hlen
    have hhalf' : (1 / 2 : ℝ) < taggedFragmentLength (e ω) (U i ω) (e ω m) := by
      apply EReal.coe_lt_coe_iff.mp
      rw [← hright]
      exact hhalf
    refine ⟨m, hm, hmin, hsign, hpos', hbelow, ?_, hlen', hhalf'⟩
    linarith
  · rintro ⟨m, hm, hmin, hsign, hpos, hbelow, hgap, hlen, hhalf⟩
    have hobs : (branchingPastState e s U b ω).2.1 j Sign.plus :=
      ⟨m, hm, hmin, hbelow, hsign⟩
    have hval := ratIntervalMinimumValue_truncation_eq hmin hbelow
    have hleft := branchingPast_leftLengthObservable_value e U b j i ω m
      hmin hbelow hpos.le ht hf
    have hright := branchingPast_rightLengthObservable_value e U b j i ω m
      hmin hbelow hpos.le
    have hgap' : ((δ : ℝ) : EReal) +
        (⨆ q : Set.Ici (0 : ℚ),
          if ratIntervalMinimumValue j
              ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ <
                (((q : ℚ) : ℝ) : EReal) then
            (taggedFragmentLength (e ω) (U i ω)
              (min ((q : ℚ) : ℝ) (b : ℝ)) : EReal)
          else 0) ≤
        (⨅ q : Set.Ici (0 : ℚ),
          if (((q : ℚ) : ℝ) : EReal) < ratIntervalMinimumValue j
              ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ then
            (taggedFragmentLength (e ω) (U i ω)
              (min ((q : ℚ) : ℝ) (b : ℝ)) : EReal)
          else 1) := by
      rw [hleft, hright, ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    have hlen' : ((δ : ℝ) : EReal) ≤
        (⨆ q : Set.Ici (0 : ℚ),
          if ratIntervalMinimumValue j
              ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ <
                (((q : ℚ) : ℝ) : EReal) then
            (taggedFragmentLength (e ω) (U i ω)
              (min ((q : ℚ) : ℝ) (b : ℝ)) : EReal)
          else 0) := by
      rw [hright]
      exact EReal.coe_le_coe_iff.mpr hlen
    have hhalf' : ((1 / 2 : ℝ) : EReal) <
        (⨆ q : Set.Ici (0 : ℚ),
          if ratIntervalMinimumValue j
              ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ <
                (((q : ℚ) : ℝ) : EReal) then
            (taggedFragmentLength (e ω) (U i ω)
              (min ((q : ℚ) : ℝ) (b : ℝ)) : EReal)
          else 0) := by
      rw [hright]
      exact EReal.coe_lt_coe_iff.mpr hhalf
    refine ⟨hobs, ?_, ?_, hgap', hlen', hhalf'⟩
    · simpa [hval] using EReal.coe_lt_coe_iff.mpr hpos
    · simpa [hval] using EReal.coe_le_coe_iff.mpr hbelow
/-- Under pointwise path conditions, a first observable candidate has exactly the actual
positive split height. -/
theorem positiveSplitHeight_eq_firstCandidateHeight {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (ω : Ω) (i : Fin k) (r : ℕ)
    (ht : U i ω ∈ Set.Ioo (0 : I) 1) (hf : ∀ x : I, 0 ≤ e ω x)
    (hfirst : ω ∈ branchingPastFirstCandidateEvent e s U b δ i r) :
    ratIntervalMinimumValue r
      ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ =
      positiveSplitHeight (e ω) (s ω) (U i ω) δ := by
  change ω ∈ branchingPastCandidateEvent e s U b δ r i ∧
    (∀ j : ℕ,
      ratIntervalMinimumValue j
          ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ <
        ratIntervalMinimumValue r
          ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ →
      ω ∉ branchingPastCandidateEvent e s U b δ j i) at hfirst
  rcases hfirst with ⟨hCandR, hNoLower⟩
  obtain ⟨m, hm, hmin, hsign, hpos, hbelow, hgap, hlength, hhalf⟩ :=
    (branchingPastCandidateEvent_iff_candidateWitness e s U b δ r i ω ht hf).1 hCandR
  have hRvalue : ratIntervalMinimumValue r
      ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ = (e ω m : EReal) :=
    ratIntervalMinimumValue_truncation_eq hmin hbelow
  have hbranch : e ω m ∈ branchingHeights (e ω) (s ω) Sign.plus :=
    ⟨m, hm, hsign, rfl⟩
  have hHle : positiveSplitHeight (e ω) (s ω) (U i ω) δ ≤ (e ω m : EReal) :=
    (positiveSplitHeight_le_iff_exists_candidate (e ω) (s ω) (U i ω) δ (e ω m)).2
      ⟨e ω m, hpos, hbranch, hgap, hlength, hhalf, le_rfl⟩
  have hfinite : positiveSplitHeight (e ω) (s ω) (U i ω) δ < ⊤ :=
    lt_of_le_of_lt hHle (by simp)
  obtain ⟨h₀, h₀pos, h₀branch, h₀gap, h₀length, h₀half, h₀repr⟩ :=
    LISPowerLaw.Proofs.LowerBoundCells.exists_attained_positiveSplitHeight hfinite
  have h₀leR : h₀ ≤ e ω m := by
    apply EReal.coe_le_coe_iff.mp
    rw [← h₀repr] at hHle
    exact hHle
  have h₀below : e ω m ≤ (b : ℝ) := hbelow
  have h₀leB : h₀ ≤ (b : ℝ) := h₀leR.trans h₀below
  obtain ⟨m₀, hm₀, hvalue₀, j₀, hmin₀, hleast₀, hsign₀⟩ :=
    branchingHeight_has_minSignObservation (e ω) (s ω) h₀branch
  have hMinSign₀ : MinSign (e ω) (s ω) m₀ Sign.plus :=
    ⟨j₀, hmin₀, hleast₀, hsign₀⟩
  have hpos₀ : 0 < e ω m₀ := by rw [hvalue₀]; exact h₀pos
  have hbelow₀ : e ω m₀ ≤ (b : ℝ) := by rw [hvalue₀]; exact h₀leB
  have hCand₀ : ω ∈ branchingPastCandidateEvent e s U b δ j₀ i :=
    (branchingPastCandidateEvent_iff_candidateWitness e s U b δ j₀ i ω ht hf).2
      ⟨m₀, hm₀, hmin₀, hMinSign₀, hpos₀, hbelow₀,
        by simpa [hvalue₀] using h₀gap,
        by simpa [hvalue₀] using h₀length,
        by simpa [hvalue₀] using h₀half⟩
  have hR₀value : ratIntervalMinimumValue j₀
      ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ = (h₀ : EReal) := by
    rw [ratIntervalMinimumValue_truncation_eq hmin₀ hbelow₀, hvalue₀]
  have hRle₀ : e ω m ≤ h₀ := by
    by_contra hnot
    have hltReal : h₀ < e ω m := lt_of_not_ge hnot
    have hltObs : ratIntervalMinimumValue j₀
        ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ <
      ratIntervalMinimumValue r
        ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ := by
      rw [hR₀value, hRvalue]
      exact EReal.coe_lt_coe_iff.mpr hltReal
    exact (hNoLower j₀ hltObs) hCand₀
  have hrealEq : h₀ = e ω m := le_antisymm h₀leR hRle₀
  calc
    ratIntervalMinimumValue r
        ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ = (e ω m : EReal) := hRvalue
    _ = positiveSplitHeight (e ω) (s ω) (U i ω) δ := by
      rw [← hrealEq, h₀repr]

/-- Every finite split sublevel has a first observable candidate when the path and tag satisfy
the pointwise conditions that identify candidates with actual split heights. -/
theorem positiveSplitHeight_exists_firstCandidate {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (ω : Ω) (i : Fin k) (ht : U i ω ∈ Set.Ioo (0 : I) 1)
    (hf : ∀ x : I, 0 ≤ e ω x)
    (hbound : positiveSplitHeight (e ω) (s ω) (U i ω) δ ≤ (b : EReal)) :
    ∃ r : ℕ, ω ∈ branchingPastFirstCandidateEvent e s U b δ i r := by
  have hfinite : positiveSplitHeight (e ω) (s ω) (U i ω) δ < ⊤ :=
    lt_of_le_of_lt hbound (by simp)
  obtain ⟨h, hpos, hbranch, hgap, hlength, hhalf, hrepr⟩ :=
    LISPowerLaw.Proofs.LowerBoundCells.exists_attained_positiveSplitHeight hfinite
  have hbelow : h ≤ (b : ℝ) := by
    apply EReal.coe_le_coe_iff.mp
    rw [hrepr]
    exact hbound
  obtain ⟨m, hm, hvalue, r, hmin, hleast, hsign⟩ :=
    branchingHeight_has_minSignObservation (e ω) (s ω) hbranch
  have hMinSign : MinSign (e ω) (s ω) m Sign.plus := ⟨r, hmin, hleast, hsign⟩
  have hCandidate : ω ∈ branchingPastCandidateEvent e s U b δ r i :=
    (branchingPastCandidateEvent_iff_candidateWitness e s U b δ r i ω ht hf).2
      ⟨m, hm, hmin, hMinSign, by rw [hvalue]; exact hpos,
        by rw [hvalue]; exact hbelow,
        by simpa [hvalue] using hgap,
        by simpa [hvalue] using hlength,
        by simpa [hvalue] using hhalf⟩
  have hRvalue : ratIntervalMinimumValue r
      ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ = (h : EReal) := by
    rw [ratIntervalMinimumValue_truncation_eq hmin (by rw [hvalue]; exact hbelow), hvalue]
  refine ⟨r, hCandidate, ?_⟩
  intro j hj hOther
  obtain ⟨m', hm', hmin', hsign', hpos', hbelow', hgap', hlength', hhalf'⟩ :=
    (branchingPastCandidateEvent_iff_candidateWitness e s U b δ j i ω ht hf).1 hOther
  have hJvalue : ratIntervalMinimumValue j
      ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩ = (e ω m' : EReal) :=
    ratIntervalMinimumValue_truncation_eq hmin' hbelow'
  have hbranch' : e ω m' ∈ branchingHeights (e ω) (s ω) Sign.plus :=
    ⟨m', hm', hsign', rfl⟩
  have hheightBound : positiveSplitHeight (e ω) (s ω) (U i ω) δ ≤ (e ω m' : EReal) :=
    (positiveSplitHeight_le_iff_exists_candidate (e ω) (s ω) (U i ω) δ (e ω m')).2
      ⟨e ω m', hpos', hbranch', hgap', hlength', hhalf', le_rfl⟩
  have hheightBound' := hheightBound
  rw [← hrepr] at hheightBound'
  have hrealBound : h ≤ e ω m' := EReal.coe_le_coe_iff.mp hheightBound'
  have hltObs := hj
  rw [hJvalue, hRvalue] at hltObs
  have hrealStrict : e ω m' < h := EReal.coe_lt_coe_iff.mp hltObs
  exact (not_lt_of_ge hrealBound) hrealStrict

/-- For a nonnegative path and an interior tag, the positive split-height sublevel event is
the countable union of its measurable rational-index candidate events. -/
theorem positiveSplitHeight_sublevel_iff_candidateEvents {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (i : Fin k) (ω : Ω) (ht : U i ω ∈ Set.Ioo (0 : I) 1)
    (hf : ∀ x : I, 0 ≤ e ω x) :
    positiveSplitHeight (e ω) (s ω) (U i ω) δ ≤ (b : EReal) ↔
      ∃ j : ℕ, ω ∈ branchingPastCandidateEvent e s U b δ j i := by
  constructor
  · intro hsub
    rcases (positiveSplitHeight_le_iff_exists_candidate
      (e ω) (s ω) (U i ω) δ (b : ℝ)).mp hsub with
      ⟨h, hpos, hbranch, hgap, hlen, hhalf, hbelow⟩
    rcases hbranch with ⟨m, hm, hsign, hvalue⟩
    rcases hsign with ⟨j, hmin, hleast, hsg⟩
    subst h
    have hbelow' := EReal.coe_le_coe_iff.mp hbelow
    have hminSign : MinSign (e ω) (s ω) m Sign.plus := ⟨j, hmin, hleast, hsg⟩
    have hcandidate := (branchingPastCandidateEvent_iff_candidateWitness
      e s U b δ j i ω ht hf).2
      ⟨m, hm, hmin, hminSign, hpos, hbelow', hgap, hlen, hhalf⟩
    exact ⟨j, hcandidate⟩
  · rintro ⟨j, hcandidate⟩
    obtain ⟨m, hm, hmin, hsign, hpos, hbelow, hgap, hlen, hhalf⟩ :=
      (branchingPastCandidateEvent_iff_candidateWitness
        e s U b δ j i ω ht hf).1 hcandidate
    have hbranch : (e ω m) ∈ branchingHeights (e ω) (s ω) Sign.plus :=
      ⟨m, hm, hsign, rfl⟩
    exact (positiveSplitHeight_le_iff_exists_candidate (e ω) (s ω) (U i ω) δ (b : ℝ)).2
      ⟨e ω m, hpos, hbranch, hgap, hlen, hhalf, EReal.coe_le_coe_iff.mpr hbelow⟩

/-- The countable union of fixed-index candidate events is measurable in the signed past. -/
theorem branchingPastCandidateEvents_union_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ)) (i : Fin k) :
    MeasurableSet[branchingPast e s U b]
      {ω | ∃ j : ℕ, ω ∈ branchingPastCandidateEvent e s U b δ j i} := by
  have hUnion : (⋃ j : ℕ, branchingPastCandidateEvent e s U b δ j i) =
      {ω | ∃ j : ℕ, ω ∈ branchingPastCandidateEvent e s U b δ j i} := by
    ext ω
    simp
  rw [← hUnion]
  exact MeasurableSet.iUnion fun j => branchingPastCandidateEvent_measurable e s U b δ j i
/-- The split height is nonnegative, including when its candidate set is empty and the infimum
is `⊤`. -/
theorem positiveSplitHeight_nonneg (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (δ : Set.Ioi (0 : ℝ)) :
    (0 : EReal) ≤ positiveSplitHeight e s t δ := by
  unfold positiveSplitHeight
  apply le_iInf₂
  intro h hh
  exact EReal.coe_le_coe_iff.mpr hh.1.le

end LISPowerLaw.Proofs.ChildLaw

end
