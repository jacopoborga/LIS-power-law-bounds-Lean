module

public import LISPowerLaw.Frozen.D62_taggedCell
public import LISPowerLaw.Frozen.D63_taggedFragmentLength
public import LISPowerLaw.Frozen.D75_taggedFragmentLengthLeft
public import LISPowerLaw.Proofs.TaggedJumps.IndexUniqueness

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.TaggedJumps

/-- The points remaining in the tagged cell at every level strictly below `h`. -/
noncomputable def lowerTagIntersection (e : C(I, ℝ)) (t : I) (h : ℝ) : Set I :=
  ⋂ l : Set.Iio h, taggedCell e t l

/-- The intersection of lower tagged cells is ord-connected. -/
theorem lowerTagIntersection_ordConnected (e : C(I, ℝ)) (t : I) (h : ℝ) :
    (lowerTagIntersection e t h).OrdConnected := by
  unfold lowerTagIntersection
  apply Set.ordConnected_iInter
  intro l
  apply isPreconnected_iff_ordConnected.mp
  change IsPreconnected (connectedComponentIn (excursionFragment e l) t)
  exact isPreconnected_connectedComponentIn

/-- Every point in the lower-cell intersection lies in the interior of the unit interval. -/
theorem lowerTagIntersection_subset_Ioo (e : C(I, ℝ)) (t : I) (h : ℝ) :
    lowerTagIntersection e t h ⊆ Set.Ioo (0 : I) 1 := by
  intro x hx
  have hxcell : x ∈ taggedCell e t (h - 1) :=
    (Set.mem_iInter.mp hx) ⟨h - 1, sub_lt_self h (by norm_num)⟩
  exact (connectedComponentIn_subset _ _ hxcell).1

/-- A point in every lower tagged cell has path height at least the cutoff. -/
theorem path_height_ge_of_mem_lowerTagIntersection
    (e : C(I, ℝ)) (t x : I) (h : ℝ)
    (hx : x ∈ lowerTagIntersection e t h) : h ≤ e x := by
  by_contra hnot
  have hxe : e x < h := lt_of_not_ge hnot
  let l : ℝ := (h + e x) / 2
  have hl : l < h := by dsimp [l]; linarith
  have hxcell : x ∈ taggedCell e t l := by
    exact Set.mem_iInter.mp hx ⟨l, hl⟩
  have hxfrag := connectedComponentIn_subset (excursionFragment e l) t hxcell
  have hlt : l < e x := hxfrag.2
  dsimp [l] at hlt
  linarith

/-- Tagged cells shrink when the cutoff level increases. -/
theorem taggedCell_antitone (e : C(I, ℝ)) (t : I) :
    Antitone (taggedCell e t) := by
  intro h₁ h₂ hh x hx
  have hfrag : excursionFragment e h₂ ⊆ excursionFragment e h₁ := by
    intro y hy
    exact ⟨hy.1, lt_of_le_of_lt hh hy.2⟩
  change x ∈ connectedComponentIn (excursionFragment e h₁) t
  exact connectedComponentIn_mono t hfrag hx

/-- Every tagged cell is open. -/
theorem isOpen_taggedCell (e : C(I, ℝ)) (t : I) (h : ℝ) :
    IsOpen (taggedCell e t h) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hFopen : IsOpen (excursionFragment e h) := by
    change IsOpen (Set.Ioo (0 : I) 1 ∩ {x : I | h < e x})
    exact isOpen_Ioo.inter (isOpen_lt continuous_const e.continuous)
  have hxF : x ∈ excursionFragment e h :=
    connectedComponentIn_subset _ _ hx
  have hn := hFopen.mem_nhds hxF
  obtain ⟨a, b, hxI, hI⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨0, hxF.1.1⟩ ⟨1, hxF.1.2⟩).mp hn
  have hsub : Set.Ioo a b ⊆ taggedCell e t h := by
    intro y hy
    have hy' : y ∈ connectedComponentIn (excursionFragment e h) x :=
      isPreconnected_Ioo.subset_connectedComponentIn hxI hI hy
    change y ∈ connectedComponentIn (excursionFragment e h) t
    rw [connectedComponentIn_eq hx]
    exact hy'
  filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy
  exact hsub hy

/-- The left limit of the tagged fragment length is the volume of the intersection of all lower
tagged cells. -/
theorem taggedFragmentLengthLeft_eq_volume_lowerTagIntersection
    (e : C(I, ℝ)) (t : I) (h : ℝ) :
    taggedFragmentLengthLeft e t h =
      (volume (lowerTagIntersection e t h)).toReal := by
  unfold taggedFragmentLengthLeft
  change (⨅ l : Set.Iio h, (volume (taggedCell e t l)).toReal) = _
  rw [← ENNReal.toReal_iInf (fun l : Set.Iio h => measure_ne_top _ _)]
  congr 1
  change (⨅ l : Set.Iio h, volume (taggedCell e t l)) =
    volume (⋂ l : Set.Iio h, taggedCell e t l)
  symm
  apply Antitone.measure_iInter
  · intro l₁ l₂ h12
    exact taggedCell_antitone e t h12
  · intro l
    exact (isOpen_taggedCell e t l).measurableSet.nullMeasurableSet
  · refine ⟨⟨h - 1, sub_lt_self h (by norm_num)⟩, ?_⟩
    exact measure_ne_top _ _

private theorem volume_ordConnected_eq_interval {S : Set I}
    (hne : S.Nonempty) (hord : S.OrdConnected) :
    volume S = ENNReal.ofReal (((sSup S : I) : ℝ) - ((sInf S : I) : ℝ)) := by
  let a : I := sInf S
  let b : I := sSup S
  have hab : a ≤ b := le_trans (sInf_le hne.some_mem) (le_sSup hne.some_mem)
  have hbound : S ⊆ Set.Icc a b := by
    intro x hx
    exact ⟨sInf_le hx, le_sSup hx⟩
  have hinner : Set.Ioo a b ⊆ S := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := (sInf_lt_iff (s := S)).1 hy.1
    obtain ⟨z, hz, hyz⟩ := (lt_sSup_iff (s := S)).1 hy.2
    exact hord.out hx hz (Set.mem_Icc.mpr ⟨le_of_lt hxy, le_of_lt hyz⟩)
  have hvolIoo : volume (Set.Ioo a b) = ENNReal.ofReal ((b : ℝ) - (a : ℝ)) :=
    unitInterval.volume_Ioo a b
  have hvolIcc : volume (Set.Icc a b) = ENNReal.ofReal ((b : ℝ) - (a : ℝ)) :=
    unitInterval.volume_Icc a b
  apply le_antisymm
  · exact (measure_mono hbound).trans_eq hvolIcc
  · calc
      ENNReal.ofReal ((b : ℝ) - (a : ℝ)) = volume (Set.Ioo a b) := hvolIoo.symm
      _ ≤ volume S := measure_mono hinner

/-- A nonempty ord-connected subset of the unit interval has the same volume as its interior. -/
theorem volume_interior_eq_of_ordConnected {S : Set I}
    (hne : S.Nonempty) (hord : S.OrdConnected) :
    volume (interior S) = volume S := by
  let a : I := sInf S
  let b : I := sSup S
  have hab : a ≤ b := le_trans (sInf_le hne.some_mem) (le_sSup hne.some_mem)
  have hinner : Set.Ioo a b ⊆ S := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := (sInf_lt_iff (s := S)).1 hy.1
    obtain ⟨z, hz, hyz⟩ := (lt_sSup_iff (s := S)).1 hy.2
    exact hord.out hx hz (Set.mem_Icc.mpr ⟨le_of_lt hxy, le_of_lt hyz⟩)
  have hinnerInt : Set.Ioo a b ⊆ interior S :=
    interior_maximal hinner isOpen_Ioo
  have hvolS := volume_ordConnected_eq_interval hne hord
  have hvolIoo : volume (Set.Ioo a b) = ENNReal.ofReal ((b : ℝ) - (a : ℝ)) :=
    unitInterval.volume_Ioo a b
  apply le_antisymm (measure_mono interior_subset)
  calc
    volume S = ENNReal.ofReal ((b : ℝ) - (a : ℝ)) := hvolS
    _ = volume (Set.Ioo a b) := hvolIoo.symm
    _ ≤ volume (interior S) := measure_mono hinnerInt

/-- A strict drop between the left limit and the tagged length leaves points of positive interior
in the lower-cell intersection outside the tagged cell at the cutoff. -/
theorem exists_mem_interior_lowerTagIntersection_not_taggedCell
    (e : C(I, ℝ)) (t : I) (h : ℝ)
    (htCell : t ∈ taggedCell e t h)
    (hdrop : taggedFragmentLength e t h < taggedFragmentLengthLeft e t h) :
    ∃ x : I, x ∈ interior (lowerTagIntersection e t h) ∧ x ∉ taggedCell e t h := by
  let S := lowerTagIntersection e t h
  have hSnonempty : S.Nonempty := by
    refine ⟨t, ?_⟩
    change t ∈ lowerTagIntersection e t h
    simp only [lowerTagIntersection, Set.mem_iInter]
    intro l
    exact taggedCell_antitone e t l.2.le htCell
  have hSord : S.OrdConnected := by
    exact lowerTagIntersection_ordConnected e t h
  have hvolInt : volume (interior S) = volume S :=
    volume_interior_eq_of_ordConnected hSnonempty hSord
  have hleft : taggedFragmentLengthLeft e t h = (volume S).toReal := by
    simpa [S] using taggedFragmentLengthLeft_eq_volume_lowerTagIntersection e t h
  have hcur : taggedFragmentLength e t h = (volume (taggedCell e t h)).toReal := rfl
  have htoReal : (volume (taggedCell e t h)).toReal < (volume S).toReal := by
    rw [← hcur, ← hleft]
    exact hdrop
  have hvolStrict : volume (taggedCell e t h) < volume S :=
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp htoReal
  have hdiff : (interior S \ taggedCell e t h).Nonempty := by
    by_contra hne
    have hempty : interior S \ taggedCell e t h = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    have hsub : interior S ⊆ taggedCell e t h := by
      intro x hx
      by_contra hnot
      have hmem : x ∈ interior S \ taggedCell e t h := ⟨hx, hnot⟩
      rw [hempty] at hmem
      exact hmem
    have hle : volume S ≤ volume (taggedCell e t h) := by
      calc
        volume S = volume (interior S) := hvolInt.symm
        _ ≤ volume (taggedCell e t h) := measure_mono hsub
    exact (not_le_of_gt hvolStrict) hle
  obtain ⟨x, hx⟩ := hdiff
  exact ⟨x, hx.1, hx.2⟩

/-- If a point of the lower-cell intersection is outside the current tagged cell, an interior
contact with the cutoff level occurs between that point and the tag. -/
theorem exists_interior_lowerTagContact_of_not_taggedCell
    (e : C(I, ℝ)) (t x : I) (h : ℝ)
    (htCell : t ∈ taggedCell e t h)
    (hxInt : x ∈ interior (lowerTagIntersection e t h))
    (hxNot : x ∉ taggedCell e t h) :
    ∃ y : I, y ∈ interior (lowerTagIntersection e t h) ∧ e y = h := by
  have hSord := lowerTagIntersection_ordConnected e t h
  have htS : t ∈ lowerTagIntersection e t h := by
    simp only [lowerTagIntersection, Set.mem_iInter]
    intro l
    exact taggedCell_antitone e t l.2.le htCell
  have hxS : x ∈ lowerTagIntersection e t h := interior_subset hxInt
  have htFrag : t ∈ excursionFragment e h :=
    connectedComponentIn_subset _ _ htCell
  have hth : h < e t := htFrag.2
  have hxI := lowerTagIntersection_subset_Ioo e t h hxS
  have hxe : h ≤ e x := path_height_ge_of_mem_lowerTagIntersection e t x h hxS
  rcases eq_or_lt_of_le hxe with hxeq | hxeq
  · exact ⟨x, hxInt, hxeq.symm⟩
  · have hnotSeg : ¬ Set.uIcc t x ⊆ excursionFragment e h := by
      intro hseg
      have hxCell : x ∈ taggedCell e t h := by
        change x ∈ connectedComponentIn (excursionFragment e h) t
        exact isPreconnected_uIcc.subset_connectedComponentIn
          (x := t) (F := excursionFragment e h) Set.left_mem_uIcc hseg Set.right_mem_uIcc
      exact hxNot hxCell
    obtain ⟨z, hzSeg, hzNot⟩ := Set.not_subset.mp hnotSeg
    have hzI : z ∈ Set.Ioo (0 : I) 1 := by
      rcases le_total t x with htx | hxt
      · have hzcc : z ∈ Set.Icc t x := by
          simpa only [Set.uIcc_of_le htx] using hzSeg
        exact ⟨lt_of_lt_of_le htFrag.1.1 hzcc.1,
          lt_of_le_of_lt hzcc.2 hxI.2⟩
      · have hzcc : z ∈ Set.Icc x t := by
          have hzcomm : z ∈ Set.uIcc x t := by simpa only [Set.uIcc_comm] using hzSeg
          simpa only [Set.uIcc_of_le hxt] using hzcomm
        exact ⟨lt_of_lt_of_le hxI.1 hzcc.1,
          lt_of_le_of_lt hzcc.2 htFrag.1.2⟩
    have hze : e z ≤ h := by
      by_contra hn
      exact hzNot ⟨hzI, lt_of_not_ge hn⟩
    have hzeT : e z ≤ e t := le_trans hze hth.le
    have hhmem : h ∈ Set.uIcc (e t) (e z) := by
      rw [Set.uIcc_comm, Set.uIcc_of_le hzeT]
      exact ⟨hze, hth.le⟩
    obtain ⟨y, hySeg, hyeq⟩ :=
      intermediate_value_uIcc e.continuous.continuousOn hhmem
    have hyneT : y ≠ t := by
      intro hy
      subst y
      rw [hyeq] at hth
      exact (lt_irrefl h) hth
    have hzNeT : z ≠ t := by
      intro hz
      subst z
      exact hzNot htFrag
    have hzNeX : z ≠ x := by
      intro hz
      subst z
      exact hzNot ⟨hxI, hxeq⟩
    have hyStrict : (t < y ∧ y < x) ∨ (x < y ∧ y < t) := by
      rcases le_total t x with htx | hxt
      · have hzcc : z ∈ Set.Icc t x := by
          simpa only [Set.uIcc_of_le htx] using hzSeg
        have htz : t < z := lt_of_le_of_ne hzcc.1 hzNeT.symm
        have hzx : z < x := lt_of_le_of_ne hzcc.2 hzNeX
        have hycc : y ∈ Set.Icc t z := by
          simpa only [Set.uIcc_of_le htz.le] using hySeg
        have hty : t < y := lt_of_le_of_ne hycc.1 hyneT.symm
        exact Or.inl ⟨hty, lt_of_le_of_lt hycc.2 hzx⟩
      · have hzcomm : z ∈ Set.uIcc x t := by simpa only [Set.uIcc_comm] using hzSeg
        have hzcc : z ∈ Set.Icc x t := by
          simpa only [Set.uIcc_of_le hxt] using hzcomm
        have hxz : x < z := lt_of_le_of_ne hzcc.1 hzNeX.symm
        have hzt : z < t := lt_of_le_of_ne hzcc.2 hzNeT
        have hycc : y ∈ Set.Icc z t := by
          have hycomm : y ∈ Set.uIcc z t := by simpa only [Set.uIcc_comm] using hySeg
          simpa only [Set.uIcc_of_le hzt.le] using hycomm
        have hyt : y < t := lt_of_le_of_ne hycc.2 hyneT
        exact Or.inr ⟨lt_of_lt_of_le hxz hycc.1, hyt⟩
    have hyOpen : y ∈ Set.Ioo (min t x) (max t x) := by
      rcases hyStrict with ⟨hty, hyx⟩ | ⟨hxy, hyt⟩
      · rcases le_total t x with htx | hxt
        · rw [min_eq_left htx, max_eq_right htx]
          exact ⟨hty, hyx⟩
        · exact False.elim ((not_lt_of_ge hxt) (lt_trans hty hyx))
      · rcases le_total x t with hxt | htx
        · rw [min_eq_right hxt, max_eq_left hxt]
          exact ⟨hxy, hyt⟩
        · exact False.elim ((not_lt_of_ge htx) (lt_trans hxy hyt))
    have hsegment : Set.Ioo (min t x) (max t x) ⊆ lowerTagIntersection e t h := by
      intro w hw
      have hwU : w ∈ Set.uIcc t x := by
        rcases le_total t x with htx | hxt
        · have hw' : w ∈ Set.Ioo t x := by
            simpa [min_eq_left htx, max_eq_right htx] using hw
          rw [Set.uIcc_of_le htx]
          exact ⟨hw'.1.le, hw'.2.le⟩
        · have hw' : w ∈ Set.Ioo x t := by
            simpa [min_eq_right hxt, max_eq_left hxt] using hw
          have hwIcc : w ∈ Set.Icc x t := ⟨hw'.1.le, hw'.2.le⟩
          rw [Set.uIcc_comm, Set.uIcc_of_le hxt]
          exact hwIcc
      exact (hSord.uIcc_subset htS hxS) hwU
    have hyInterior := interior_maximal hsegment isOpen_Ioo hyOpen
    exact ⟨y, hyInterior, hyeq⟩

/-- Every interior point of the lower-cell intersection at height `h` whose path value is `h`
is a local minimum. -/
theorem isLocalMin_of_mem_interior_lowerTagIntersection
    (e : C(I, ℝ)) (t x : I) (h : ℝ)
    (hx : x ∈ interior (lowerTagIntersection e t h))
    (hvalue : e x = h) :
    IsLocalMin (fun y : I => e y) x := by
  change ∀ᶠ y : I in 𝓝 x, e x ≤ e y
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy
  rw [hvalue]
  exact path_height_ge_of_mem_lowerTagIntersection e t y h
    (interior_subset hy)

/-- Regularity assigns a `MinSign` index to any such interior contact point. -/
theorem exists_minSign_at_interior_lowerTagContact
    (e : C(I, ℝ)) (s : ℕ → Sign) (t x : I) (h : ℝ)
    (hreg : Regularity.HasStrictDistinctInteriorLocalMinima e)
    (hxI : x ∈ Set.Ioo (0 : I) 1)
    (hx : x ∈ interior (lowerTagIntersection e t h))
    (hvalue : e x = h) :
    ∃ sg : Sign, MinSign e s x sg := by
  exact exists_minSign_of_strictLocalMin e s x hxI
    (isLocalMin_of_mem_interior_lowerTagIntersection e t x h hx hvalue) hreg

/-- Positive tagged fragment length guarantees the tag belongs to that tagged cell. -/
theorem mem_taggedCell_of_taggedFragmentLength_pos
    (e : C(I, ℝ)) (t : I) (h : ℝ)
    (hlen : 0 < taggedFragmentLength e t h) :
    t ∈ taggedCell e t h := by
  have hne : (taggedCell e t h).Nonempty := by
    by_contra hempty
    have hset : taggedCell e t h = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
    have hzero : taggedFragmentLength e t h = 0 := by
      simp [taggedFragmentLength, hset]
    rw [hzero] at hlen
    exact (lt_irrefl 0) hlen
  have htFrag : t ∈ excursionFragment e h := by
    change (connectedComponentIn (excursionFragment e h) t).Nonempty at hne
    exact connectedComponentIn_nonempty_iff.mp hne
  change t ∈ connectedComponentIn (excursionFragment e h) t
  exact mem_connectedComponentIn htFrag

/-- Positive strict tagged-length drops occur at positive branching heights of the path. -/
theorem exists_sign_branchingHeight_of_taggedFragment_drop
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I) (h : ℝ)
    (hreg : Regularity.HasStrictDistinctInteriorLocalMinima e)
    (hpos : ∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < e u)
    (hlen : 0 < taggedFragmentLength e t h)
    (hdrop : taggedFragmentLength e t h < taggedFragmentLengthLeft e t h) :
    ∃ sg : Sign, h ∈ branchingHeights e s sg ∧ 0 < h := by
  have htCell := mem_taggedCell_of_taggedFragmentLength_pos e t h hlen
  obtain ⟨x, hxInt, hxNot⟩ :=
    exists_mem_interior_lowerTagIntersection_not_taggedCell e t h htCell hdrop
  obtain ⟨m, hmInt, hvalue⟩ :=
    exists_interior_lowerTagContact_of_not_taggedCell e t x h htCell hxInt hxNot
  have hmS : m ∈ lowerTagIntersection e t h := interior_subset hmInt
  have hmI := lowerTagIntersection_subset_Ioo e t h hmS
  obtain ⟨sg, hminSign⟩ := exists_minSign_at_interior_lowerTagContact
    e s t m h hreg hmI hmInt hvalue
  have hlevelPos : 0 < h := by
    rw [← hvalue]
    exact hpos m hmI
  refine ⟨sg, ?_, hlevelPos⟩
  change ∃ y : I, y ∈ Set.Ioo (0 : I) 1 ∧ MinSign e s y sg ∧ e y = h
  exact ⟨m, hmI, hminSign, hvalue⟩
/-- A positive strict tagged-length drop produces an admissible tagged source atom at its height. -/
theorem exists_taggedSourceAtom_of_taggedFragment_drop
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I) (h : ℝ)
    (hreg : Regularity.HasStrictDistinctInteriorLocalMinima e)
    (hpos : ∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < e u)
    (hlen : 0 < taggedFragmentLength e t h)
    (hdrop : taggedFragmentLength e t h < taggedFragmentLengthLeft e t h) :
    ∃ x : {x : ℝ × Sign // 0 < x.1 ∧
      x.1 ∈ branchingHeights e s x.2 ∧
      0 < taggedFragmentLength e t x.1 ∧
      taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1},
      x.1.1 = h := by
  obtain ⟨sg, hbranch, hlevelPos⟩ := exists_sign_branchingHeight_of_taggedFragment_drop
    e s t h hreg hpos hlen hdrop
  exact ⟨⟨(h, sg), ⟨hlevelPos, hbranch, hlen, hdrop⟩⟩, rfl⟩

end LISPowerLaw.Proofs.TaggedJumps

end
