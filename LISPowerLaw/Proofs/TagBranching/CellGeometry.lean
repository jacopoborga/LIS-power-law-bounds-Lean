module

public import LISPowerLaw.Proofs.TagBranching.Definitions

/-! Elementary geometric facts for the level cell used by the branching kernel. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

theorem cellOf_subset_superlevel (e : C(I, ℝ)) (t : I) (h : ℝ) :
    cellOf e t h ⊆ {u : I | u ∈ Set.Ioo (0 : I) 1 ∧ h < e u} :=
  connectedComponentIn_subset _ _

/-- Membership in the tag cell is equivalent to the entire interval between the tag and the
point staying above the level. -/
theorem mem_cellOf_iff_uIcc_subset (e : C(I, ℝ)) (t x : I) (h : ℝ) :
    x ∈ cellOf e t h ↔
      Set.uIcc t x ⊆ {u : I | u ∈ Set.Ioo (0 : I) 1 ∧ h < e u} := by
  constructor
  · intro hx
    have hpre : IsPreconnected (cellOf e t h) := isPreconnected_connectedComponentIn
    have hord : (cellOf e t h).OrdConnected := isPreconnected_iff_ordConnected.mp hpre
    have htF : t ∈ {u : I | u ∈ Set.Ioo (0 : I) 1 ∧ h < e u} := by
      have hne : (cellOf e t h).Nonempty := ⟨x, hx⟩
      exact connectedComponentIn_nonempty_iff.mp hne
    have htcell : t ∈ cellOf e t h := by
      exact mem_connectedComponentIn htF
    exact hord.uIcc_subset htcell hx |>.trans (connectedComponentIn_subset _ _)
  · intro hsub
    have hx : x ∈ connectedComponentIn
        {u : I | u ∈ Set.Ioo (0 : I) 1 ∧ h < e u} t := by
      exact isPreconnected_uIcc.subset_connectedComponentIn
        (x := t) (F := {u : I | u ∈ Set.Ioo (0 : I) 1 ∧ h < e u})
        Set.left_mem_uIcc hsub Set.right_mem_uIcc
    exact hx

theorem mem_cellOf_self {e : C(I, ℝ)} {t : I} {h : ℝ}
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) : t ∈ cellOf e t h := by
  exact mem_connectedComponentIn ⟨ht, hh⟩

theorem cellLo_le_tag {e : C(I, ℝ)} {t : I} {h : ℝ}
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) : cellLo e t h ≤ (t : ℝ) := by
  change ((sInf (cellOf e t h) : I) : ℝ) ≤ (t : ℝ)
  exact_mod_cast sInf_le (mem_cellOf_self ht hh)

theorem tag_le_cellHi {e : C(I, ℝ)} {t : I} {h : ℝ}
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) : (t : ℝ) ≤ cellHi e t h := by
  change (t : ℝ) ≤ ((sSup (cellOf e t h) : I) : ℝ)
  exact_mod_cast le_sSup (mem_cellOf_self ht hh)
theorem cellOf_eq_empty_of_not_superlevel {e : C(I, ℝ)} {t : I} {h : ℝ}
    (ht : t ∉ Set.Ioo (0 : I) 1 ∨ e t ≤ h) : cellOf e t h = ∅ := by
  apply connectedComponentIn_eq_empty
  intro hmem
  rcases ht with ht | ht
  · exact ht hmem.1
  · exact not_lt_of_ge ht hmem.2

/-- Every level cell of a continuous path is open in the unit interval. -/
theorem isOpen_cellOf (e : C(I, ℝ)) (t : I) (h : ℝ) : IsOpen (cellOf e t h) := by
  have hF : IsOpen {u : I | u ∈ Set.Ioo (0 : I) 1 ∧ h < e u} := by
    change IsOpen (Set.Ioo (0 : I) 1 ∩ {u : I | h < e u})
    exact isOpen_Ioo.inter (isOpen_lt continuous_const e.continuous)
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hxF : x ∈ {u : I | u ∈ Set.Ioo (0 : I) 1 ∧ h < e u} :=
    connectedComponentIn_subset _ _ hx
  obtain ⟨a, b, hxI, hI⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨0, hxF.1.1⟩ ⟨1, hxF.1.2⟩).mp
      (hF.mem_nhds hxF)
  have hpre : IsPreconnected (Set.Ioo a b : Set I) := isPreconnected_Ioo
  have hcomp : Set.Ioo a b ⊆ cellOf e t h := by
    intro y hy
    have hy' : y ∈ connectedComponentIn
        {u : I | u ∈ Set.Ioo (0 : I) 1 ∧ h < e u} x :=
      hpre.subset_connectedComponentIn hxI hI hy
    have heq := connectedComponentIn_eq hx
    change y ∈ connectedComponentIn
      {u : I | u ∈ Set.Ioo (0 : I) 1 ∧ h < e u} t
    rw [heq]
    exact hy'
  filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy
  exact hcomp hy

/-- A live tag is strictly between the endpoints of its cell. -/
theorem cellLo_lt_tag_of_superlevel {e : C(I, ℝ)} {t : I} {h : ℝ}
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) : cellLo e t h < (t : ℝ) := by
  have hmem : t ∈ cellOf e t h := mem_cellOf_self ht hh
  have hopen := isOpen_cellOf e t h
  obtain ⟨a, b, htI, hI⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨0, ht.1⟩ ⟨1, ht.2⟩).mp
      (hopen.mem_nhds hmem)
  obtain ⟨a', haa', hat⟩ := exists_between htI.1
  have ha : a' ∈ cellOf e t h := hI ⟨haa', hat.trans htI.2⟩
  have hta : (a' : ℝ) < (t : ℝ) := by exact_mod_cast hat
  have hleft : cellLo e t h ≤ (a' : ℝ) := by
    change ((sInf (cellOf e t h) : I) : ℝ) ≤ (a' : ℝ)
    exact_mod_cast sInf_le ha
  exact lt_of_le_of_lt hleft hta

/-- A live tag is strictly between the endpoints of its cell. -/
theorem tag_lt_cellHi_of_superlevel {e : C(I, ℝ)} {t : I} {h : ℝ}
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) : (t : ℝ) < cellHi e t h := by
  have hmem : t ∈ cellOf e t h := mem_cellOf_self ht hh
  have hopen := isOpen_cellOf e t h
  obtain ⟨a, b, htI, hI⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨0, ht.1⟩ ⟨1, ht.2⟩).mp
      (hopen.mem_nhds hmem)
  obtain ⟨tb, htb, htb'⟩ := exists_between htI.2
  have hb : tb ∈ cellOf e t h := hI ⟨htI.1.trans htb, htb'⟩
  have htbR : (t : ℝ) < (tb : ℝ) := by exact_mod_cast htb
  have hright : (tb : ℝ) ≤ cellHi e t h := by
    change (tb : ℝ) ≤ ((sSup (cellOf e t h) : I) : ℝ)
    exact_mod_cast le_sSup hb
  exact lt_of_lt_of_le htbR hright

/-- Every active tag lies in a cell of strictly positive length. -/
theorem cellLo_lt_cellHi_of_superlevel {e : C(I, ℝ)} {t : I} {h : ℝ}
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    cellLo e t h < cellHi e t h :=
  (cellLo_lt_tag_of_superlevel ht hh).trans (tag_lt_cellHi_of_superlevel ht hh)

/-- Every interior point between the endpoints of an active cell belongs to that cell. -/
theorem mem_cellOf_between_endpoints {e : C(I, ℝ)} {t x : I} {h : ℝ}
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t)
    (hxlo : cellLo e t h < (x : ℝ)) (hxhi : (x : ℝ) < cellHi e t h) :
    x ∈ cellOf e t h := by
  have hne : (cellOf e t h).Nonempty := ⟨t, mem_cellOf_self ht hh⟩
  have hleft : (sInf (cellOf e t h) : I) < x := by exact_mod_cast hxlo
  have hright : x < sSup (cellOf e t h) := by exact_mod_cast hxhi
  obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hne hleft
  obtain ⟨b, hb, hxb⟩ := exists_lt_of_lt_csSup hne hright
  have hord : (cellOf e t h).OrdConnected :=
    isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn
  have hxIcc : x ∈ Set.uIcc a b := by
    rw [Set.uIcc_of_le (le_of_lt (hax.trans hxb))]
    exact ⟨le_of_lt hax, le_of_lt hxb⟩
  exact hord.uIcc_subset ha hb hxIcc

/-- If the open interval between two boundary points lies above the level, and neither boundary
point does, its connected component containing an interior tag is exactly that interval. -/
theorem cellOf_eq_Ioo_of_interval {e : C(I, ℝ)} {t : I} {h : ℝ} {a b : I}
    (ht : t ∈ Set.Ioo a b)
    (hsub : Set.Ioo a b ⊆ {u : I | u ∈ Set.Ioo (0 : I) 1 ∧ h < e u})
    (ha : a ∉ {u : I | u ∈ Set.Ioo (0 : I) 1 ∧ h < e u})
    (hb : b ∉ {u : I | u ∈ Set.Ioo (0 : I) 1 ∧ h < e u}) :
    cellOf e t h = Set.Ioo a b := by
  ext x
  constructor
  · intro hx
    have hxF : x ∈ {u : I | u ∈ Set.Ioo (0 : I) 1 ∧ h < e u} :=
      cellOf_subset_superlevel e t h hx
    have hchar := (mem_cellOf_iff_uIcc_subset e t x h).1 hx
    have hax : a < x := by
      by_contra hnot
      have hxa : x ≤ a := le_of_not_gt hnot
      have hxt : x ≤ t := hxa.trans ht.1.le
      have hat : a ∈ Set.uIcc t x := by
        change a ∈ Set.Icc (min t x) (max t x)
        rw [min_eq_right hxt, max_eq_left hxt]
        exact ⟨hxa, ht.1.le⟩
      exact ha (hchar hat)
    have hxb : x < b := by
      by_contra hnot
      have hbx : b ≤ x := le_of_not_gt hnot
      have htx : t ≤ x := ht.2.le.trans hbx
      have hbt : b ∈ Set.uIcc t x := by
        change b ∈ Set.Icc (min t x) (max t x)
        rw [min_eq_left htx, max_eq_right htx]
        exact ⟨ht.2.le, hbx⟩
      exact hb (hchar hbt)
    exact ⟨hax, hxb⟩
  · intro hx
    have hchar : Set.uIcc t x ⊆
        {u : I | u ∈ Set.Ioo (0 : I) 1 ∧ h < e u} := by
      intro z hz
      have hz' : z ∈ Set.Ioo a b := by
        rw [Set.mem_uIcc] at hz
        rcases hz with hz | hz
        · exact ⟨lt_of_lt_of_le ht.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩
        · exact ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 ht.2⟩
      exact hsub hz'
    exact (mem_cellOf_iff_uIcc_subset e t x h).2 hchar

/-- The endpoint infimum and supremum are the endpoints of an open interval component. -/
theorem cellEndpoints_eq_of_eq_Ioo {e : C(I, ℝ)} {t : I} {h : ℝ} {a b : I}
    (hab : a < b) (hcell : cellOf e t h = Set.Ioo a b) :
    cellLo e t h = (a : ℝ) ∧ cellHi e t h = (b : ℝ) := by
  constructor
  · change ((sInf (cellOf e t h) : I) : ℝ) = (a : ℝ)
    rw [hcell, csInf_Ioo hab]
  · change ((sSup (cellOf e t h) : I) : ℝ) = (b : ℝ)
    rw [hcell, csSup_Ioo hab]

/-- For a live tag, the projected rescaled coordinate is already in the unit interval. -/
theorem childTag_eq_rescaledCoord_of_superlevel {e : C(I, ℝ)} {t : I} {h : ℝ}
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    (childTag e t h : ℝ) =
      ((t : ℝ) - cellLo e t h) / (cellHi e t h - cellLo e t h) := by
  have hwidth := cellLo_lt_cellHi_of_superlevel ht hh
  have hgap : 0 < cellHi e t h - cellLo e t h := sub_pos.mpr hwidth
  have hnum0 : 0 ≤ (t : ℝ) - cellLo e t h := sub_nonneg.mpr (cellLo_le_tag ht hh)
  have hnumle : (t : ℝ) - cellLo e t h ≤ cellHi e t h - cellLo e t h := by
    linarith [tag_le_cellHi ht hh]
  have hcoord0 : 0 ≤ ((t : ℝ) - cellLo e t h) /
      (cellHi e t h - cellLo e t h) := div_nonneg hnum0 hgap.le
  have hcoord1 : ((t : ℝ) - cellLo e t h) /
      (cellHi e t h - cellLo e t h) ≤ 1 :=
    (div_le_one hgap).2 hnumle
  change (Set.projIcc 0 1 zero_le_one
    (((t : ℝ) - cellLo e t h) / (cellHi e t h - cellLo e t h)) : ℝ) = _
  rw [Set.projIcc_of_mem zero_le_one ⟨hcoord0, hcoord1⟩]

/-- The child path is the package-2 sub-excursion on the same cell endpoints. -/
theorem childPath_eq_subExcursion (e : C(I, ℝ)) (t : I) (h : ℝ)
    (hlo : cellLo e t h < cellHi e t h) :
    childPath e t h = LISPowerLaw.subExcursion e
      (sInf (cellOf e t h)) (sSup (cellOf e t h)) hlo h := by
  funext u
  let a : I := sInf (cellOf e t h)
  let c : I := sSup (cellOf e t h)
  have hcomb :
      (1 - (u : ℝ)) * (a : ℝ) + (u : ℝ) * (c : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith [a.2.1, a.2.2, c.2.1, c.2.2, u.2.1, u.2.2]
  simp only [childPath, cellLo, cellHi, LISPowerLaw.subExcursion]
  rw [Set.projIcc_of_mem zero_le_one hcomb]

end LISPowerLaw.Proofs.TagBranching

end
