module

public import LISPowerLaw.Proofs.TaggedLaw.TL1
public import LISPowerLaw.Proofs.TagBranching.CellIntervals

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- A component of an open interval-shaped set is that interval, if its two endpoints are
outside the set. -/
private theorem connectedComponentIn_eq_Ioo {A : Set I} {t a b : I}
    (ht : t ∈ Set.Ioo a b) (hsub : Set.Ioo a b ⊆ A)
    (ha : a ∉ A) (hb : b ∉ A) :
    connectedComponentIn A t = Set.Ioo a b := by
  ext x
  constructor
  · intro hx
    have hxA : x ∈ A := connectedComponentIn_subset A t hx
    have htA : t ∈ A := hsub ht
    have hord : (connectedComponentIn A t).OrdConnected :=
      isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn
    have hax : a < x := by
      by_contra hnot
      have hxa : x ≤ a := le_of_not_gt hnot
      have hat : a ∈ Set.uIcc t x := by
        rw [Set.uIcc_of_ge (hxa.trans ht.1.le)]
        exact ⟨hxa, ht.1.le⟩
      exact ha (connectedComponentIn_subset A t
        (hord.uIcc_subset (mem_connectedComponentIn htA) hx hat))
    have hxb : x < b := by
      by_contra hnot
      have hbx : b ≤ x := le_of_not_gt hnot
      have htb : t ≤ x := ht.2.le.trans hbx
      have hbt : b ∈ Set.uIcc t x := by
        rw [Set.uIcc_of_le htb]
        exact ⟨ht.2.le, hbx⟩
      exact hb (connectedComponentIn_subset A t
        (hord.uIcc_subset (mem_connectedComponentIn htA) hx hbt))
    exact ⟨hax, hxb⟩
  · intro hx
    have hseg : Set.uIcc t x ⊆ A := by
      intro z hz
      have hz' : z ∈ Set.Ioo a b := by
        rw [Set.mem_uIcc] at hz
        rcases hz with hz | hz
        · exact ⟨lt_of_lt_of_le ht.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩
        · exact ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 ht.2⟩
      exact hsub hz'
    exact isPreconnected_uIcc.subset_connectedComponentIn Set.left_mem_uIcc hseg
      Set.right_mem_uIcc

/-- The left endpoint of a live tagged cell cannot itself lie in the corresponding superlevel
set when it is an interior point. -/
private theorem cellLo_not_superlevel {e : C(I, ℝ)} {t : I} {h : ℝ}
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t)
    (hc : (TagBranching.cellLo e t h : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ h < e ⟨TagBranching.cellLo e t h, ⟨le_of_lt hc.1, le_of_lt hc.2⟩⟩ := by
  intro hhc
  let c : I := sInf (TagBranching.cellOf e t h)
  have hct : c < t := by
    change TagBranching.cellLo e t h < (t : ℝ)
    exact TagBranching.cellLo_lt_tag_of_superlevel ht hh
  have hnot : c ∉ TagBranching.cellOf e t h := by
    rw [TagBranching.cellOf_eq_Ioo_cellEndpoints ht hh]
    simp [c, TagBranching.cellLo]
  have hseg : Set.uIcc t c ⊆
      {u : I | u ∈ Set.Ioo (0 : I) 1 ∧ h < e u} := by
    intro z hz
    have hz' : z ∈ Set.Icc c t := by
      rw [Set.uIcc_of_ge hct.le] at hz
      exact hz
    by_cases hzc : z = c
    · subst z
      exact ⟨by exact_mod_cast hc, hhc⟩
    · have hcz : c < z := lt_of_le_of_ne hz'.1 (Ne.symm hzc)
      have hzt : (z : ℝ) < TagBranching.cellHi e t h := by
        exact lt_of_le_of_lt hz'.2 (TagBranching.tag_lt_cellHi_of_superlevel ht hh)
      have hzCell : z ∈ TagBranching.cellOf e t h :=
        (TagBranching.mem_cellOf_iff_between_endpoints ht hh).2
          ⟨by exact_mod_cast hcz, by exact_mod_cast hzt⟩
      exact TagBranching.cellOf_subset_superlevel e t h hzCell
  have hcCell : c ∈ TagBranching.cellOf e t h :=
    (TagBranching.mem_cellOf_iff_uIcc_subset e t c h).2 hseg
  exact hnot hcCell

/-- The right endpoint of a live tagged cell cannot itself lie in the corresponding superlevel
set when it is an interior point. -/
private theorem cellHi_not_superlevel {e : C(I, ℝ)} {t : I} {h : ℝ}
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t)
    (hc : (TagBranching.cellHi e t h : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ h < e ⟨TagBranching.cellHi e t h, ⟨le_of_lt hc.1, le_of_lt hc.2⟩⟩ := by
  intro hhc
  let c : I := sSup (TagBranching.cellOf e t h)
  have htc : t < c := by
    change (t : ℝ) < TagBranching.cellHi e t h
    exact TagBranching.tag_lt_cellHi_of_superlevel ht hh
  have hnot : c ∉ TagBranching.cellOf e t h := by
    rw [TagBranching.cellOf_eq_Ioo_cellEndpoints ht hh]
    simp [c, TagBranching.cellHi]
  have hseg : Set.uIcc t c ⊆
      {u : I | u ∈ Set.Ioo (0 : I) 1 ∧ h < e u} := by
    intro z hz
    have hz' : z ∈ Set.Icc t c := by
      rw [Set.uIcc_of_le htc.le] at hz
      exact hz
    by_cases hzc : z = c
    · subst z
      exact ⟨by exact_mod_cast hc, hhc⟩
    · have hcz : (TagBranching.cellLo e t h : ℝ) < (z : ℝ) := by
        exact lt_of_lt_of_le (TagBranching.cellLo_lt_tag_of_superlevel ht hh)
          (by exact_mod_cast hz'.1)
      have hzt : (z : ℝ) < TagBranching.cellHi e t h := by
        have : z < c := lt_of_le_of_ne hz'.2 hzc
        exact_mod_cast this
      have hzCell : z ∈ TagBranching.cellOf e t h :=
        (TagBranching.mem_cellOf_iff_between_endpoints ht hh).2 ⟨hcz, hzt⟩
      exact TagBranching.cellOf_subset_superlevel e t h hzCell
  have hcCell : c ∈ TagBranching.cellOf e t h :=
    (TagBranching.mem_cellOf_iff_uIcc_subset e t c h).2 hseg
  exact hnot hcCell

private theorem taggedFragmentLength_cellWidth (e : C(I, ℝ)) (t : I) (h : ℝ)
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    taggedFragmentLength e t h = TagBranching.cellHi e t h - TagBranching.cellLo e t h := by
  have hwidth := TagBranching.cellLo_lt_cellHi_of_superlevel ht hh
  have hcell := TagBranching.cellOf_eq_Ioo_cellEndpoints ht hh
  change ((volume : Measure I) (taggedCell e t h)).toReal = _
  rw [← TagBranching.cellOf_eq_taggedCell, hcell, unitInterval.volume_Ioo]
  norm_num [ENNReal.toReal_ofReal, sub_nonneg.mpr hwidth.le]

private theorem childLevel_iff (e : C(I, ℝ)) (t : I) (τ r : ℝ)
    (hwidth : 0 < TagBranching.cellHi e t τ - TagBranching.cellLo e t τ)
    (hlen : taggedFragmentLength e t τ =
      TagBranching.cellHi e t τ - TagBranching.cellLo e t τ) (u : I) :
    r / Real.sqrt (taggedFragmentLength e t τ) < TagBranching.childPath e t τ u ↔
      τ + r < e (Set.projIcc 0 1 zero_le_one
        ((1 - (u : ℝ)) * TagBranching.cellLo e t τ +
          (u : ℝ) * TagBranching.cellHi e t τ)) := by
  rw [hlen]
  unfold TagBranching.childPath
  rw [div_lt_div_iff_of_pos_right (Real.sqrt_pos.2 hwidth)]
  constructor <;> intro h <;> linarith

/-- Brownian-scaling identity of the tagged fragment above a living height `τ`. -/
theorem taggedFragmentLength_add_eq_mul_child (e : C(I, ℝ))
    (hpos : ∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < e u) (t : I) (ht : t ∈ Set.Ioo (0 : I) 1)
    (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ : τ < e t) (r : ℝ) (hr : 0 ≤ r) :
    taggedFragmentLength e t (τ + r) =
      taggedFragmentLength e t τ *
        ((volume : Measure I) (connectedComponentIn
          {u : I | u ∈ Set.Ioo (0 : I) 1 ∧
            r / Real.sqrt (taggedFragmentLength e t τ) < TagBranching.childPath e t τ u}
          (TagBranching.childTag e t τ))).toReal := by
  have _hpos_tag := hpos t ht
  let a : ℝ := TagBranching.cellLo e t τ
  let b : ℝ := TagBranching.cellHi e t τ
  let w : ℝ := b - a
  have _hlevel_nonneg : 0 ≤ τ + r := add_nonneg hτ0 hr
  have hw : 0 < w := by
    dsimp [w, a, b]
    exact sub_pos.mpr (TagBranching.cellLo_lt_cellHi_of_superlevel ht hτ)
  have hlen0 : taggedFragmentLength e t τ = w := by
    simpa [w, a, b] using taggedFragmentLength_cellWidth e t τ ht hτ
  have htagcoord := TagBranching.childTag_eq_rescaledCoord_of_superlevel ht hτ
  have htagmap : (1 - (TagBranching.childTag e t τ : ℝ)) * a +
      (TagBranching.childTag e t τ : ℝ) * b = (t : ℝ) := by
    calc
      _ = a + (TagBranching.childTag e t τ : ℝ) * w := by
        dsimp [w]
        ring
      _ = a + ((t : ℝ) - a) / w * w := by
        have htagcoord' : (TagBranching.childTag e t τ : ℝ) = ((t : ℝ) - a) / w := by
          simpa [a, b, w] using htagcoord
        rw [htagcoord']
      _ = (t : ℝ) := by
        field_simp [ne_of_gt hw]
        ring
  by_cases hlive : τ + r < e t
  · let c : ℝ := TagBranching.cellLo e t (τ + r)
    let d : ℝ := TagBranching.cellHi e t (τ + r)
    let u₀v : ℝ := (c - a) / w
    let u₁v : ℝ := (d - a) / w
    have hlen1 : taggedFragmentLength e t (τ + r) = d - c := by
      simpa [c, d] using taggedFragmentLength_cellWidth e t (τ + r) ht hlive
    have hcd : c < d := by
      dsimp [c, d]
      exact TagBranching.cellLo_lt_cellHi_of_superlevel ht hlive
    have hmono := TagBranching.cell_endpoints_mono_level e t
      (h₁ := τ) (h₂ := τ + r) (le_add_of_nonneg_right hr)
    have hac : a ≤ c := by
      simpa [a, c] using hmono.1
    have hdb : d ≤ b := by
      simpa [b, d] using hmono.2
    have ha0 : 0 ≤ a := by
      change (0 : ℝ) ≤ ((sInf (TagBranching.cellOf e t τ) : I) : ℝ)
      exact_mod_cast (bot_le : (0 : I) ≤ sInf (TagBranching.cellOf e t τ))
    have hb1 : b ≤ 1 := by
      change ((sSup (TagBranching.cellOf e t τ) : I) : ℝ) ≤ 1
      exact_mod_cast (le_top : sSup (TagBranching.cellOf e t τ) ≤ (1 : I))
    have hc0 : 0 ≤ c := by
      change (0 : ℝ) ≤ ((sInf (TagBranching.cellOf e t (τ + r)) : I) : ℝ)
      exact_mod_cast (bot_le : (0 : I) ≤ sInf (TagBranching.cellOf e t (τ + r)))
    have hd1 : d ≤ 1 := by
      change ((sSup (TagBranching.cellOf e t (τ + r)) : I) : ℝ) ≤ 1
      exact_mod_cast (le_top : sSup (TagBranching.cellOf e t (τ + r)) ≤ (1 : I))
    have hu₀ : 0 ≤ u₀v ∧ u₀v ≤ 1 := by
      constructor
      · change 0 ≤ (c - a) / w
        exact div_nonneg (sub_nonneg.mpr hac) hw.le
      · change (c - a) / w ≤ 1
        rw [div_le_one hw]
        have hcb : c ≤ b := (le_of_lt hcd).trans hdb
        simpa [w] using sub_le_sub_right hcb a
    have hu₁ : 0 ≤ u₁v ∧ u₁v ≤ 1 := by
      constructor
      · change 0 ≤ (d - a) / w
        exact div_nonneg (sub_nonneg.mpr (le_trans hac hcd.le)) hw.le
      · change (d - a) / w ≤ 1
        rw [div_le_one hw]
        simpa [w] using sub_le_sub_right hdb a
    let u₀ : I := ⟨u₀v, hu₀⟩
    let u₁ : I := ⟨u₁v, hu₁⟩
    have hu₀u₁ : u₀ < u₁ := by
      change (c - a) / w < (d - a) / w
      exact (div_lt_div_iff_of_pos_right hw).2 (sub_lt_sub_right hcd a)
    have htag_between : TagBranching.childTag e t τ ∈ Set.Ioo u₀ u₁ := by
      have hct := TagBranching.cellLo_lt_tag_of_superlevel ht hlive
      have htd := TagBranching.tag_lt_cellHi_of_superlevel ht hlive
      have htagcoord' : (TagBranching.childTag e t τ : ℝ) = ((t : ℝ) - a) / w := by
        simpa [a, b, w] using htagcoord
      rw [Set.mem_Ioo]
      constructor
      · change (c - a) / w < (TagBranching.childTag e t τ : ℝ)
        rw [htagcoord']
        exact (div_lt_div_iff_of_pos_right hw).2 (sub_lt_sub_right hct a)
      · change (TagBranching.childTag e t τ : ℝ) < (d - a) / w
        rw [htagcoord']
        exact (div_lt_div_iff_of_pos_right hw).2 (sub_lt_sub_right htd a)
    have hmap (u : I) :
        (1 - (u : ℝ)) * a + (u : ℝ) * b = a + (u : ℝ) * w := by
      dsimp [w]
      ring
    have hmap₀ : (1 - (u₀ : ℝ)) * a + (u₀ : ℝ) * b = c := by
      calc
        _ = a + (u₀ : ℝ) * w := hmap u₀
        _ = a + ((c - a) / w) * w := by simp [u₀, u₀v]
        _ = c := by field_simp [ne_of_gt hw]; ring
    have hmap₁ : (1 - (u₁ : ℝ)) * a + (u₁ : ℝ) * b = d := by
      calc
        _ = a + (u₁ : ℝ) * w := hmap u₁
        _ = a + ((d - a) / w) * w := by simp [u₁, u₁v]
        _ = d := by field_simp [ne_of_gt hw]; ring
    let T : Set I := {u : I | u ∈ Set.Ioo (0 : I) 1 ∧
      r / Real.sqrt (taggedFragmentLength e t τ) < TagBranching.childPath e t τ u}
    have hsub : Set.Ioo u₀ u₁ ⊆ T := by
      intro u hu
      have hu₀u : u₀v < (u : ℝ) := by exact_mod_cast hu.1
      have huu₁ : (u : ℝ) < u₁v := by exact_mod_cast hu.2
      have hlow : c - a < (u : ℝ) * w := (div_lt_iff₀ hw).mp (by
        simpa [u₀v] using hu₀u)
      have hhigh : (u : ℝ) * w < d - a := (lt_div_iff₀ hw).mp (by
        simpa [u₁v] using huu₁)
      have hψ : c < (1 - (u : ℝ)) * a + (u : ℝ) * b ∧
          (1 - (u : ℝ)) * a + (u : ℝ) * b < d := by
        rw [hmap]
        exact ⟨sub_lt_iff_lt_add'.mp hlow, lt_sub_iff_add_lt'.mp hhigh⟩
      have hu01 : u ∈ Set.Ioo (0 : I) 1 := by
        constructor
        · exact lt_of_le_of_lt (by exact_mod_cast u₀.property.1) hu.1
        · exact lt_of_lt_of_le hu.2 (by exact_mod_cast u₁.property.2)
      have hψmem : (1 - (u : ℝ)) * a + (u : ℝ) * b ∈ Set.Icc (0 : ℝ) 1 := by
        exact ⟨hc0.trans hψ.1.le, hψ.2.le.trans hd1⟩
      have hproj : Set.projIcc 0 1 zero_le_one
          ((1 - (u : ℝ)) * a + (u : ℝ) * b) =
            ⟨(1 - (u : ℝ)) * a + (u : ℝ) * b, hψmem⟩ :=
        Set.projIcc_of_mem zero_le_one hψmem
      have hparent :
          (⟨(1 - (u : ℝ)) * a + (u : ℝ) * b, hψmem⟩ : I) ∈
            TagBranching.cellOf e t (τ + r) := by
        rw [TagBranching.cellOf_eq_Ioo_cellEndpoints ht hlive]
        exact ⟨by exact_mod_cast hψ.1, by exact_mod_cast hψ.2⟩
      have hsuper := TagBranching.cellOf_subset_superlevel e t (τ + r) hparent
      have hsuper' := hsuper.2
      rw [← hproj] at hsuper'
      have huLevel := (childLevel_iff e t τ r hw hlen0 u).2 hsuper'
      exact ⟨hu01, huLevel⟩
    have hmap_interior (u : I) (hu : u ∈ Set.Ioo (0 : I) 1) :
        (1 - (u : ℝ)) * a + (u : ℝ) * b ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [hmap]
      have hlt : (u : ℝ) * w < b - a := mul_lt_of_lt_one_left hw hu.2
      exact ⟨add_pos_of_nonneg_of_pos ha0 (mul_pos hu.1 hw),
        (lt_sub_iff_add_lt'.mp hlt).trans_le hb1⟩
    have hleft : u₀ ∉ T := by
      intro hu
      have hcInterior : c ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [← hmap₀]
        exact hmap_interior u₀ hu.1
      have hcNot := cellLo_not_superlevel ht hlive hcInterior
      have hcIcc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hcInterior.1.le, hcInterior.2.le⟩
      have hproj : Set.projIcc 0 1 zero_le_one
          ((1 - (u₀ : ℝ)) * a + (u₀ : ℝ) * b) = ⟨c, hcIcc⟩ := by
        rw [hmap₀]
        exact Set.projIcc_of_mem zero_le_one hcIcc
      have hbad := (childLevel_iff e t τ r hw hlen0 u₀).1 hu.2
      rw [hproj] at hbad
      exact (hcNot hbad).elim
    have hright : u₁ ∉ T := by
      intro hu
      have hdInterior : d ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [← hmap₁]
        exact hmap_interior u₁ hu.1
      have hdNot := cellHi_not_superlevel ht hlive hdInterior
      have hdIcc : d ∈ Set.Icc (0 : ℝ) 1 := ⟨hdInterior.1.le, hdInterior.2.le⟩
      have hproj : Set.projIcc 0 1 zero_le_one
          ((1 - (u₁ : ℝ)) * a + (u₁ : ℝ) * b) = ⟨d, hdIcc⟩ := by
        rw [hmap₁]
        exact Set.projIcc_of_mem zero_le_one hdIcc
      have hbad := (childLevel_iff e t τ r hw hlen0 u₁).1 hu.2
      rw [hproj] at hbad
      exact (hdNot hbad).elim
    have hcomp : connectedComponentIn T (TagBranching.childTag e t τ) =
        Set.Ioo u₀ u₁ :=
      connectedComponentIn_eq_Ioo htag_between hsub hleft hright
    rw [hcomp, unitInterval.volume_Ioo]
    rw [hlen1, hlen0]
    have hnorm : (u₁ : ℝ) - (u₀ : ℝ) = (d - c) / w := by
      dsimp [u₀, u₁, u₀v, u₁v]
      ring
    rw [hnorm]
    have hquot : 0 ≤ (d - c) / w := div_nonneg (sub_nonneg.mpr hcd.le) hw.le
    rw [ENNReal.toReal_ofReal hquot]
    field_simp [ne_of_gt hw]
  · have hzero : taggedFragmentLength e t (τ + r) = 0 := by
      unfold taggedFragmentLength
      have hempty : taggedCell e t (τ + r) = ∅ := by
        apply connectedComponentIn_eq_empty
        intro hx
        exact not_lt_of_ge (le_of_not_gt hlive) hx.2
      rw [hempty]
      simp
    have hchildEmpty : connectedComponentIn
        {u : I | u ∈ Set.Ioo (0 : I) 1 ∧
          r / Real.sqrt (taggedFragmentLength e t τ) < TagBranching.childPath e t τ u}
        (TagBranching.childTag e t τ) = ∅ := by
      apply connectedComponentIn_eq_empty
      intro hx
      have hbad := (childLevel_iff e t τ r hw hlen0 (TagBranching.childTag e t τ)).1 hx.2
      have hprojTag : Set.projIcc 0 1 zero_le_one
          ((1 - (TagBranching.childTag e t τ : ℝ)) * a +
            (TagBranching.childTag e t τ : ℝ) * b) = t := by
        rw [htagmap]
        exact Set.projIcc_of_mem zero_le_one t.property
      rw [hprojTag] at hbad
      exact not_lt_of_ge (le_of_not_gt hlive) hbad
    rw [hzero, hchildEmpty]
    simp

end LISPowerLaw.Proofs.TaggedLaw

end
