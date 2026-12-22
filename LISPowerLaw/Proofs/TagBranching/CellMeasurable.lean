module

public import LISPowerLaw.Proofs.TagBranching.CellGeometry
public import LISPowerLaw.Proofs.ExcursionRegularity.Split

/-! Measurability of membership in a tagged open superlevel component. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

private noncomputable def segmentParam (t v : I) : C(I, I) :=
  LISPowerLaw.Proofs.ExcursionRegularity.affineIntervalParam (min t v) (max t v)

private theorem segmentParam_range (t v : I) :
    Set.range (segmentParam t v) = Set.uIcc t v := by
  let a := min t v
  let b := max t v
  have hab : a ≤ b := min_le_max
  have hIcc : Set.uIcc t v = Set.Icc a b := by
    rcases le_total t v with htv | hvt
    · rw [Set.uIcc_of_le htv]
      simp [a, b, min_eq_left htv, max_eq_right htv]
    · rw [Set.uIcc_comm, Set.uIcc_of_le hvt]
      simp [a, b, min_eq_right hvt, max_eq_left hvt]
  rw [segmentParam, hIcc]
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    have hs := LISPowerLaw.Proofs.ExcursionRegularity.affineIntervalParam_bounds a b s hab
    simpa only [Set.mem_Icc] using hs
  · intro hx
    have hax : (a : ℝ) ≤ (x : ℝ) := hx.1
    have hxb : (x : ℝ) ≤ (b : ℝ) := hx.2
    by_cases hab' : (a : ℝ) < (b : ℝ)
    · obtain ⟨s, hs⟩ :=
        LISPowerLaw.Proofs.ExcursionRegularity.exists_affineIntervalParam_eq a b x hab' hax hxb
      exact ⟨s, hs⟩
    · have habEq : a = b := Subtype.ext
        (le_antisymm (by exact_mod_cast hab) (not_lt.mp hab'))
      subst b
      have hxb' : (x : ℝ) ≤ (a : ℝ) := by simpa [habEq] using hxb
      have hxEq : x = a := Subtype.ext (le_antisymm hxb' hax)
      subst x
      refine ⟨0, ?_⟩
      apply Subtype.ext
      simp [LISPowerLaw.Proofs.ExcursionRegularity.affineIntervalParam, a]

private theorem continuous_segmentParam :
    Continuous fun p : I × I => segmentParam p.1 p.2 := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply Continuous.subtype_mk
  fun_prop

private noncomputable def segmentPath (z : C(I, ℝ) × I × I) : C(I, ℝ) :=
  z.1.comp (segmentParam z.2.1 z.2.2)

private theorem continuous_segmentPath : Continuous segmentPath := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hparam : Continuous fun z : (C(I, ℝ) × I × I) × I =>
      segmentParam z.1.2.1 z.1.2.2 z.2 := by
    apply Continuous.subtype_mk
    fun_prop
  exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk hparam)

private noncomputable def segmentArgmin (z : C(I, ℝ) × I × I) : I :=
  segmentParam z.2.1 z.2.2
    (LISPowerLaw.firstArgmin (segmentPath z))

private theorem measurable_segmentArgmin : Measurable segmentArgmin := by
  have hu : Measurable fun z : C(I, ℝ) × I × I => segmentParam z.2.1 z.2.2 := by
    exact continuous_segmentParam.measurable.comp (by fun_prop)
  have hpath : Measurable segmentPath := continuous_segmentPath.measurable
  have hm : Measurable fun z : C(I, ℝ) × I × I =>
      LISPowerLaw.firstArgmin (segmentPath z) :=
    LISPowerLaw.Brownian.measurable_firstArgmin.comp hpath
  exact continuous_eval.measurable.comp (hu.prodMk hm)

private theorem segmentArgmin_mem {e : C(I, ℝ)} {t v : I} :
    segmentArgmin (e, t, v) ∈ Set.uIcc t v := by
  rw [← segmentParam_range]
  exact ⟨LISPowerLaw.firstArgmin (segmentPath (e, t, v)), rfl⟩

private theorem segmentArgmin_minimum (e : C(I, ℝ)) (t v : I) {x : I}
    (hx : x ∈ Set.uIcc t v) : e (segmentArgmin (e, t, v)) ≤ e x := by
  obtain ⟨s, hs⟩ := (segmentParam_range t v).symm.subset hx
  have hmin := LISPowerLaw.Proofs.ExcursionRegularity.firstArgmin_is_minimum
    (segmentPath (e, t, v)) s
  change e (segmentParam t v (LISPowerLaw.firstArgmin (segmentPath (e, t, v)))) ≤ e x
  rw [← hs]
  exact hmin

private theorem mem_cellOf_iff_segmentMinimum (e : C(I, ℝ)) (t v : I) (h : ℝ) :
    v ∈ cellOf e t h ↔
      t ∈ Set.Ioo (0 : I) 1 ∧ v ∈ Set.Ioo (0 : I) 1 ∧
        h < e (segmentArgmin (e, t, v)) := by
  rw [mem_cellOf_iff_uIcc_subset]
  constructor
  · intro hall
    have ht := hall Set.left_mem_uIcc
    have hv := hall Set.right_mem_uIcc
    have hmin := hall (segmentArgmin_mem (e := e) (t := t) (v := v))
    exact ⟨ht.1, hv.1, hmin.2⟩
  · rintro ⟨ht, hv, hmin⟩ x hx
    have hvalue : e (segmentArgmin (e, t, v)) ≤ e x :=
      segmentArgmin_minimum e t v hx
    have hseg : Set.uIcc t v ⊆ Set.Ioo (0 : I) 1 :=
      (segment_subset_Ioo_iff t v).mpr ⟨ht, hv⟩
    exact ⟨hseg hx, lt_of_lt_of_le hmin hvalue⟩
where
  segment_subset_Ioo_iff (t v : I) :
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

/-- The event that a point lies in the component of a tagged open superlevel set is measurable
jointly in the continuous path, tag, level, and evaluation point. -/
theorem measurableSet_mem_cellOf :
    MeasurableSet {z : C(I, ℝ) × I × ℝ × I | z.2.2.2 ∈ cellOf z.1 z.2.1 z.2.2.1} := by
  have hsel := measurable_segmentArgmin
  have heval : Measurable fun z : C(I, ℝ) × I × ℝ × I =>
      z.1 (segmentArgmin (z.1, z.2.1, z.2.2.2)) := by
    exact continuous_eval.measurable.comp
      (measurable_fst.prodMk (hsel.comp (by fun_prop)))
  have htag : MeasurableSet {z : C(I, ℝ) × I × ℝ × I |
      z.2.1 ∈ Set.Ioo (0 : I) 1} := by
    exact measurableSet_preimage (by fun_prop) isOpen_Ioo.measurableSet
  have hx : MeasurableSet {z : C(I, ℝ) × I × ℝ × I |
      z.2.2.2 ∈ Set.Ioo (0 : I) 1} := by
    exact measurableSet_preimage (by fun_prop) isOpen_Ioo.measurableSet
  have hlevel : MeasurableSet {z : C(I, ℝ) × I × ℝ × I |
      z.2.2.1 < z.1 (segmentArgmin (z.1, z.2.1, z.2.2.2))} :=
    measurableSet_lt (by fun_prop) heval
  rw [show {z : C(I, ℝ) × I × ℝ × I |
      z.2.2.2 ∈ cellOf z.1 z.2.1 z.2.2.1} =
      {z | z.2.1 ∈ Set.Ioo (0 : I) 1 ∧ z.2.2.2 ∈ Set.Ioo (0 : I) 1 ∧
        z.2.2.1 < z.1 (segmentArgmin (z.1, z.2.1, z.2.2.2))} by
      ext z
      exact mem_cellOf_iff_segmentMinimum z.1 z.2.1 z.2.2.2 z.2.2.1]
  exact htag.inter (hx.inter hlevel)

/-- The projection of a rational into the unit interval, used to enumerate cell points. -/
noncomputable def rationalUnitPoint (q : ℚ) : I :=
  Set.projIcc 0 1 zero_le_one (q : ℝ)

/-- Countable rational infimum for the left endpoint of an active tagged cell. -/
noncomputable def rationalCellLo (e : C(I, ℝ)) (t : I) (h : ℝ) : ℝ≥0∞ :=
  by
    classical
    exact ⨅ q : ℚ,
      if (0 < q ∧ q < 1) ∧ rationalUnitPoint q ∈ cellOf e t h then
        ENNReal.ofReal q else 1

/-- Countable rational supremum for the right endpoint of an active tagged cell. -/
noncomputable def rationalCellHi (e : C(I, ℝ)) (t : I) (h : ℝ) : ℝ≥0∞ :=
  by
    classical
    exact ⨆ q : ℚ,
      if (0 < q ∧ q < 1) ∧ rationalUnitPoint q ∈ cellOf e t h then
        ENNReal.ofReal q else 0

private theorem measurableSet_rationalPoint_mem_cell : ∀ q : ℚ,
    MeasurableSet {z : C(I, ℝ) × I × ℝ |
      rationalUnitPoint q ∈ cellOf z.1 z.2.1 z.2.2} := by
  intro q
  have hm : Measurable (fun z : C(I, ℝ) × I × ℝ =>
      (z.1, z.2.1, z.2.2, rationalUnitPoint q)) := by fun_prop
  exact measurableSet_mem_cellOf.preimage hm

/-- The rational lower-endpoint approximation is measurable in path, tag, and level. -/
theorem measurable_rationalCellLo :
    Measurable (fun z : C(I, ℝ) × I × ℝ => rationalCellLo z.1 z.2.1 z.2.2) := by
  classical
  unfold rationalCellLo
  apply Measurable.iInf
  intro q
  by_cases hq : 0 < q ∧ q < 1
  · have hmem := measurableSet_rationalPoint_mem_cell q
    have hset : MeasurableSet {z : C(I, ℝ) × I × ℝ |
        rationalUnitPoint q ∈ cellOf z.1 z.2.1 z.2.2} := hmem
    simpa [hq] using (Measurable.ite hset measurable_const measurable_const)
  · simp [hq]

/-- The rational upper-endpoint approximation is measurable in path, tag, and level. -/
theorem measurable_rationalCellHi :
    Measurable (fun z : C(I, ℝ) × I × ℝ => rationalCellHi z.1 z.2.1 z.2.2) := by
  classical
  unfold rationalCellHi
  apply Measurable.iSup
  intro q
  by_cases hq : 0 < q ∧ q < 1
  · have hmem := measurableSet_rationalPoint_mem_cell q
    have hset : MeasurableSet {z : C(I, ℝ) × I × ℝ |
        rationalUnitPoint q ∈ cellOf z.1 z.2.1 z.2.2} := hmem
    simpa [hq] using (Measurable.ite hset measurable_const measurable_const)
  · simp [hq]

/-- On a live tag, the countable rational infimum is the exact left endpoint of its open cell. -/
theorem rationalCellLo_eq_of_active (e : C(I, ℝ)) (t : I) (h : ℝ)
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    rationalCellLo e t h = ENNReal.ofReal (cellLo e t h) := by
  classical
  have hlo0 : 0 ≤ cellLo e t h := by
    change (0 : ℝ) ≤ ((sInf (cellOf e t h) : I) : ℝ)
    exact_mod_cast (show (0 : I) ≤ sInf (cellOf e t h) from
      (sInf (cellOf e t h)).property.1)
  have hlo1 : cellLo e t h ≤ 1 := by
    change ((sInf (cellOf e t h) : I) : ℝ) ≤ 1
    exact_mod_cast (le_top : sInf (cellOf e t h) ≤ (1 : I))
  have hhi1 : cellHi e t h ≤ 1 := by
    change ((sSup (cellOf e t h) : I) : ℝ) ≤ 1
    exact_mod_cast (le_top : sSup (cellOf e t h) ≤ (1 : I))
  have hwidth := cellLo_lt_cellHi_of_superlevel ht hh
  apply le_antisymm
  · by_contra hnot
    have hstrict : ENNReal.ofReal (cellLo e t h) < rationalCellLo e t h :=
      lt_of_not_ge hnot
    have hXle : rationalCellLo e t h ≤ 1 := by
      have hle := iInf_le (fun q : ℚ =>
        if (0 < q ∧ q < 1) ∧ rationalUnitPoint q ∈ cellOf e t h then
          ENNReal.ofReal q else 1) 2
      have hfalse : ¬ ((0 < (2 : ℚ) ∧ (2 : ℚ) < 1) ∧
          rationalUnitPoint 2 ∈ cellOf e t h) := by norm_num
      simpa [rationalCellLo, hfalse] using hle
    have hXtop : rationalCellLo e t h ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hXle (by norm_num))
    have hreal : cellLo e t h < (rationalCellLo e t h).toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal hlo0 hXtop).mp hstrict
    have hbetween : cellLo e t h <
        min (rationalCellLo e t h).toReal (cellHi e t h) := lt_min hreal hwidth
    obtain ⟨q, hlow, hhigh⟩ := exists_rat_btwn hbetween
    have hq0 : (0 : ℝ) < q := by linarith [hlo0]
    have hq1 : (q : ℝ) < 1 :=
      lt_of_lt_of_le hhigh ((min_le_right _ _ :
        min (rationalCellLo e t h).toReal (cellHi e t h) ≤ cellHi e t h).trans hhi1)
    have hqle : (q : ℝ) ≤ 1 := hq1.le
    let x : I := ⟨q, ⟨by exact_mod_cast hq0.le, by exact_mod_cast hqle⟩⟩
    have hqx : (rationalUnitPoint q : ℝ) = q := by
      dsimp [rationalUnitPoint]
      rw [Set.projIcc_of_mem zero_le_one x.property]
    have hxmem : x ∈ cellOf e t h := by
      apply mem_cellOf_between_endpoints ht hh
      · change cellLo e t h < (q : ℝ)
        exact hlow
      · change (q : ℝ) < cellHi e t h
        exact lt_of_lt_of_le hhigh (min_le_right _ _)
    have hpoint : rationalUnitPoint q = x := Subtype.ext hqx
    have hqcond : (0 < q ∧ q < 1) ∧ rationalUnitPoint q ∈ cellOf e t h :=
      ⟨⟨by exact_mod_cast hq0, by exact_mod_cast hq1⟩, by rw [hpoint]; exact hxmem⟩
    have hle := iInf_le (fun q : ℚ =>
      if (0 < q ∧ q < 1) ∧ rationalUnitPoint q ∈ cellOf e t h then
        ENNReal.ofReal q else 1) q
    have hle' : rationalCellLo e t h ≤ ENNReal.ofReal q := by
      simpa [rationalCellLo, hqcond] using hle
    have hqX : ENNReal.ofReal q < rationalCellLo e t h :=
      (ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt hq0) hXtop).2
        (lt_of_lt_of_le hhigh (min_le_left _ _))
    exact (not_lt_of_ge hle') hqX
  · apply le_iInf
    intro q
    by_cases hq : (0 < q ∧ q < 1) ∧ rationalUnitPoint q ∈ cellOf e t h
    · have hle : cellLo e t h ≤ (rationalUnitPoint q : ℝ) := by
        change ((sInf (cellOf e t h) : I) : ℝ) ≤ _
        exact_mod_cast sInf_le hq.2
      have hqpoint : (rationalUnitPoint q : ℝ) = q := by
        dsimp [rationalUnitPoint]
        have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast hq.1.1.le
        have hq1 : q ≤ 1 := by exact_mod_cast hq.1.2.le
        let x : I := ⟨q, ⟨by exact_mod_cast hq0, by exact_mod_cast hq1⟩⟩
        rw [Set.projIcc_of_mem zero_le_one x.property]
      rw [hqpoint] at hle
      have hterm :
          (if (0 < q ∧ q < 1) ∧ rationalUnitPoint q ∈ cellOf e t h then
            ENNReal.ofReal q else 1) = ENNReal.ofReal q := by simp [hq]
      rw [hterm]
      exact ENNReal.ofReal_le_ofReal hle
    · have hterm :
          (if (0 < q ∧ q < 1) ∧ rationalUnitPoint q ∈ cellOf e t h then
            ENNReal.ofReal q else 1) = 1 := by simp [hq]
      rw [hterm]
      exact le_trans (ENNReal.ofReal_le_ofReal hlo1) (by norm_num)

/-- On a live tag, the countable rational supremum is the exact right endpoint of its open
cell. -/
theorem rationalCellHi_eq_of_active (e : C(I, ℝ)) (t : I) (h : ℝ)
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    rationalCellHi e t h = ENNReal.ofReal (cellHi e t h) := by
  classical
  have hlo0 : 0 ≤ cellLo e t h := by
    change (0 : ℝ) ≤ ((sInf (cellOf e t h) : I) : ℝ)
    exact_mod_cast (show (0 : I) ≤ sInf (cellOf e t h) from
      (sInf (cellOf e t h)).property.1)
  have hhi0 : 0 ≤ cellHi e t h := by
    change (0 : ℝ) ≤ ((sSup (cellOf e t h) : I) : ℝ)
    exact_mod_cast (show (0 : I) ≤ sSup (cellOf e t h) from
      (sSup (cellOf e t h)).property.1)
  have hhi1 : cellHi e t h ≤ 1 := by
    change ((sSup (cellOf e t h) : I) : ℝ) ≤ 1
    exact_mod_cast (le_top : sSup (cellOf e t h) ≤ (1 : I))
  have hwidth := cellLo_lt_cellHi_of_superlevel ht hh
  apply le_antisymm
  · apply iSup_le
    intro q
    by_cases hq : (0 < q ∧ q < 1) ∧ rationalUnitPoint q ∈ cellOf e t h
    · have hle : (rationalUnitPoint q : ℝ) ≤ cellHi e t h := by
        change _ ≤ ((sSup (cellOf e t h) : I) : ℝ)
        exact_mod_cast le_sSup hq.2
      have hqpoint : (rationalUnitPoint q : ℝ) = q := by
        dsimp [rationalUnitPoint]
        have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast hq.1.1.le
        have hq1 : q ≤ 1 := by exact_mod_cast hq.1.2.le
        let x : I := ⟨q, ⟨by exact_mod_cast hq0, by exact_mod_cast hq1⟩⟩
        rw [Set.projIcc_of_mem zero_le_one x.property]
      have hterm :
          (if (0 < q ∧ q < 1) ∧ rationalUnitPoint q ∈ cellOf e t h then
            ENNReal.ofReal q else 0) = ENNReal.ofReal q := by simp [hq]
      rw [hterm]
      exact ENNReal.ofReal_le_ofReal (by rw [← hqpoint]; exact hle)
    · have hterm :
          (if (0 < q ∧ q < 1) ∧ rationalUnitPoint q ∈ cellOf e t h then
            ENNReal.ofReal q else 0) = 0 := by simp [hq]
      rw [hterm]
      exact bot_le
  · by_contra hnot
    have hstrict : rationalCellHi e t h < ENNReal.ofReal (cellHi e t h) :=
      lt_of_not_ge hnot
    have hXle : rationalCellHi e t h ≤ 1 := by
      apply iSup_le
      intro q
      by_cases hq : (0 < q ∧ q < 1) ∧ rationalUnitPoint q ∈ cellOf e t h
      · have hterm :
            (if (0 < q ∧ q < 1) ∧ rationalUnitPoint q ∈ cellOf e t h then
              ENNReal.ofReal q else 0) = ENNReal.ofReal q := by simp [hq]
        rw [hterm]
        have hqR : (q : ℝ) ≤ 1 := by exact_mod_cast hq.1.2.le
        calc
          ENNReal.ofReal q ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hqR
          _ = 1 := by norm_num
      · have hterm :
            (if (0 < q ∧ q < 1) ∧ rationalUnitPoint q ∈ cellOf e t h then
              ENNReal.ofReal q else 0) = 0 := by simp [hq]
        rw [hterm]
        norm_num
    have hXtop : rationalCellHi e t h ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hXle (by norm_num))
    have hreal : (rationalCellHi e t h).toReal < cellHi e t h :=
      (ENNReal.lt_ofReal_iff_toReal_lt hXtop).mp hstrict
    have hbetween :
        max (rationalCellHi e t h).toReal (cellLo e t h) < cellHi e t h :=
      max_lt hreal hwidth
    obtain ⟨q, hlow, hhigh⟩ := exists_rat_btwn hbetween
    have hq0 : (0 : ℝ) < q :=
      lt_of_le_of_lt (le_trans hlo0 (le_max_right _ _)) hlow
    have hq1 : (q : ℝ) < 1 := lt_of_lt_of_le hhigh hhi1
    have hqle : (q : ℝ) ≤ 1 := hq1.le
    let x : I := ⟨q, ⟨by exact_mod_cast hq0.le, by exact_mod_cast hqle⟩⟩
    have hqx : (rationalUnitPoint q : ℝ) = q := by
      dsimp [rationalUnitPoint]
      rw [Set.projIcc_of_mem zero_le_one x.property]
    have hxmem : x ∈ cellOf e t h := by
      apply mem_cellOf_between_endpoints ht hh
      · exact lt_of_le_of_lt (le_max_right _ _) hlow
      · change (q : ℝ) < cellHi e t h
        exact hhigh
    have hpoint : rationalUnitPoint q = x := Subtype.ext hqx
    have hqcond : (0 < q ∧ q < 1) ∧ rationalUnitPoint q ∈ cellOf e t h :=
      ⟨⟨by exact_mod_cast hq0, by exact_mod_cast hq1⟩, by rw [hpoint]; exact hxmem⟩
    have hqR : rationalCellHi e t h ≥ ENNReal.ofReal q := by
      have hle' := le_iSup (fun q : ℚ =>
        if (0 < q ∧ q < 1) ∧ rationalUnitPoint q ∈ cellOf e t h then
          ENNReal.ofReal q else 0) q
      simpa [rationalCellHi, hqcond] using hle'
    have hqX : rationalCellHi e t h < ENNReal.ofReal q :=
      (ENNReal.lt_ofReal_iff_toReal_lt hXtop).2
        (lt_of_le_of_lt (le_max_left _ _) hlow)
    exact (not_lt_of_ge hqR) hqX

/-- A raw measurable version of outside data, using the countable rational endpoint
representatives. -/
noncomputable def rationalOutsideProxy (z : C(I, ℝ) × I × ℝ) :
    ℝ × ℝ × (I → ℝ) := by
  classical
  exact ((rationalCellLo z.1 z.2.1 z.2.2).toReal,
    (rationalCellHi z.1 z.2.1 z.2.2).toReal,
    fun u => if u ∈ cellOf z.1 z.2.1 z.2.2 then z.2.2 else z.1 u)

/-- A measurable candidate for the child coordinates, using rational representatives of the
cell endpoints. -/
noncomputable def rationalChildProxy (z : C(I, ℝ) × I × ℝ) : (I → ℝ) × I := by
  classical
  exact (fun u =>
      (z.1 (Set.projIcc 0 1 zero_le_one
        ((1 - (u : ℝ)) * (rationalCellLo z.1 z.2.1 z.2.2).toReal +
          (u : ℝ) * (rationalCellHi z.1 z.2.1 z.2.2).toReal)) - z.2.2) /
        Real.sqrt ((rationalCellHi z.1 z.2.1 z.2.2).toReal -
          (rationalCellLo z.1 z.2.1 z.2.2).toReal),
    Set.projIcc 0 1 zero_le_one
      (((z.2.1 : ℝ) - (rationalCellLo z.1 z.2.1 z.2.2).toReal) /
        ((rationalCellHi z.1 z.2.1 z.2.2).toReal -
          (rationalCellLo z.1 z.2.1 z.2.2).toReal)))

/-- The rational child proxy is measurable in the path, tag, and level. -/
theorem measurable_rationalChildProxy : Measurable rationalChildProxy := by
  classical
  have hlo : Measurable fun z : C(I, ℝ) × I × ℝ =>
      (rationalCellLo z.1 z.2.1 z.2.2).toReal :=
    ENNReal.measurable_toReal.comp measurable_rationalCellLo
  have hhi : Measurable fun z : C(I, ℝ) × I × ℝ =>
      (rationalCellHi z.1 z.2.1 z.2.2).toReal :=
    ENNReal.measurable_toReal.comp measurable_rationalCellHi
  have hwidth : Measurable fun z : C(I, ℝ) × I × ℝ =>
      (rationalCellHi z.1 z.2.1 z.2.2).toReal -
        (rationalCellLo z.1 z.2.1 z.2.2).toReal := hhi.sub hlo
  have hden : Measurable fun z : C(I, ℝ) × I × ℝ =>
      Real.sqrt ((rationalCellHi z.1 z.2.1 z.2.2).toReal -
        (rationalCellLo z.1 z.2.1 z.2.2).toReal) :=
    Real.continuous_sqrt.measurable.comp hwidth
  have hpath : Measurable fun z : C(I, ℝ) × I × ℝ =>
      (fun u : I =>
        (z.1 (Set.projIcc 0 1 zero_le_one
          ((1 - (u : ℝ)) * (rationalCellLo z.1 z.2.1 z.2.2).toReal +
            (u : ℝ) * (rationalCellHi z.1 z.2.1 z.2.2).toReal)) - z.2.2) /
          Real.sqrt ((rationalCellHi z.1 z.2.1 z.2.2).toReal -
            (rationalCellLo z.1 z.2.1 z.2.2).toReal)) := by
    apply measurable_pi_iff.mpr
    intro u
    have hlinear : Measurable fun z : C(I, ℝ) × I × ℝ =>
        (1 - (u : ℝ)) * (rationalCellLo z.1 z.2.1 z.2.2).toReal +
          (u : ℝ) * (rationalCellHi z.1 z.2.1 z.2.2).toReal := by
      fun_prop
    have hparam : Measurable fun z : C(I, ℝ) × I × ℝ =>
        Set.projIcc 0 1 zero_le_one
          ((1 - (u : ℝ)) * (rationalCellLo z.1 z.2.1 z.2.2).toReal +
            (u : ℝ) * (rationalCellHi z.1 z.2.1 z.2.2).toReal) :=
      continuous_projIcc.measurable.comp hlinear
    have heval : Measurable fun z : C(I, ℝ) × I × ℝ =>
        z.1 (Set.projIcc 0 1 zero_le_one
          ((1 - (u : ℝ)) * (rationalCellLo z.1 z.2.1 z.2.2).toReal +
            (u : ℝ) * (rationalCellHi z.1 z.2.1 z.2.2).toReal)) := by
      exact continuous_eval.measurable.comp (measurable_fst.prodMk hparam)
    have hnum : Measurable fun z : C(I, ℝ) × I × ℝ =>
        z.1 (Set.projIcc 0 1 zero_le_one
          ((1 - (u : ℝ)) * (rationalCellLo z.1 z.2.1 z.2.2).toReal +
            (u : ℝ) * (rationalCellHi z.1 z.2.1 z.2.2).toReal)) - z.2.2 :=
      heval.sub (by fun_prop)
    exact measurable_div.comp (hnum.prodMk hden)
  have htag : Measurable fun z : C(I, ℝ) × I × ℝ =>
      Set.projIcc 0 1 zero_le_one
        (((z.2.1 : ℝ) - (rationalCellLo z.1 z.2.1 z.2.2).toReal) /
          ((rationalCellHi z.1 z.2.1 z.2.2).toReal -
            (rationalCellLo z.1 z.2.1 z.2.2).toReal)) := by
    have hnum : Measurable fun z : C(I, ℝ) × I × ℝ =>
        (z.2.1 : ℝ) - (rationalCellLo z.1 z.2.1 z.2.2).toReal := by
      fun_prop
    exact continuous_projIcc.measurable.comp
      (measurable_div.comp (hnum.prodMk hwidth))
  unfold rationalChildProxy
  exact hpath.prodMk htag

/-- The rational outside proxy is measurable on continuous paths, tags, and levels. -/
theorem measurable_rationalOutsideProxy : Measurable rationalOutsideProxy := by
  classical
  have hlevel : Measurable (fun z : C(I, ℝ) × I × ℝ => z.2.2) := by fun_prop
  have hlo : Measurable fun z : C(I, ℝ) × I × ℝ =>
      (rationalCellLo z.1 z.2.1 z.2.2).toReal :=
    ENNReal.measurable_toReal.comp measurable_rationalCellLo
  have hhi : Measurable fun z : C(I, ℝ) × I × ℝ =>
      (rationalCellHi z.1 z.2.1 z.2.2).toReal :=
    ENNReal.measurable_toReal.comp measurable_rationalCellHi
  have hpath : Measurable fun z : C(I, ℝ) × I × ℝ =>
      (fun u => if u ∈ cellOf z.1 z.2.1 z.2.2 then z.2.2 else z.1 u) := by
    apply measurable_pi_iff.mpr
    intro u
    have hmem : MeasurableSet {z : C(I, ℝ) × I × ℝ | u ∈ cellOf z.1 z.2.1 z.2.2} := by
      have hm : Measurable (fun z : C(I, ℝ) × I × ℝ =>
          (z.1, z.2.1, z.2.2, u)) := by fun_prop
      exact measurableSet_mem_cellOf.preimage hm
    have heval : Measurable (fun z : C(I, ℝ) × I × ℝ => z.1 u) := by
      exact (continuous_eval_const u).measurable.comp measurable_fst
    exact Measurable.ite hmem hlevel heval
  exact hlo.prodMk (hhi.prodMk hpath)

/-- On an active tag, the measurable outside proxy agrees exactly with the packet's outside
data. -/
theorem rationalOutsideProxy_eq_outside_of_active (e : C(I, ℝ)) (t : I) (h : ℝ)
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    rationalOutsideProxy (e, t, h) = outside e t h := by
  classical
  have hlo0 : 0 ≤ cellLo e t h := by
    change (0 : ℝ) ≤ ((sInf (cellOf e t h) : I) : ℝ)
    exact_mod_cast (show (0 : I) ≤ sInf (cellOf e t h) from
      (sInf (cellOf e t h)).property.1)
  have hhi0 : 0 ≤ cellHi e t h := by
    change (0 : ℝ) ≤ ((sSup (cellOf e t h) : I) : ℝ)
    exact_mod_cast (show (0 : I) ≤ sSup (cellOf e t h) from
      (sSup (cellOf e t h)).property.1)
  apply Prod.ext
  · change (rationalCellLo e t h).toReal = cellLo e t h
    rw [rationalCellLo_eq_of_active e t h ht hh]
    exact ENNReal.toReal_ofReal hlo0
  · apply Prod.ext
    · change (rationalCellHi e t h).toReal = cellHi e t h
      rw [rationalCellHi_eq_of_active e t h ht hh]
      exact ENNReal.toReal_ofReal hhi0
    · rfl

/-- On a live tag, the rational child proxy agrees with the exact rescaled child and tag. -/
theorem rationalChildProxy_eq_childCoordinates_of_active (e : C(I, ℝ)) (t : I) (h : ℝ)
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    rationalChildProxy (e, t, h) = (childPath e t h, childTag e t h) := by
  have hout := rationalOutsideProxy_eq_outside_of_active e t h ht hh
  have hends :
      ((rationalCellLo e t h).toReal, (rationalCellHi e t h).toReal) =
        (cellLo e t h, cellHi e t h) :=
    congrArg (fun z : ℝ × ℝ × (I → ℝ) => (z.1, z.2.1)) hout
  have hlo := congrArg Prod.fst hends
  have hhi := congrArg Prod.snd hends
  change (rationalCellLo e t h).toReal = cellLo e t h at hlo
  change (rationalCellHi e t h).toReal = cellHi e t h at hhi
  apply Prod.ext
  · funext u
    simp only [rationalChildProxy, childPath, hlo, hhi]
  · simp only [rationalChildProxy, childTag, hlo, hhi]

/-- The packet's outside observable is a.e. measurable on any measurable restriction where the
tag is interior and above the chosen height. -/
theorem aemeasurable_outside_on_restriction
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (e : Ω → C(I, ℝ)) (U : Ω → I) (h : ℝ) (A : Set Ω)
    (hpair : AEMeasurable (fun ω => (e ω, U ω)) μ)
    (hactive : ∀ᵐ ω ∂μ.restrict A,
      U ω ∈ Set.Ioo (0 : I) 1 ∧ h < e ω (U ω)) :
    AEMeasurable (fun ω => outside (e ω) (U ω) h) (μ.restrict A) := by
  have harg : Measurable (fun p : C(I, ℝ) × I => (p.1, p.2, h)) := by fun_prop
  have hargs : AEMeasurable (fun ω => (e ω, U ω, h)) μ :=
    harg.comp_aemeasurable hpair
  have hproxy : AEMeasurable (fun ω => rationalOutsideProxy (e ω, U ω, h))
      μ := measurable_rationalOutsideProxy.comp_aemeasurable hargs
  have hproxyRestr : AEMeasurable (fun ω => rationalOutsideProxy (e ω, U ω, h))
      (μ.restrict A) := hproxy.mono_measure Measure.restrict_le_self
  have heq : (fun ω => rationalOutsideProxy (e ω, U ω, h)) =ᵐ[μ.restrict A]
      fun ω => outside (e ω) (U ω) h := by
    filter_upwards [hactive] with ω hω
    exact rationalOutsideProxy_eq_outside_of_active (e ω) (U ω) h
      hω.1 hω.2
  exact hproxyRestr.congr heq

/-- The active set at a level is null measurable from joint a.e. measurability of the path and
tag. -/
theorem nullMeasurableSet_liveTag
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (e : Ω → C(I, ℝ)) (U : Ω → I) (h : ℝ)
    (hpair : AEMeasurable (fun ω => (e ω, U ω)) μ) :
    NullMeasurableSet {ω | h < e ω (U ω)} μ := by
  have hlevel : Measurable (fun p : C(I, ℝ) × I => p.1 p.2) := by
    fun_prop
  have hnull := (hlevel.comp_aemeasurable hpair).nullMeasurableSet_preimage
    (measurableSet_Ioi (a := h))
  have hset : {ω | h < e ω (U ω)} =
      ((fun p : C(I, ℝ) × I => p.1 p.2) ∘ fun ω => (e ω, U ω)) ⁻¹' Set.Ioi h := by
    ext ω
    simp [Function.comp_apply, Set.mem_Ioi]
  rw [hset]
  exact hnull

/-- A uniform tag is in the open interval a.e. under any probability space when it has uniform
law. -/
theorem ae_uniformTag_interior
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (U : Ω → I) (hU : HasLaw U (volume : Measure I) μ) :
    ∀ᵐ ω ∂μ, U ω ∈ Set.Ioo (0 : I) 1 := by
  have hvolume : ∀ᵐ t ∂(volume : Measure I), t ∈ Set.Ioo (0 : I) 1 := by
    have hp : Measurable (fun t : I => t ∈ Set.Ioo (0 : I) 1) :=
      measurableSet_setOfPred.mp measurableSet_Ioo
    rw [ae_iff_prob_eq_one hp]
    change (volume : Measure I) (Set.Ioo (0 : I) 1) = 1
    simp
  exact ae_of_ae_map hU.aemeasurable (by rw [hU.map_eq]; exact hvolume)

/-- On the live-tag restriction, a uniform tag is interior and above the specified level a.e. -/
theorem ae_active_uniformTag_on_liveTag
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (e : Ω → C(I, ℝ)) (U : Ω → I) (h : ℝ)
    (hpair : AEMeasurable (fun ω => (e ω, U ω)) μ)
    (hU : HasLaw U (volume : Measure I) μ) :
    ∀ᵐ ω ∂μ.restrict {ω | h < e ω (U ω)},
      U ω ∈ Set.Ioo (0 : I) 1 ∧ h < e ω (U ω) := by
  have hA := nullMeasurableSet_liveTag e U h hpair
  have htag : ∀ᵐ ω ∂μ, U ω ∈ Set.Ioo (0 : I) 1 := ae_uniformTag_interior U hU
  filter_upwards [ae_restrict_mem₀ hA,
    htag.filter_mono (ae_mono Measure.restrict_le_self)] with ω hω hi
  change h < e ω (U ω) at hω
  exact ⟨hi, hω⟩

/-- The packet's outside observable is a.e. measurable on the live-tag restriction whenever the
path-tag pair is a.e. measurable and the tag has uniform law. -/
theorem aemeasurable_outside_liveTag
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (e : Ω → C(I, ℝ)) (U : Ω → I) (h : ℝ)
    (hpair : AEMeasurable (fun ω => (e ω, U ω)) μ)
    (hU : HasLaw U (volume : Measure I) μ) :
    AEMeasurable (fun ω => outside (e ω) (U ω) h)
      (μ.restrict {ω | h < e ω (U ω)}) := by
  exact aemeasurable_outside_on_restriction μ e U h _ hpair
    (ae_active_uniformTag_on_liveTag e U h hpair hU)
/-- The exact child path and tag are a.e. measurable on an active restriction. -/
theorem aemeasurable_childCoordinates_on_restriction
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (e : Ω → C(I, ℝ)) (U : Ω → I) (h : ℝ) (A : Set Ω)
    (hpair : AEMeasurable (fun ω => (e ω, U ω)) μ)
    (hactive : ∀ᵐ ω ∂μ.restrict A,
      U ω ∈ Set.Ioo (0 : I) 1 ∧ h < e ω (U ω)) :
    AEMeasurable (fun ω => (childPath (e ω) (U ω) h, childTag (e ω) (U ω) h))
      (μ.restrict A) := by
  have harg : Measurable (fun p : C(I, ℝ) × I => (p.1, p.2, h)) := by fun_prop
  have hargs : AEMeasurable (fun ω => (e ω, U ω, h)) μ :=
    harg.comp_aemeasurable hpair
  have hproxy : AEMeasurable (fun ω => rationalChildProxy (e ω, U ω, h)) μ :=
    measurable_rationalChildProxy.comp_aemeasurable hargs
  have hproxyRestr : AEMeasurable (fun ω => rationalChildProxy (e ω, U ω, h))
      (μ.restrict A) :=
    hproxy.mono_measure (Measure.restrict_le_self : μ.restrict A ≤ μ)
  have heq : (fun ω => rationalChildProxy (e ω, U ω, h)) =ᵐ[μ.restrict A]
      fun ω => (childPath (e ω) (U ω) h, childTag (e ω) (U ω) h) := by
    filter_upwards [hactive] with ω hω
    exact rationalChildProxy_eq_childCoordinates_of_active
      (e ω) (U ω) h hω.1 hω.2
  exact hproxyRestr.congr heq

/-- Under the packet assumptions, the exact outside observable is a.e. measurable on the live
tag restriction. -/
theorem aemeasurable_outside_of_uniformTag
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (e : Ω → C(I, ℝ)) (U : Ω → I) (h : ℝ)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hU : HasLaw U (volume : Measure I) μ) :
    AEMeasurable (fun ω => outside (e ω) (U ω) h)
      (μ.restrict {ω | h < e ω (U ω)}) := by
  have he : Measurable e := ContinuousMap.measurable_iff_eval.mpr he_meas
  have hpair : AEMeasurable (fun ω => (e ω, U ω)) μ :=
    he.aemeasurable.prodMk hU.aemeasurable
  exact aemeasurable_outside_liveTag e U h hpair hU

/-- Joint measurability of the child coordinates and outside data on the live-tag restriction. -/
theorem aemeasurable_childOutside_liveTag
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (e : Ω → C(I, ℝ)) (U : Ω → I) (h : ℝ)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hU : HasLaw U (volume : Measure I) μ) :
    AEMeasurable
      (fun ω => ((childPath (e ω) (U ω) h, childTag (e ω) (U ω) h),
        outside (e ω) (U ω) h))
      (μ.restrict {ω | h < e ω (U ω)}) := by
  have he : Measurable e := ContinuousMap.measurable_iff_eval.mpr he_meas
  have hpair : AEMeasurable (fun ω => (e ω, U ω)) μ :=
    he.aemeasurable.prodMk hU.aemeasurable
  have hactive := ae_active_uniformTag_on_liveTag e U h hpair hU
  have hchild := aemeasurable_childCoordinates_on_restriction
    μ e U h _ hpair hactive
  have houtside := aemeasurable_outside_on_restriction
    μ e U h _ hpair hactive
  exact hchild.prodMk houtside

/-- The raw excursion-tag observable is a.e. measurable under the packet assumptions. -/
theorem aemeasurable_rawPathTag_of_uniformTag
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hU : HasLaw U (volume : Measure I) μ) :
    AEMeasurable (fun ω => ((e ω : I → ℝ), U ω)) μ := by
  have he : Measurable e := ContinuousMap.measurable_iff_eval.mpr he_meas
  have hpath : Measurable (fun f : C(I, ℝ) => (f : I → ℝ)) := by
    apply measurable_pi_iff.mpr
    intro t
    exact continuous_eval_const t |>.measurable.comp measurable_id
  exact (hpath.comp_aemeasurable he.aemeasurable).prodMk hU.aemeasurable

end LISPowerLaw.Proofs.TagBranching

end
