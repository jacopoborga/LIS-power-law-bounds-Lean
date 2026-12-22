module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Proofs.TagBranching.CellIntervals

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

private theorem firstArgmin_is_minimum (f : C(I, ℝ)) :
    ∀ x : I, f (LISPowerLaw.firstArgmin f) ≤ f x := by
  let S : Set I := {s | ∀ x : I, f s ≤ f x}
  have hclosed : IsClosed S := by
    rw [show S = ⋂ x : I, {s : I | f s ≤ f x} by ext s; simp [S]]
    exact isClosed_iInter fun x => isClosed_le f.continuous continuous_const
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set I).Nonempty) f.continuous.continuousOn
  have hne : S.Nonempty := ⟨s₀, fun x => hmin (Set.mem_univ x)⟩
  have hmem : LISPowerLaw.firstArgmin f ∈ S := by
    change sInf S ∈ S
    exact hclosed.csInf_mem hne (OrderBot.bddBelow _)
  simpa [LISPowerLaw.firstArgmin, S] using hmem

private noncomputable def minimumValue (f : C(I, ℝ)) : ℝ :=
  f (LISPowerLaw.firstArgmin f)

private theorem minimumValue_lipschitz : LipschitzWith 1 (minimumValue : C(I, ℝ) → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  have hfg : minimumValue f - minimumValue g ≤ ‖f - g‖ := by
    have hm := firstArgmin_is_minimum f (LISPowerLaw.firstArgmin g)
    have heval : f (LISPowerLaw.firstArgmin g) - g (LISPowerLaw.firstArgmin g) ≤
        ‖f - g‖ := by
      have hn := (f - g).norm_coe_le_norm (LISPowerLaw.firstArgmin g)
      rw [Real.norm_eq_abs] at hn
      have hn' : |f (LISPowerLaw.firstArgmin g) - g (LISPowerLaw.firstArgmin g)| ≤
          ‖f - g‖ := by simpa using hn
      exact (le_abs_self _).trans hn'
    dsimp [minimumValue]
    linarith
  have hgf : minimumValue g - minimumValue f ≤ ‖f - g‖ := by
    have hm := firstArgmin_is_minimum g (LISPowerLaw.firstArgmin f)
    have heval : g (LISPowerLaw.firstArgmin f) - f (LISPowerLaw.firstArgmin f) ≤
        ‖f - g‖ := by
      have hn := (g - f).norm_coe_le_norm (LISPowerLaw.firstArgmin f)
      rw [Real.norm_eq_abs] at hn
      have hnorm : ‖g - f‖ = ‖f - g‖ := by rw [← neg_sub, norm_neg]
      rw [hnorm] at hn
      have hn' : |g (LISPowerLaw.firstArgmin f) - f (LISPowerLaw.firstArgmin f)| ≤
          ‖f - g‖ := by simpa using hn
      exact (le_abs_self _).trans hn'
    dsimp [minimumValue]
    linarith
  rw [Real.dist_eq, dist_eq_norm]
  simpa using (abs_le.mpr ⟨by linarith, by linarith⟩ :
    |minimumValue f - minimumValue g| ≤ ‖f - g‖)

private noncomputable def intervalParam (a b : I) : C(I, I) := by
  refine ⟨fun s => ⟨(1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ), ?_⟩, ?_⟩
  · constructor
    · exact add_nonneg
        (mul_nonneg (by linarith [s.property.2]) a.property.1)
        (mul_nonneg s.property.1 b.property.1)
    · have hsa : (1 - (s : ℝ)) * (a : ℝ) ≤ 1 - (s : ℝ) := by
        nlinarith [s.property.1, s.property.2, a.property.2]
      have hsb : (s : ℝ) * (b : ℝ) ≤ (s : ℝ) := by
        nlinarith [s.property.1, s.property.2, b.property.2]
      nlinarith [s.property.1, s.property.2]
  · fun_prop

private theorem intervalParam_range (a b : I) (hab : a ≤ b) :
    Set.range (intervalParam a b) = Set.Icc a b := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    constructor
    · change (a : ℝ) ≤ (1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ)
      have hs0 : 0 ≤ (s : ℝ) := s.property.1
      have hs1 : 0 ≤ 1 - (s : ℝ) := by linarith [s.property.2]
      have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      nlinarith [mul_nonneg hs0 (sub_nonneg.mpr habR)]
    · change (1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ) ≤ (b : ℝ)
      have hs0 : 0 ≤ (s : ℝ) := s.property.1
      have hs1 : 0 ≤ 1 - (s : ℝ) := by linarith [s.property.2]
      have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      nlinarith [mul_nonneg hs1 (sub_nonneg.mpr habR)]
  · intro hx
    have hax : (a : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx.1
    have hxb : (x : ℝ) ≤ (b : ℝ) := by exact_mod_cast hx.2
    by_cases hab' : (a : ℝ) < (b : ℝ)
    · let s : I := ⟨((x : ℝ) - a) / ((b : ℝ) - a),
        ⟨by exact div_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hab'.le), by
          rw [div_le_one (sub_pos.mpr hab')]
          linarith⟩⟩
      refine ⟨s, ?_⟩
      apply Subtype.ext
      dsimp [intervalParam, s]
      field_simp [ne_of_gt hab']
      ring
    · have habEq : a = b := Subtype.ext
        (le_antisymm hab (by exact_mod_cast le_of_not_gt hab'))
      subst b
      have hxEq : x = a := Subtype.ext (le_antisymm (by exact_mod_cast hxb) hax)
      subst x
      refine ⟨0, ?_⟩
      apply Subtype.ext
      simp [intervalParam]

private noncomputable def segmentParam (t v : I) : C(I, I) :=
  intervalParam (min t v) (max t v)

private theorem segmentParam_range (t v : I) :
    Set.range (segmentParam t v) = Set.uIcc t v := by
  rw [segmentParam, intervalParam_range _ _ min_le_max]
  rcases le_total t v with h | h
  · rw [Set.uIcc_of_le h]
    simp [min_eq_left h, max_eq_right h]
  · rw [Set.uIcc_comm, Set.uIcc_of_le h]
    simp [min_eq_right h, max_eq_left h]

private theorem continuous_segmentParam :
    Continuous fun p : I × I => segmentParam p.1 p.2 := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun p : (I × I) × I =>
    intervalParam (min p.1.1 p.1.2) (max p.1.1 p.1.2) p.2
  apply Continuous.subtype_mk
  fun_prop

private noncomputable def segmentPath (z : C(I, ℝ) × I × I) : C(I, ℝ) :=
  z.1.comp (segmentParam z.2.1 z.2.2)

private theorem continuous_segmentPath : Continuous segmentPath := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hp : Continuous fun z : (C(I, ℝ) × I × I) × I =>
      (z.1.2.1, z.1.2.2) := by fun_prop
  have hparam : Continuous fun z : (C(I, ℝ) × I × I) × I =>
      segmentParam z.1.2.1 z.1.2.2 z.2 := by
    exact continuous_eval.comp
      ((continuous_segmentParam.comp hp).prodMk continuous_snd)
  exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk hparam)

private theorem segment_subset_Ioo (t v : I)
    (ht : t ∈ Set.Ioo (0 : I) 1) (hv : v ∈ Set.Ioo (0 : I) 1) :
    Set.uIcc t v ⊆ Set.Ioo (0 : I) 1 := by
  intro x hx
  rcases le_total t v with htv | hvt
  · have hx' : t ≤ x ∧ x ≤ v := by
      simpa only [Set.uIcc_of_le htv, Set.mem_Icc] using hx
    exact ⟨lt_of_lt_of_le ht.1 hx'.1, lt_of_le_of_lt hx'.2 hv.2⟩
  · have hx' : v ≤ x ∧ x ≤ t := by
      have hxcomm : x ∈ Set.uIcc v t := by simpa only [Set.uIcc_comm] using hx
      simpa only [Set.uIcc_of_le hvt, Set.mem_Icc] using hxcomm
    exact ⟨lt_of_lt_of_le hv.1 hx'.1, lt_of_le_of_lt hx'.2 ht.2⟩

private theorem mem_taggedCell_iff_segment (f : C(I, ℝ)) (t v : I) (h : ℝ) :
    v ∈ taggedCell f t h ↔ t ∈ Set.Ioo (0 : I) 1 ∧ v ∈ Set.Ioo (0 : I) 1 ∧
      h < minimumValue (segmentPath (f, t, v)) := by
  have hcell : v ∈ taggedCell f t h ↔ v ∈ LISPowerLaw.Proofs.TagBranching.cellOf f t h := by
    rw [LISPowerLaw.Proofs.TagBranching.cellOf_eq_taggedCell]
  rw [hcell, LISPowerLaw.Proofs.TagBranching.mem_cellOf_iff_uIcc_subset]
  constructor
  · intro hall
    have ht := hall (a := t) Set.left_mem_uIcc
    have hv := hall (a := v) Set.right_mem_uIcc
    have hargmem : segmentParam t v (LISPowerLaw.firstArgmin
        (segmentPath (f, t, v))) ∈ Set.uIcc t v :=
      (segmentParam_range t v).subset
        ⟨LISPowerLaw.firstArgmin (segmentPath (f, t, v)), rfl⟩
    have hmin := hall (a := segmentParam t v (LISPowerLaw.firstArgmin
      (segmentPath (f, t, v)))) hargmem
    exact ⟨ht.1, hv.1, hmin.2⟩
  · rintro ⟨ht, hv, hmin⟩ x hx
    rcases (segmentParam_range t v).symm.subset hx with ⟨s, hs⟩
    subst x
    have hminle := firstArgmin_is_minimum (segmentPath (f, t, v)) s
    have hval : h < f (segmentParam t v s) := by
      dsimp [minimumValue] at hmin
      exact lt_of_lt_of_le hmin hminle
    have hsI : segmentParam t v s ∈ Set.Ioo (0 : I) 1 :=
      segment_subset_Ioo t v ht hv hx
    exact ⟨hsI, hval⟩

/-- The tagged-cell membership relation is measurable in the path and its three parameters. -/
theorem measurableSet_mem_taggedCell_tlaw :
    MeasurableSet {z : C(I, ℝ) × I × ℝ × I |
      z.2.2.2 ∈ taggedCell z.1 z.2.1 z.2.2.1} := by
  have hpath : Measurable segmentPath := continuous_segmentPath.measurable
  have hmin : Measurable fun z : C(I, ℝ) × I × ℝ × I =>
      minimumValue (segmentPath (z.1, z.2.1, z.2.2.2)) :=
    minimumValue_lipschitz.continuous.measurable.comp
      (hpath.comp (by fun_prop))
  have htag : Measurable fun z : C(I, ℝ) × I × ℝ × I => z.2.1 := by fun_prop
  have hheight : Measurable fun z : C(I, ℝ) × I × ℝ × I => z.2.2.1 := by fun_prop
  have hv : Measurable fun z : C(I, ℝ) × I × ℝ × I => z.2.2.2 := by fun_prop
  have htInterior : MeasurableSet {z : C(I, ℝ) × I × ℝ × I |
      z.2.1 ∈ Set.Ioo (0 : I) 1} := measurableSet_preimage htag isOpen_Ioo.measurableSet
  have hvInterior : MeasurableSet {z : C(I, ℝ) × I × ℝ × I |
      z.2.2.2 ∈ Set.Ioo (0 : I) 1} := measurableSet_preimage hv isOpen_Ioo.measurableSet
  have hsuper : MeasurableSet {z : C(I, ℝ) × I × ℝ × I |
      z.2.2.1 < minimumValue (segmentPath (z.1, z.2.1, z.2.2.2))} :=
    measurableSet_lt (hheight) hmin
  rw [show {z : C(I, ℝ) × I × ℝ × I |
      z.2.2.2 ∈ taggedCell z.1 z.2.1 z.2.2.1} =
      {z | z.2.1 ∈ Set.Ioo (0 : I) 1 ∧ z.2.2.2 ∈ Set.Ioo (0 : I) 1 ∧
        z.2.2.1 < minimumValue (segmentPath (z.1, z.2.1, z.2.2.2))} by
        ext z
        exact mem_taggedCell_iff_segment z.1 z.2.1 z.2.2.2 z.2.2.1]
  exact htInterior.inter (hvInterior.inter hsuper)

theorem measurable_taggedFragmentLength_tlaw :
    Measurable fun z : C(I, ℝ) × I × ℝ => taggedFragmentLength z.1 z.2.1 z.2.2 := by
  let reassoc : (C(I, ℝ) × I × ℝ) × I → C(I, ℝ) × I × ℝ × I :=
    fun p => (p.1.1, (p.1.2.1, (p.1.2.2, p.2)))
  have hreassoc : Measurable reassoc := by fun_prop
  let E : Set ((C(I, ℝ) × I × ℝ) × I) := reassoc ⁻¹'
    {z : C(I, ℝ) × I × ℝ × I | z.2.2.2 ∈ taggedCell z.1 z.2.1 z.2.2.1}
  have hE : MeasurableSet E := measurableSet_mem_taggedCell_tlaw.preimage hreassoc
  have hvol : Measurable fun z : C(I, ℝ) × I × ℝ =>
      volume {v : I | v ∈ taggedCell z.1 z.2.1 z.2.2} := by
    change Measurable fun z => volume ((fun v : I => (z, v)) ⁻¹' E)
    exact measurable_measure_prodMk_left hE
  change Measurable fun z : C(I, ℝ) × I × ℝ =>
    (volume (taggedCell z.1 z.2.1 z.2.2)).toReal
  exact ENNReal.measurable_toReal.comp hvol

end LISPowerLaw.Proofs.TaggedLaw

end
