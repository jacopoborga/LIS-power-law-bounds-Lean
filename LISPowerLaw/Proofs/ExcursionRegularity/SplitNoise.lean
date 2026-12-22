module

public import LISPowerLaw.Proofs.ExcursionRegularity.Split

/-! Measurable sections for the projected bridge-coordinate argument. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal

namespace LISPowerLaw.Proofs.ExcursionRegularity

def rationalNNReal (r : ℚ) (hr : 0 ≤ r) : ℝ≥0 :=
  ⟨(r : ℝ), by exact_mod_cast hr⟩

/-- A countable family of almost-sure statements holds simultaneously almost surely. -/
theorem ae_forall_countable {Ω α : Type*} [MeasurableSpace Ω] [Countable α]
    {P : Measure Ω} {Q : Ω → α → Prop}
    (hQ : ∀ a, ∀ᵐ ω ∂P, Q ω a) : ∀ᵐ ω ∂P, ∀ a, Q ω a := by
  rw [ae_all_iff]
  exact hQ

/-- Countable rational data for an isolating interval and a pair of equal-length gaps. -/
structure RationalSplitNoiseIndex where
  p : ℚ
  q : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ
  hp0 : (0 : ℝ) ≤ p
  hp1 : (p : ℝ) ≤ 1
  hq0 : (0 : ℝ) ≤ q
  hq1 : (q : ℝ) ≤ 1
  hb0 : (0 : ℝ) ≤ b
  hc0 : (0 : ℝ) ≤ c
  hd0 : (0 : ℝ) ≤ d
  he0 : (0 : ℝ) ≤ e
  hqpb : (q : ℝ) < b
  hbc : (b : ℝ) < c
  hcd : (c : ℝ) ≤ d
  hde : (d : ℝ) < e
  he1 : (e : ℝ) ≤ 1
  hlen : (c : ℝ) - (b : ℝ) = (e : ℝ) - (d : ℝ)

noncomputable def RationalSplitNoiseIndex.leftPoint (w : RationalSplitNoiseIndex) : I :=
  excursionRationalUnitPoint w.p (by exact_mod_cast w.hp0) (by exact_mod_cast w.hp1)

noncomputable def RationalSplitNoiseIndex.rightPoint (w : RationalSplitNoiseIndex) : I :=
  excursionRationalUnitPoint w.q (by exact_mod_cast w.hq0) (by exact_mod_cast w.hq1)

noncomputable def RationalSplitNoiseIndex.gapLeft (w : RationalSplitNoiseIndex) : ℝ≥0 :=
  rationalNNReal w.b (by exact_mod_cast w.hb0)

noncomputable def RationalSplitNoiseIndex.gapFirstRight (w : RationalSplitNoiseIndex) : ℝ≥0 :=
  rationalNNReal w.c (by exact_mod_cast w.hc0)

noncomputable def RationalSplitNoiseIndex.gapSecondLeft (w : RationalSplitNoiseIndex) : ℝ≥0 :=
  rationalNNReal w.d (by exact_mod_cast w.hd0)

noncomputable def RationalSplitNoiseIndex.gapRight (w : RationalSplitNoiseIndex) : ℝ≥0 :=
  rationalNNReal w.e (by exact_mod_cast w.he0)

instance : Countable RationalSplitNoiseIndex := by
  apply Function.Injective.countable (f := fun w : RationalSplitNoiseIndex =>
    (w.p, w.q, w.b, w.c, w.d, w.e))
  intro x y h
  cases x
  cases y
  simp_all


noncomputable def noiseIntervalArgmin (a b : I) (z : C(I, ℝ)) : I :=
  affineIntervalFirstArgmin z a b

noncomputable def noiseLeftBoundary (a b : I) (z : C(I, ℝ)) : ℝ :=
  rationalExcursionLeftBoundary z (noiseIntervalArgmin a b z)

noncomputable def noiseReflectedPoint (a b : I) (z : C(I, ℝ)) : I := by
  let m := noiseIntervalArgmin a b z
  let g := noiseLeftBoundary a b z
  refine ⟨max 0 (min 1 (2 * (m : ℝ) - g)), ?_⟩
  constructor
  · exact le_max_left _ _
  · exact max_le_iff.mpr ⟨by norm_num, le_trans (min_le_left _ _) (by norm_num)⟩

theorem measurable_noiseIntervalArgmin (a b : I) :
    Measurable (noiseIntervalArgmin a b) :=
  measurable_affineIntervalFirstArgmin a b

theorem measurable_noiseLeftBoundary (a b : I) :
    Measurable (noiseLeftBoundary a b) := by
  have hpair : Measurable (fun z : C(I, ℝ) => (z, noiseIntervalArgmin a b z)) :=
    measurable_id.prodMk (measurable_noiseIntervalArgmin a b)
  exact measurable_rationalExcursionLeftBoundary.comp hpair

theorem measurable_noiseReflectedPoint (a b : I) :
    Measurable (noiseReflectedPoint a b) := by
  let m := noiseIntervalArgmin a b
  let g := noiseLeftBoundary a b
  have hm : Measurable (fun z : C(I, ℝ) => (m z : ℝ)) :=
    continuous_subtypeVal.measurable.comp (measurable_noiseIntervalArgmin a b)
  have hg : Measurable g := measurable_noiseLeftBoundary a b
  have hr : Measurable (fun z : C(I, ℝ) => max 0 (min 1 (2 * m z - g z))) := by
    fun_prop
  exact hr.subtype_mk (h := fun z => (noiseReflectedPoint a b z).property)

noncomputable def noiseSectionValue (a b : I) (x : ℝ) (z : C(I, ℝ)) : ℝ :=
  z (noiseReflectedPoint a b z) - z (noiseIntervalArgmin a b z) + x / 2

theorem measurable_noiseSectionValue (a b : I) :
    Measurable (fun p : ℝ × C(I, ℝ) => noiseSectionValue a b p.1 p.2) := by
  let hR : C(I, ℝ) → I := noiseReflectedPoint a b
  let hM : C(I, ℝ) → I := noiseIntervalArgmin a b
  have hEvalR : Measurable (fun z : C(I, ℝ) => z (hR z)) := by
    exact (continuous_eval.measurable.comp
      (measurable_id.prodMk (measurable_noiseReflectedPoint a b)))
  have hEvalM : Measurable (fun z : C(I, ℝ) => z (hM z)) := by
    exact (continuous_eval.measurable.comp
      (measurable_id.prodMk (measurable_noiseIntervalArgmin a b)))
  have hpair : Measurable (fun p : ℝ × C(I, ℝ) => p.2) := measurable_snd
  have hx : Measurable (fun p : ℝ × C(I, ℝ) => p.1) := measurable_fst
  change Measurable (fun p : ℝ × C(I, ℝ) =>
    p.2 (hR p.2) - p.2 (hM p.2) + p.1 / 2)
  exact (hEvalR.comp hpair).sub (hEvalM.comp hpair) |>.add (hx.div_const 2)

theorem strictMono_noiseSectionValue (a b : I) (z : C(I, ℝ)) :
    StrictMono (fun x : ℝ => noiseSectionValue a b x z) := by
  intro x y hxy
  simp [noiseSectionValue]
  linarith

/-- For fixed rational interval endpoints and fixed equal-length gaps, the reflected bridge
section avoids zero almost surely under the independent Gaussian projection. -/
theorem ae_noiseSectionValue_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω)
    {b c d e : ℝ≥0} (hbc : b < c) (hcd : c ≤ d) (hde : d < e)
    (he1 : e ≤ 1) (hlen : (c : ℝ) - (b : ℝ) = (e : ℝ) - (d : ℝ))
    (a₁ a₂ : I) :
    ∀ᵐ ω ∂P, noiseSectionValue a₁ a₂
      (bridgePlateauCoordinate W b c d e ω)
      (bridgePlateauResidualPath W hcont b c d e ω) ≠ 0 := by
  exact LISPowerLaw.Proofs.Regularity.ae_indep_strict_section_ne_const
    ((hW.aemeasurable c).sub (hW.aemeasurable b) |>.sub
      ((hW.aemeasurable e).sub (hW.aemeasurable d)))
    (aemeasurable_bridgePlateauResidualPath hW hcont b c d e)
    (bridgePlateauCoordinate_indep_residualPath hW hcont hbc hcd hde he1 hlen)
    (bridgePlateauCoordinate_nullSingletonClass hW hbc hcd hde)
    (measurable_noiseSectionValue a₁ a₂)
    (strictMono_noiseSectionValue a₁ a₂) 0

/-- The projected section value is the bridge-height difference whenever the argmin is before the
first gap and the reflected point lies on the covariance plateau. -/
theorem bridgeNoiseSection_eq_bridgeValueDifference {b c d e : ℝ≥0}
    (hbc : b < c) (hcd : c ≤ d) (hde : d < e)
    (hlen : (c : ℝ) - (b : ℝ) = (e : ℝ) - (d : ℝ))
    (a₁ a₂ : I) (z : C(I, ℝ)) (x : ℝ)
    (hm : (noiseIntervalArgmin a₁ a₂ z : ℝ) ≤ (b : ℝ))
    (hr0 : 0 ≤ 2 * (noiseIntervalArgmin a₁ a₂ z : ℝ) - noiseLeftBoundary a₁ a₂ z)
    (hr1 : 2 * (noiseIntervalArgmin a₁ a₂ z : ℝ) - noiseLeftBoundary a₁ a₂ z ≤ 1)
    (hrc : (c : ℝ) ≤ 2 * (noiseIntervalArgmin a₁ a₂ z : ℝ) - noiseLeftBoundary a₁ a₂ z)
    (hrd : 2 * (noiseIntervalArgmin a₁ a₂ z : ℝ) - noiseLeftBoundary a₁ a₂ z ≤ (d : ℝ)) :
    (z + bridgePlateauProfile b c d e * ContinuousMap.const I x)
        (noiseReflectedPoint a₁ a₂ z) -
      (z + bridgePlateauProfile b c d e * ContinuousMap.const I x)
        (noiseIntervalArgmin a₁ a₂ z) =
      noiseSectionValue a₁ a₂ x z := by
  let m := noiseIntervalArgmin a₁ a₂ z
  let r := 2 * (m : ℝ) - noiseLeftBoundary a₁ a₂ z
  have hr0' : 0 ≤ r := by simpa [r, m] using hr0
  have hr1' : r ≤ 1 := by simpa [r, m] using hr1
  have hrI : noiseReflectedPoint a₁ a₂ z = ⟨r, ⟨hr0, hr1⟩⟩ := by
    apply Subtype.ext
    change max 0 (min 1 r) = r
    rw [min_eq_right hr1', max_eq_right hr0']
  have hmprof : bridgePlateauProfile b c d e m = 0 :=
    bridgePlateauProfile_eq_zero_before b c d e m hm hbc hcd hde
  have hrprof : bridgePlateauProfile b c d e (noiseReflectedPoint a₁ a₂ z) = (1 / 2 : ℝ) := by
    rw [hrI]
    exact bridgePlateauProfile_eq_half_between b c d e ⟨r, hr0, hr1⟩ hbc hde hrc hrd hlen
  rw [hrI] at hrprof
  simp only [hrI, noiseSectionValue, add_apply, mul_apply, ContinuousMap.const_apply]
  rw [hrprof, hmprof]
  ring

/-- Reconstructing the bridge from its residual path and projected coordinate is pointwise exact. -/
theorem bridgePath_eq_residual_add_profile {Ω : Type*}
    (W : ℝ≥0 → Ω → ℝ) (hcont : ∀ ω, Continuous fun t => W t ω)
    (b c d e : ℝ≥0) (ω : Ω) :
    LISPowerLaw.bridgePath W hcont ω =
      bridgePlateauResidualPath W hcont b c d e ω +
        bridgePlateauProfile b c d e *
          ContinuousMap.const I (bridgePlateauCoordinate W b c d e ω) := by
  simp [bridgePlateauResidualPath]

/-- The isolating rational interval can be chosen to end before any prescribed later point. -/
theorem exists_rational_interval_isolating_localMin_before {m r : ℝ}
    (f : C(I, ℝ))
    (hprops : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (hm₀ : 0 < m) (hm₁ : m < 1)
    (hmin : IsLocalMin (fun t : I => f t) ⟨m, hm₀.le, hm₁.le⟩)
    (hmr : m < r) :
    ∃ p q : ℚ, 0 < p ∧ (p : ℝ) < m ∧ m < q ∧ (q : ℝ) < r ∧
      ∀ t : I, (p : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ (q : ℝ) →
        t ≠ ⟨m, hm₀.le, hm₁.le⟩ → f ⟨m, hm₀.le, hm₁.le⟩ < f t := by
  obtain ⟨p, q, hp, hpm, hmq, hq1, huniq⟩ :=
    exists_rational_interval_isolating_localMin f hprops hm₀ hm₁ hmin
  obtain ⟨q', hmq', hq'min⟩ := exists_rat_btwn (lt_min hmq hmr)
  have hq'q : (q' : ℝ) < (q : ℝ) := lt_of_lt_of_le hq'min (min_le_left _ _)
  have hq'r : (q' : ℝ) < r := lt_of_lt_of_le hq'min (min_le_right _ _)
  refine ⟨p, q', hp, hpm, hmq', ?_, ?_⟩
  · exact hq'r
  · intro t hpt htq htm
    exact huniq t hpt (le_of_lt (lt_of_le_of_lt htq hq'q)) htm

/-- If the interval ends before the first gap, adding the projected profile does not change its
first interval argmin. -/
theorem affineIntervalArgmin_eq_of_before_gap {b c d e : ℝ≥0}
    (hbc : b < c) (hcd : c ≤ d) (hde : d < e)
    (a₁ a₂ : I) (ha : a₁ ≤ a₂) (ha₂ : (a₂ : ℝ) ≤ (b : ℝ))
    (z : C(I, ℝ)) (x : ℝ) :
    affineIntervalFirstArgmin
        (z + bridgePlateauProfile b c d e * ContinuousMap.const I x) a₁ a₂ =
      affineIntervalFirstArgmin z a₁ a₂ := by
  apply affineIntervalFirstArgmin_eq_of_eqOn _ _ a₁ a₂ ha
  intro t hat hta₂
  have htgap : (t : ℝ) ≤ (b : ℝ) := le_trans hta₂ ha₂
  have hprof := bridgePlateauProfile_eq_zero_before b c d e t htgap hbc hcd hde
  simp [hprof]

/-- Every gap around an interior reflected time can be paired with an earlier disjoint rational
gap of the same length. -/
theorem exists_rational_equal_length_gaps (q r : ℝ) (hqr : q < r) (hr1 : r < 1) :
    ∃ b c d e : ℚ,
      q < (b : ℝ) ∧ (b : ℝ) < (c : ℝ) ∧ (c : ℝ) < r ∧
      r < (d : ℝ) ∧ (d : ℝ) < (e : ℝ) ∧ (e : ℝ) < 1 ∧
      (c : ℝ) - (b : ℝ) = (e : ℝ) - (d : ℝ) := by
  obtain ⟨c, hqc, hcr⟩ := exists_rat_btwn hqr
  obtain ⟨d, hrd, hd1⟩ := exists_rat_btwn hr1
  have hroom : 0 < min ((c : ℝ) - q) (1 - (d : ℝ)) :=
    lt_min (sub_pos.mpr hqc) (sub_pos.mpr hd1)
  obtain ⟨L, hL0, hLroom⟩ := exists_rat_btwn hroom
  let b : ℚ := c - L
  let e : ℚ := d + L
  have hLq : (L : ℝ) < (c : ℝ) - q := lt_of_lt_of_le hLroom (min_le_left _ _)
  have hL1 : (L : ℝ) < 1 - (d : ℝ) := lt_of_lt_of_le hLroom (min_le_right _ _)
  have hbc : (b : ℝ) < (c : ℝ) := by
    dsimp [b]
    push_cast
    have hLpos : 0 < (L : ℝ) := by exact_mod_cast hL0
    linarith
  have hqb : q < (b : ℝ) := by
    dsimp [b]
    push_cast
    linarith
  have hde : (d : ℝ) < (e : ℝ) := by
    dsimp [e]
    push_cast
    have hLpos : 0 < (L : ℝ) := by exact_mod_cast hL0
    linarith
  have he1 : (e : ℝ) < 1 := by
    dsimp [e]
    push_cast
    linarith
  refine ⟨b, c, d, e, hqb, hbc, hcr, hrd, hde, he1, ?_⟩
  dsimp [b, e]
  push_cast
  ring

/-- A centered excursion interval around a strict interior minimum admits a rational isolating
interval and a later pair of rational equal-length gaps whose plateau contains its right endpoint.
-/
theorem exists_rational_split_noise_witness (f : C(I, ℝ))
    (hprops : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (m : I) (hm₀ : 0 < (m : ℝ)) (hm₁ : (m : ℝ) < 1)
    (hmin : IsLocalMin (fun t : I => f t) m)
    (hleft : ({t : I | t ≤ m ∧ f t < f m}).Nonempty)
    (hright : ({t : I | m ≤ t ∧ f t < f m}).Nonempty)
    (heq : (m : ℝ) - (excursionLeftBoundary f m : ℝ) =
      (excursionRightBoundary f m : ℝ) - (m : ℝ)) :
    ∃ p q b c d e : ℚ,
      0 < p ∧ (p : ℝ) < (m : ℝ) ∧ (m : ℝ) < q ∧
      q < (b : ℝ) ∧ (b : ℝ) < (c : ℝ) ∧ (c : ℝ) <
        (excursionRightBoundary f m : ℝ) ∧
      (excursionRightBoundary f m : ℝ) < (d : ℝ) ∧ (d : ℝ) < (e : ℝ) ∧
      (e : ℝ) < 1 ∧ (c : ℝ) - (b : ℝ) = (e : ℝ) - (d : ℝ) ∧
      2 * (m : ℝ) - (excursionLeftBoundary f m : ℝ) =
        (excursionRightBoundary f m : ℝ) ∧
      ∀ t : I, (p : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ (q : ℝ) → t ≠ m → f m < f t := by
  have hreflect : 2 * (m : ℝ) - (excursionLeftBoundary f m : ℝ) =
      (excursionRightBoundary f m : ℝ) := by linarith
  have htouch := excursion_boundaries_touch_level f m hleft hright hmin
  have hd1 : (excursionRightBoundary f m : ℝ) < 1 := by
    rcases hright with ⟨t, hmt, hbelow⟩
    have hdt : excursionRightBoundary f m ≤ t := by
      dsimp [excursionRightBoundary]
      exact csInf_le (OrderBot.bddBelow _) ⟨hmt, hbelow⟩
    by_contra hnot
    have hdeq : excursionRightBoundary f m = 1 := by
      apply Subtype.ext
      exact le_antisymm (excursionRightBoundary f m).property.2 (le_of_not_gt hnot)
    have hteq : t = 1 := by
      apply Subtype.ext
      have h1t : (1 : I) ≤ t := by rw [← hdeq]; exact hdt
      exact le_antisymm (by exact_mod_cast t.property.2) (by exact_mod_cast h1t)
    have hvalue : f 1 = f m := by simpa [hdeq] using htouch.2.2.2
    rw [hteq] at hbelow
    exact (not_lt_of_ge (le_of_eq hvalue.symm)) hbelow
  have hmr : (m : ℝ) < (excursionRightBoundary f m : ℝ) := htouch.2.1
  obtain ⟨p, q, hp, hpm, hmq, hqr, huniq⟩ :=
    exists_rational_interval_isolating_localMin_before (m := (m : ℝ))
      (r := (excursionRightBoundary f m : ℝ)) f hprops hm₀ hm₁ hmin hmr
  obtain ⟨b, c, d, e, hqb, hbc, hcd, hrd, hde, he1, hlen⟩ :=
    exists_rational_equal_length_gaps (q : ℝ) (excursionRightBoundary f m : ℝ)
      (by exact_mod_cast hqr) hd1
  exact ⟨p, q, b, c, d, e, hp, hpm, hmq, hqb, hbc, hcd, hrd, hde, he1,
    hlen, hreflect, huniq⟩

/-- Adding a constant to a path does not change either adjacent strict sublevel boundary. -/
theorem excursionLeftBoundary_add_const (f : C(I, ℝ)) (x : ℝ) (m : I) :
    excursionLeftBoundary (f + ContinuousMap.const I x) m =
      excursionLeftBoundary f m := by
  unfold excursionLeftBoundary
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, add_apply, ContinuousMap.const_apply]
  rw [add_lt_add_iff_right]

theorem excursionRightBoundary_add_const (f : C(I, ℝ)) (x : ℝ) (m : I) :
    excursionRightBoundary (f + ContinuousMap.const I x) m =
      excursionRightBoundary f m := by
  unfold excursionRightBoundary
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, add_apply, ContinuousMap.const_apply]
  rw [add_lt_add_iff_right]

/-- The first argmin is unchanged by a vertical translation of the path. -/
theorem affineIntervalFirstArgmin_add_const (f : C(I, ℝ)) (x : ℝ) (a b : I) :
    affineIntervalFirstArgmin (f + ContinuousMap.const I x) a b =
      affineIntervalFirstArgmin f a b := by
  have hcomp : (f + ContinuousMap.const I x).comp (affineIntervalParam a b) =
      f.comp (affineIntervalParam a b) + ContinuousMap.const I x := by
    ext t
    simp only [ContinuousMap.comp_apply, add_apply, ContinuousMap.const_apply]
  unfold affineIntervalFirstArgmin
  rw [hcomp]
  apply congrArg (affineIntervalParam a b)
  unfold LISPowerLaw.firstArgmin
  apply congrArg sInf
  ext s
  simp only [Set.mem_ofPred_eq, add_apply, ContinuousMap.const_apply,
    add_le_add_iff_right]

/-- The centered-split witness can be encoded by the countable rational index family. -/
theorem exists_rationalSplitNoiseIndex_of_centeredSplit (f : C(I, ℝ))
    (hprops : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (m : I) (hm₀ : 0 < (m : ℝ)) (hm₁ : (m : ℝ) < 1)
    (hmin : IsLocalMin (fun t : I => f t) m)
    (hleft : ({t : I | t ≤ m ∧ f t < f m}).Nonempty)
    (hright : ({t : I | m ≤ t ∧ f t < f m}).Nonempty)
    (heq : (m : ℝ) - (excursionLeftBoundary f m : ℝ) =
      (excursionRightBoundary f m : ℝ) - (m : ℝ)) :
    ∃ w : RationalSplitNoiseIndex,
      (w.p : ℝ) < (m : ℝ) ∧ (m : ℝ) < (w.q : ℝ) ∧
      (w.q : ℝ) < (w.b : ℝ) ∧ (w.b : ℝ) < (w.c : ℝ) ∧
      (w.c : ℝ) < (excursionRightBoundary f m : ℝ) ∧
      (excursionRightBoundary f m : ℝ) < (w.d : ℝ) ∧ (w.d : ℝ) < (w.e : ℝ) ∧
      (w.e : ℝ) < 1 ∧ (w.c : ℝ) - (w.b : ℝ) = (w.e : ℝ) - (w.d : ℝ) ∧
      2 * (m : ℝ) - (excursionLeftBoundary f m : ℝ) =
        (excursionRightBoundary f m : ℝ) ∧
      (∀ t : I, (w.p : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ (w.q : ℝ) → t ≠ m →
        f m < f t) ∧
      affineIntervalFirstArgmin f w.leftPoint w.rightPoint = m := by
  obtain ⟨p, q, b, c, d, e, hp, hpm, hmq, hqb, hbc, hcr, hrd, hde, he1,
    hlen, hreflect, huniq⟩ :=
    exists_rational_split_noise_witness f hprops m hm₀ hm₁ hmin hleft hright heq
  have hp0 : (0 : ℝ) ≤ p := le_of_lt (by exact_mod_cast hp)
  have hp1 : (p : ℝ) ≤ 1 := (le_of_lt (lt_trans hpm hm₁))
  have hq0 : (0 : ℝ) ≤ q := le_trans (le_of_lt hm₀) hmq.le
  have hq1 : (q : ℝ) ≤ 1 := le_of_lt
    (lt_trans hqb (lt_trans hbc (lt_trans hcr (lt_trans hrd (lt_trans hde he1)))) )
  have hb0 : (0 : ℝ) ≤ b := le_trans hq0 hqb.le
  have hc0 : (0 : ℝ) ≤ c := le_trans hb0 hbc.le
  have h0d : (0 : ℝ) < d :=
    lt_trans hm₀ (lt_trans hmq (lt_trans hqb (lt_trans hbc (lt_trans hcr hrd))))
  have hd0 : (0 : ℝ) ≤ d := le_of_lt h0d
  have he0 : (0 : ℝ) ≤ e := le_trans hd0 hde.le
  let w : RationalSplitNoiseIndex :=
    ⟨p, q, b, c, d, e, hp0, hp1, hq0, hq1, hb0, hc0, hd0, he0,
      hqb, hbc, le_of_lt (lt_trans hcr hrd), hde, le_of_lt he1, hlen⟩
  refine ⟨w, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hpm
  · exact hmq
  · exact hqb
  · exact hbc
  · exact hcr
  · exact hrd
  · exact hde
  · exact he1
  · exact hlen
  · exact hreflect
  · constructor
    · intro t hpt htq htm
      exact huniq t hpt htq htm
    · apply affineIntervalFirstArgmin_eq_of_unique_minimum
      · simpa [w, RationalSplitNoiseIndex.leftPoint, RationalSplitNoiseIndex.rightPoint,
          excursionRationalUnitPoint] using (lt_trans hpm hmq)
      · simpa [w, RationalSplitNoiseIndex.leftPoint, excursionRationalUnitPoint] using hpm.le
      · simpa [w, RationalSplitNoiseIndex.rightPoint, excursionRationalUnitPoint] using hmq.le
      · intro t hat htb htm
        apply huniq t
        · simpa [w, RationalSplitNoiseIndex.leftPoint, excursionRationalUnitPoint] using hat
        · simpa [w, RationalSplitNoiseIndex.rightPoint, excursionRationalUnitPoint] using htb
        · exact htm

/-- The projected residual and bridge have the same argmin on any interval ending before the first
gap. -/
theorem bridgeIntervalArgmin_eq_residual {Ω : Type*}
    (W : ℝ≥0 → Ω → ℝ) (hcont : ∀ ω, Continuous fun t => W t ω)
    {b c d e : ℝ≥0} (hbc : b < c) (hcd : c ≤ d) (hde : d < e)
    (a₁ a₂ : I) (ha : a₁ ≤ a₂) (ha₂ : (a₂ : ℝ) ≤ (b : ℝ)) (ω : Ω) :
    affineIntervalFirstArgmin (LISPowerLaw.bridgePath W hcont ω) a₁ a₂ =
      noiseIntervalArgmin a₁ a₂ (bridgePlateauResidualPath W hcont b c d e ω) := by
  rw [bridgePath_eq_residual_add_profile W hcont b c d e ω]
  exact affineIntervalArgmin_eq_of_before_gap hbc hcd hde a₁ a₂ ha ha₂
    (bridgePlateauResidualPath W hcont b c d e ω)
    (bridgePlateauCoordinate W b c d e ω)

/-- The rational interval selected by a split witness has the same argmin on the projected
residual as on the bridge. -/
theorem rationalSplitNoiseIndex_residual_argmin_eq {Ω : Type*}
    (W : ℝ≥0 → Ω → ℝ) (hcont : ∀ ω, Continuous fun t => W t ω)
    (w : RationalSplitNoiseIndex) (ω : Ω) {m : I}
    (hpq : (w.p : ℝ) < (w.q : ℝ))
    (harg : affineIntervalFirstArgmin (LISPowerLaw.bridgePath W hcont ω)
      w.leftPoint w.rightPoint = m) :
    noiseIntervalArgmin w.leftPoint w.rightPoint
      (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
        w.gapSecondLeft w.gapRight ω) = m := by
  have hbc : w.gapLeft < w.gapFirstRight := by
    change (w.gapLeft : ℝ) < (w.gapFirstRight : ℝ)
    change (w.b : ℝ) < (w.c : ℝ)
    exact_mod_cast w.hbc
  have hcd : w.gapFirstRight ≤ w.gapSecondLeft := by
    change (w.gapFirstRight : ℝ) ≤ (w.gapSecondLeft : ℝ)
    change (w.c : ℝ) ≤ (w.d : ℝ)
    exact_mod_cast w.hcd
  have hde : w.gapSecondLeft < w.gapRight := by
    change (w.gapSecondLeft : ℝ) < (w.gapRight : ℝ)
    change (w.d : ℝ) < (w.e : ℝ)
    exact_mod_cast w.hde
  have horder : w.leftPoint ≤ w.rightPoint := by
    apply Subtype.coe_le_coe.mpr
    simpa [RationalSplitNoiseIndex.leftPoint, RationalSplitNoiseIndex.rightPoint,
      excursionRationalUnitPoint] using hpq.le
  have hrightB : (w.rightPoint : ℝ) ≤ (w.gapLeft : ℝ) := by
    change (w.q : ℝ) ≤ (w.b : ℝ)
    exact w.hqpb.le
  have hargEq := bridgeIntervalArgmin_eq_residual W hcont hbc hcd hde
    w.leftPoint w.rightPoint horder hrightB ω
  rw [harg] at hargEq
  exact hargEq.symm

/-- The bridge and residual paths have the same rational left boundary at minima before the first
gap. -/
theorem rationalLeftBoundary_residual_eq_bridge {Ω : Type*}
    (W : ℝ≥0 → Ω → ℝ) (hcont : ∀ ω, Continuous fun t => W t ω)
    {b c d e : ℝ≥0} (hbc : b < c) (hcd : c ≤ d) (hde : d < e)
    (ω : Ω) (m : I) (hm : (m : ℝ) ≤ (b : ℝ)) :
    rationalExcursionLeftBoundary
        (bridgePlateauResidualPath W hcont b c d e ω) m =
      (excursionLeftBoundary (LISPowerLaw.bridgePath W hcont ω) m : ℝ) := by
  rw [rationalExcursionLeftBoundary_eq]
  congr 1
  apply excursionLeftBoundary_eq_of_eqOn_left
  intro t htm
  exact (bridgePlateauResidualPath_eq_bridgePath_before W hcont b c d e ω t
    hbc hcd hde (le_trans htm hm))

/-- A rational noise witness rules out a centered excursion interval whenever its argmin and gap
plateau bracket the reflected boundary. -/
theorem bridgeNoiseWitness_rules_out_equal_split {Ω : Type*}
    (W : ℝ≥0 → Ω → ℝ) (hcont : ∀ ω, Continuous fun t => W t ω) (ω : Ω)
    {b c d e : ℝ≥0} (hbc : b < c) (hcd : c ≤ d) (hde : d < e)
    (a₁ a₂ m : I) (ha : a₁ ≤ a₂) (ha₂B : (a₂ : ℝ) ≤ (b : ℝ))
    (harg : affineIntervalFirstArgmin (LISPowerLaw.bridgePath W hcont ω) a₁ a₂ = m)
    (hmB : (m : ℝ) ≤ (b : ℝ))
    (hleft : ({t : I | t ≤ m ∧ LISPowerLaw.bridgePath W hcont ω t <
      LISPowerLaw.bridgePath W hcont ω m}).Nonempty)
    (hright : ({t : I | m ≤ t ∧ LISPowerLaw.bridgePath W hcont ω t <
      LISPowerLaw.bridgePath W hcont ω m}).Nonempty)
    (hmin : IsLocalMin (fun t : I => LISPowerLaw.bridgePath W hcont ω t) m)
    (heq : (m : ℝ) - (excursionLeftBoundary (LISPowerLaw.bridgePath W hcont ω) m : ℝ) =
      (excursionRightBoundary (LISPowerLaw.bridgePath W hcont ω) m : ℝ) - (m : ℝ))
    (hnohit : LISPowerLaw.bridgePath W hcont ω
        (noiseReflectedPoint a₁ a₂ (bridgePlateauResidualPath W hcont b c d e ω)) ≠
      LISPowerLaw.bridgePath W hcont ω
        (noiseIntervalArgmin a₁ a₂ (bridgePlateauResidualPath W hcont b c d e ω))) :
    False := by
  let z := bridgePlateauResidualPath W hcont b c d e ω
  have hargZ : noiseIntervalArgmin a₁ a₂ z = m := by
    dsimp [noiseIntervalArgmin]
    exact bridgeIntervalArgmin_eq_residual W hcont hbc hcd hde a₁ a₂ ha ha₂B ω |>.symm.trans harg
  have hleftZ : noiseLeftBoundary a₁ a₂ z =
      (excursionLeftBoundary (LISPowerLaw.bridgePath W hcont ω) m : ℝ) := by
    dsimp [noiseLeftBoundary]
    rw [hargZ]
    exact rationalLeftBoundary_residual_eq_bridge W hcont hbc hcd hde ω m hmB
  have hreflect := equal_split_reflects_left_boundary_to_right
    (LISPowerLaw.bridgePath W hcont ω) m hleft hright hmin heq
  have hpoint : noiseReflectedPoint a₁ a₂ z = excursionRightBoundary
      (LISPowerLaw.bridgePath W hcont ω) m := by
    apply Subtype.ext
    have hbounds : 0 ≤ (excursionRightBoundary (LISPowerLaw.bridgePath W hcont ω) m : ℝ) ∧
        (excursionRightBoundary (LISPowerLaw.bridgePath W hcont ω) m : ℝ) ≤ 1 :=
      (excursionRightBoundary (LISPowerLaw.bridgePath W hcont ω) m).property
    simp only [noiseReflectedPoint]
    rw [hargZ, hleftZ]
    change max 0 (min 1 (2 * (m : ℝ) -
      (excursionLeftBoundary (LISPowerLaw.bridgePath W hcont ω) m : ℝ))) = _
    rw [hreflect.1, min_eq_right hbounds.2, max_eq_right hbounds.1]
  have hlevel := hreflect.2
  apply hnohit
  rw [hpoint, hargZ]
  exact hlevel
/-- A countable noise non-hit at a rational index contradicts a centered split isolated by that
same index. -/
theorem rationalSplitNoiseIndex_rules_out_equal_split {Ω : Type*}
    (W : ℝ≥0 → Ω → ℝ) (hcont : ∀ ω, Continuous fun t => W t ω) (ω : Ω)
    (w : RationalSplitNoiseIndex) (m : I)
    (hpq : (w.p : ℝ) < (w.q : ℝ))
    (hmq : (m : ℝ) < (w.q : ℝ))
    (harg : affineIntervalFirstArgmin (LISPowerLaw.bridgePath W hcont ω)
      w.leftPoint w.rightPoint = m)
    (hleft : ({t : I | t ≤ m ∧ LISPowerLaw.bridgePath W hcont ω t <
      LISPowerLaw.bridgePath W hcont ω m}).Nonempty)
    (hright : ({t : I | m ≤ t ∧ LISPowerLaw.bridgePath W hcont ω t <
      LISPowerLaw.bridgePath W hcont ω m}).Nonempty)
    (hmin : IsLocalMin (fun t : I => LISPowerLaw.bridgePath W hcont ω t) m)
    (heq : (m : ℝ) - (excursionLeftBoundary (LISPowerLaw.bridgePath W hcont ω) m : ℝ) =
      (excursionRightBoundary (LISPowerLaw.bridgePath W hcont ω) m : ℝ) - (m : ℝ))
    (hnohit : LISPowerLaw.bridgePath W hcont ω
        (noiseReflectedPoint w.leftPoint w.rightPoint
          (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
            w.gapSecondLeft w.gapRight ω)) ≠
      LISPowerLaw.bridgePath W hcont ω
        (noiseIntervalArgmin w.leftPoint w.rightPoint
          (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
            w.gapSecondLeft w.gapRight ω))) : False := by
  have hbc : w.gapLeft < w.gapFirstRight := by
    change (w.gapLeft : ℝ) < (w.gapFirstRight : ℝ)
    change (w.b : ℝ) < (w.c : ℝ)
    exact_mod_cast w.hbc
  have hcd : w.gapFirstRight ≤ w.gapSecondLeft := by
    change (w.gapFirstRight : ℝ) ≤ (w.gapSecondLeft : ℝ)
    change (w.c : ℝ) ≤ (w.d : ℝ)
    exact_mod_cast w.hcd
  have hde : w.gapSecondLeft < w.gapRight := by
    change (w.gapSecondLeft : ℝ) < (w.gapRight : ℝ)
    change (w.d : ℝ) < (w.e : ℝ)
    exact_mod_cast w.hde
  have ha : w.leftPoint ≤ w.rightPoint := by
    apply Subtype.coe_le_coe.mpr
    simpa [RationalSplitNoiseIndex.leftPoint, RationalSplitNoiseIndex.rightPoint,
      excursionRationalUnitPoint] using hpq.le
  have ha₂B : (w.rightPoint : ℝ) ≤ (w.gapLeft : ℝ) := by
    change (w.q : ℝ) ≤ (w.b : ℝ)
    exact w.hqpb.le
  have hmB : (m : ℝ) ≤ (w.gapLeft : ℝ) := by
    change (m : ℝ) ≤ (w.b : ℝ)
    exact le_of_lt (lt_trans hmq w.hqpb)
  exact bridgeNoiseWitness_rules_out_equal_split W hcont ω hbc hcd hde
    w.leftPoint w.rightPoint m ha ha₂B harg hmB hleft hright hmin heq hnohit

/-- Outside the null section event, the bridge cannot return to the argmin height at a reflected
point in the covariance plateau. -/
theorem ae_bridgePath_reflectedValue_ne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω)
    {b c d e : ℝ≥0} (hbc : b < c) (hcd : c ≤ d) (hde : d < e)
    (he1 : e ≤ 1) (hlen : (c : ℝ) - (b : ℝ) = (e : ℝ) - (d : ℝ))
    (a₁ a₂ : I) : ∀ᵐ ω ∂P,
      ((noiseIntervalArgmin a₁ a₂
        (bridgePlateauResidualPath W hcont b c d e ω) : ℝ) ≤ (b : ℝ)) →
      0 ≤ 2 * (noiseIntervalArgmin a₁ a₂
        (bridgePlateauResidualPath W hcont b c d e ω) : ℝ) -
          noiseLeftBoundary a₁ a₂ (bridgePlateauResidualPath W hcont b c d e ω) →
      2 * (noiseIntervalArgmin a₁ a₂
        (bridgePlateauResidualPath W hcont b c d e ω) : ℝ) -
          noiseLeftBoundary a₁ a₂ (bridgePlateauResidualPath W hcont b c d e ω) ≤ 1 →
      (c : ℝ) ≤ 2 * (noiseIntervalArgmin a₁ a₂
        (bridgePlateauResidualPath W hcont b c d e ω) : ℝ) -
          noiseLeftBoundary a₁ a₂ (bridgePlateauResidualPath W hcont b c d e ω) →
      2 * (noiseIntervalArgmin a₁ a₂
        (bridgePlateauResidualPath W hcont b c d e ω) : ℝ) -
          noiseLeftBoundary a₁ a₂ (bridgePlateauResidualPath W hcont b c d e ω) ≤ (d : ℝ) →
      LISPowerLaw.bridgePath W hcont ω
          (noiseReflectedPoint a₁ a₂ (bridgePlateauResidualPath W hcont b c d e ω)) ≠
        LISPowerLaw.bridgePath W hcont ω
          (noiseIntervalArgmin a₁ a₂ (bridgePlateauResidualPath W hcont b c d e ω)) := by
  filter_upwards [ae_noiseSectionValue_ne_zero hW hcont hbc hcd hde he1 hlen a₁ a₂]
    with ω hω
  intro hm hr0 hr1 hrc hrd
  have heq := bridgeNoiseSection_eq_bridgeValueDifference hbc hcd hde hlen a₁ a₂
    (bridgePlateauResidualPath W hcont b c d e ω)
    (bridgePlateauCoordinate W b c d e ω) hm hr0 hr1 hrc hrd
  have hbridge := bridgePath_eq_residual_add_profile W hcont b c d e ω
  rw [hbridge]
  intro hzero
  have hdiff :
      (bridgePlateauResidualPath W hcont b c d e ω +
        bridgePlateauProfile b c d e *
          ContinuousMap.const I (bridgePlateauCoordinate W b c d e ω))
          (noiseReflectedPoint a₁ a₂ (bridgePlateauResidualPath W hcont b c d e ω)) -
        (bridgePlateauResidualPath W hcont b c d e ω +
          bridgePlateauProfile b c d e *
            ContinuousMap.const I (bridgePlateauCoordinate W b c d e ω))
          (noiseIntervalArgmin a₁ a₂ (bridgePlateauResidualPath W hcont b c d e ω)) = 0 :=
    sub_eq_zero.mpr hzero
  rw [heq] at hdiff
  exact hω hdiff

/-- The fixed-witness bridge non-hit statement holds simultaneously for the countable family of
rational interval and gap choices. -/
theorem ae_all_rational_split_noise_nonhit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P, ∀ w : RationalSplitNoiseIndex,
      ((noiseIntervalArgmin w.leftPoint w.rightPoint
        (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
          w.gapSecondLeft w.gapRight ω) : ℝ) ≤ (w.gapLeft : ℝ)) →
      0 ≤ 2 * (noiseIntervalArgmin w.leftPoint w.rightPoint
        (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
          w.gapSecondLeft w.gapRight ω) : ℝ) -
        noiseLeftBoundary w.leftPoint w.rightPoint
          (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
            w.gapSecondLeft w.gapRight ω) →
      2 * (noiseIntervalArgmin w.leftPoint w.rightPoint
        (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
          w.gapSecondLeft w.gapRight ω) : ℝ) -
        noiseLeftBoundary w.leftPoint w.rightPoint
          (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
            w.gapSecondLeft w.gapRight ω) ≤ 1 →
      (w.gapFirstRight : ℝ) ≤ 2 * (noiseIntervalArgmin w.leftPoint w.rightPoint
        (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
          w.gapSecondLeft w.gapRight ω) : ℝ) -
        noiseLeftBoundary w.leftPoint w.rightPoint
          (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
            w.gapSecondLeft w.gapRight ω) →
      2 * (noiseIntervalArgmin w.leftPoint w.rightPoint
        (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
          w.gapSecondLeft w.gapRight ω) : ℝ) -
        noiseLeftBoundary w.leftPoint w.rightPoint
          (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
            w.gapSecondLeft w.gapRight ω) ≤ (w.gapSecondLeft : ℝ) →
      LISPowerLaw.bridgePath W hcont ω
          (noiseReflectedPoint w.leftPoint w.rightPoint
            (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
              w.gapSecondLeft w.gapRight ω)) ≠
        LISPowerLaw.bridgePath W hcont ω
          (noiseIntervalArgmin w.leftPoint w.rightPoint
            (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
              w.gapSecondLeft w.gapRight ω)) := by
  apply ae_forall_countable
  intro w
  have hbc : w.gapLeft < w.gapFirstRight := by
    change (w.gapLeft : ℝ) < (w.gapFirstRight : ℝ)
    change (w.b : ℝ) < (w.c : ℝ)
    exact_mod_cast w.hbc
  have hcd : w.gapFirstRight ≤ w.gapSecondLeft := by
    change (w.gapFirstRight : ℝ) ≤ (w.gapSecondLeft : ℝ)
    change (w.c : ℝ) ≤ (w.d : ℝ)
    exact_mod_cast w.hcd
  have hde : w.gapSecondLeft < w.gapRight := by
    change (w.gapSecondLeft : ℝ) < (w.gapRight : ℝ)
    change (w.d : ℝ) < (w.e : ℝ)
    exact_mod_cast w.hde
  have he1 : w.gapRight ≤ 1 := by
    change (w.gapRight : ℝ) ≤ (1 : ℝ)
    change (w.e : ℝ) ≤ 1
    exact_mod_cast w.he1
  have hlen : (w.gapFirstRight : ℝ) - (w.gapLeft : ℝ) =
      (w.gapRight : ℝ) - (w.gapSecondLeft : ℝ) := by
    change (w.c : ℝ) - (w.b : ℝ) = (w.e : ℝ) - (w.d : ℝ)
    exact w.hlen
  simpa [RationalSplitNoiseIndex.gapLeft, RationalSplitNoiseIndex.gapFirstRight,
    RationalSplitNoiseIndex.gapSecondLeft, RationalSplitNoiseIndex.gapRight] using
      ae_bridgePath_reflectedValue_ne hW hcont hbc hcd hde he1 hlen
        w.leftPoint w.rightPoint



/-- The projected non-hit event is unchanged when a random constant is added to the bridge
path: it only compares two path values. -/
theorem ae_all_rational_split_noise_nonhit_add_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P, ∀ w : RationalSplitNoiseIndex, ∀ x : ℝ,
      ((noiseIntervalArgmin w.leftPoint w.rightPoint
        (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
          w.gapSecondLeft w.gapRight ω) : ℝ) ≤ (w.gapLeft : ℝ)) →
      0 ≤ 2 * (noiseIntervalArgmin w.leftPoint w.rightPoint
        (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
          w.gapSecondLeft w.gapRight ω) : ℝ) -
        noiseLeftBoundary w.leftPoint w.rightPoint
          (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
            w.gapSecondLeft w.gapRight ω) →
      2 * (noiseIntervalArgmin w.leftPoint w.rightPoint
        (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
          w.gapSecondLeft w.gapRight ω) : ℝ) -
        noiseLeftBoundary w.leftPoint w.rightPoint
          (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
            w.gapSecondLeft w.gapRight ω) ≤ 1 →
      (w.gapFirstRight : ℝ) ≤ 2 * (noiseIntervalArgmin w.leftPoint w.rightPoint
        (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
          w.gapSecondLeft w.gapRight ω) : ℝ) -
        noiseLeftBoundary w.leftPoint w.rightPoint
          (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
            w.gapSecondLeft w.gapRight ω) →
      2 * (noiseIntervalArgmin w.leftPoint w.rightPoint
        (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
          w.gapSecondLeft w.gapRight ω) : ℝ) -
        noiseLeftBoundary w.leftPoint w.rightPoint
          (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
            w.gapSecondLeft w.gapRight ω) ≤ (w.gapSecondLeft : ℝ) →
      (LISPowerLaw.bridgePath W hcont ω + ContinuousMap.const I x)
          (noiseReflectedPoint w.leftPoint w.rightPoint
            (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
              w.gapSecondLeft w.gapRight ω)) ≠
        (LISPowerLaw.bridgePath W hcont ω + ContinuousMap.const I x)
          (noiseIntervalArgmin w.leftPoint w.rightPoint
            (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
              w.gapSecondLeft w.gapRight ω)) := by
  filter_upwards [ae_all_rational_split_noise_nonhit hW hcont] with ω hω
  intro w x harg h0 h1 hc hd
  have h := hω w harg h0 h1 hc hd
  intro heq
  apply h
  have heq' :
      (LISPowerLaw.bridgePath W hcont ω)
          (noiseReflectedPoint w.leftPoint w.rightPoint
            (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
              w.gapSecondLeft w.gapRight ω)) + x =
        (LISPowerLaw.bridgePath W hcont ω)
          (noiseIntervalArgmin w.leftPoint w.rightPoint
            (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
              w.gapSecondLeft w.gapRight ω)) + x := by
    simpa using heq
  exact add_right_cancel heq

/-- Almost surely, a Brownian bridge path has strict, pairwise value-distinct interior local
minima. -/
theorem ae_bridgePath_strictDistinctInteriorLocalMinima {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P,
      LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima
        (LISPowerLaw.bridgePath W hcont ω) := by
  filter_upwards [LISPowerLaw.Proofs.Regularity.ae_brownianBridge_distinct_local_min_values
    hW hcont] with ω hω
  exact LISPowerLaw.Proofs.Regularity.hasStrictDistinctInteriorLocalMinima_of_distinctValues
    (LISPowerLaw.bridgePath W hcont ω) hω

/-- Almost surely, any bridge local minimum with below-level points on both sides and a lower
terminal value cannot have a centered excursion interval. -/
theorem ae_bridgePath_no_equal_split_at_minima {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω)
    (hprops : ∀ᵐ ω ∂P,
      LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima
        (LISPowerLaw.bridgePath W hcont ω)) :
    ∀ᵐ ω ∂P, ∀ m : I, 0 < (m : ℝ) → (m : ℝ) < 1 →
      IsLocalMin (fun t : I => LISPowerLaw.bridgePath W hcont ω t) m →
      ({t : I | t ≤ m ∧ LISPowerLaw.bridgePath W hcont ω t <
        LISPowerLaw.bridgePath W hcont ω m}).Nonempty →
      ({t : I | m ≤ t ∧ LISPowerLaw.bridgePath W hcont ω t <
        LISPowerLaw.bridgePath W hcont ω m}).Nonempty →
      (m : ℝ) - (excursionLeftBoundary (LISPowerLaw.bridgePath W hcont ω) m : ℝ) ≠
        (excursionRightBoundary (LISPowerLaw.bridgePath W hcont ω) m : ℝ) - (m : ℝ) := by
  have hnonhit := ae_all_rational_split_noise_nonhit hW hcont
  filter_upwards [hprops, hnonhit] with ω hpropsω hnonhitω
  intro m hm₀ hm₁ hmin hleft hright heq
  obtain ⟨w, hpm, hmq, hqb, hbcR, hcr, hrd, hde, he1, hlen, hreflect,
    huniq, harg⟩ := exists_rationalSplitNoiseIndex_of_centeredSplit
      (LISPowerLaw.bridgePath W hcont ω) hpropsω m hm₀ hm₁ hmin hleft hright heq
  have hpq : (w.p : ℝ) < (w.q : ℝ) := lt_trans hpm hmq
  have hbc : w.gapLeft < w.gapFirstRight := by
    change (w.gapLeft : ℝ) < (w.gapFirstRight : ℝ)
    change (w.b : ℝ) < (w.c : ℝ)
    exact_mod_cast w.hbc
  have hcd : w.gapFirstRight ≤ w.gapSecondLeft := by
    change (w.gapFirstRight : ℝ) ≤ (w.gapSecondLeft : ℝ)
    change (w.c : ℝ) ≤ (w.d : ℝ)
    exact_mod_cast w.hcd
  have hde : w.gapSecondLeft < w.gapRight := by
    change (w.gapSecondLeft : ℝ) < (w.gapRight : ℝ)
    change (w.d : ℝ) < (w.e : ℝ)
    exact_mod_cast w.hde
  have hmB : (m : ℝ) ≤ (w.gapLeft : ℝ) := by
    change (m : ℝ) ≤ (w.b : ℝ)
    exact le_of_lt (lt_trans hmq hqb)
  have hresarg := rationalSplitNoiseIndex_residual_argmin_eq W hcont w ω hpq harg
  have hresbound : (noiseIntervalArgmin w.leftPoint w.rightPoint
      (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
        w.gapSecondLeft w.gapRight ω) : ℝ) ≤ (w.gapLeft : ℝ) := by
    rw [hresarg]
    exact hmB
  have hboundary := rationalLeftBoundary_residual_eq_bridge W hcont hbc hcd hde ω m hmB
  have hnoiseBoundary : noiseLeftBoundary w.leftPoint w.rightPoint
      (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
        w.gapSecondLeft w.gapRight ω) =
      (excursionLeftBoundary (LISPowerLaw.bridgePath W hcont ω) m : ℝ) := by
    dsimp [noiseLeftBoundary]
    rw [hresarg]
    exact hboundary
  have hexpr : 2 * (noiseIntervalArgmin w.leftPoint w.rightPoint
      (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
        w.gapSecondLeft w.gapRight ω) : ℝ) -
      noiseLeftBoundary w.leftPoint w.rightPoint
        (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
          w.gapSecondLeft w.gapRight ω) =
      (excursionRightBoundary (LISPowerLaw.bridgePath W hcont ω) m : ℝ) := by
    rw [hresarg, hnoiseBoundary]
    exact hreflect
  have hcR : (w.gapFirstRight : ℝ) ≤
      (excursionRightBoundary (LISPowerLaw.bridgePath W hcont ω) m : ℝ) := by
    change (w.c : ℝ) ≤ _
    exact le_of_lt hcr
  have hRd : (excursionRightBoundary (LISPowerLaw.bridgePath W hcont ω) m : ℝ) ≤
      (w.gapSecondLeft : ℝ) := by
    change _ ≤ (w.d : ℝ)
    exact le_of_lt hrd
  have hnot := hnonhitω w hresbound
  have hnohit : LISPowerLaw.bridgePath W hcont ω
        (noiseReflectedPoint w.leftPoint w.rightPoint
          (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
            w.gapSecondLeft w.gapRight ω)) ≠
      LISPowerLaw.bridgePath W hcont ω
        (noiseIntervalArgmin w.leftPoint w.rightPoint
          (bridgePlateauResidualPath W hcont w.gapLeft w.gapFirstRight
            w.gapSecondLeft w.gapRight ω)) := by
    apply hnot
    · rw [hexpr]
      exact (excursionRightBoundary (LISPowerLaw.bridgePath W hcont ω) m).property.1
    · rw [hexpr]
      exact (excursionRightBoundary (LISPowerLaw.bridgePath W hcont ω) m).property.2
    · rw [hexpr]
      exact hcR
    · rw [hexpr]
      exact hRd
  exact rationalSplitNoiseIndex_rules_out_equal_split W hcont ω w m hpq hmq harg
    hleft hright hmin heq hnohit
end LISPowerLaw.Proofs.ExcursionRegularity

end
