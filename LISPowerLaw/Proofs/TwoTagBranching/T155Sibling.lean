module

public import LISPowerLaw.Proofs.TwoTagBranching.T155JumpKernel
public import LISPowerLaw.Proofs.TwoTagBranching.T155Scaling
public import LISPowerLaw.Proofs.TwoTagBranching.T155BranchingSubset

/-! Condition on the excursion and first tag. The second tag selects a sibling with its length as mass. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TwoTagBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

noncomputable section

open FragmentCells LowerBoundCells

def splitLengths (f : C(I, ℝ)) (u v : I) : ℝ × ℝ :=
  let a := (twoTagStoppedBarrier f u v).toReal
  (taggedFragmentLength f u a, taggedFragmentLength f v a)

def splitWeight (l : ℝ) (x : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal ((x.1 * x.2) ^ (-l))

theorem measurable_splitWeight (l : ℝ) : Measurable (splitWeight l) := by
  unfold splitWeight
  fun_prop

theorem t155_good_split (f : C(I, ℝ)) (u v : I)
    (hp : Regularity.HasStrictDistinctInteriorLocalMinima f)
    (hpos : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < f t)
    (hu : IsRegularPoint f u) (hv : IsRegularPoint f v) (hne : u ≠ v) :
    twoTagSeparatingGuard f u v ∧ 0 < twoTagIntervalMinimum f u v := by
  obtain ⟨m, hm, hm', hmin⟩ := exists_unique_strict_min_between_regular_tags f hp hne hu hv
  have hu' := LowerBoundCells.IsRegularPoint.mem_Ioo hu
  have hv' := LowerBoundCells.IsRegularPoint.mem_Ioo hv
  have h0 := hpos m (lt_trans (lt_min hu'.1 hv'.1) hm)
    (lt_trans hm' (max_lt hu'.2 hv'.2))
  have huu : u ≠ m := by
    rintro rfl
    rcases le_total u v with h | h
    · simp [min_eq_left h] at hm
    · simp [max_eq_left h] at hm'
  have hvv : v ≠ m := by
    rintro rfl
    rcases le_total u v with h | h
    · simp [max_eq_right h] at hm'
    · simp [min_eq_right h] at hm
  unfold twoTagSeparatingGuard
  rw [twoTagIntervalMinimum_eq_of_strict_min f hm hm' hmin, max_eq_right h0.le]
  exact ⟨⟨hu', hv', hne, hmin u (min_le_left _ _) (le_max_left _ _) huu,
    hmin v (min_le_right _ _) (le_max_right _ _) hvv⟩, h0⟩

theorem t155_split_facts (f : C(I, ℝ)) (u v : I)
    (hg : twoTagSeparatingGuard f u v) (ha : 0 < twoTagIntervalMinimum f u v) :
    let a := twoTagIntervalMinimum f u v
    (twoTagStoppedBarrier f u v).toReal = a ∧
    u ∈ excursionFragment f a ∧ v ∈ excursionFragment f a ∧
    v ∉ taggedCell f u a ∧ ∀ r < a, v ∈ taggedCell f u r := by
  obtain ⟨hu, hv, hne, hU, hV⟩ := hg
  rw [max_eq_right ha.le] at hU hV
  obtain ⟨hb, _, _, hdis⟩ := twoTagStoppedBarrier_separates_at_positive_minimum f u v
    ⟨hu, hv, hne, hU, hV⟩ ha
  refine ⟨by rw [hb, EReal.toReal_coe], ⟨hu, hU⟩, ⟨hv, hV⟩,
    fun h => Set.disjoint_left.mp hdis h (mem_connectedComponentIn ⟨hv, hV⟩), ?_⟩
  intro r hr
  obtain ⟨m, _, he, hlow⟩ := exists_twoTagIntervalMinimum_minimizer f u v
  apply (mem_taggedCell_iff _ _ _ _).mpr
  intro z hz
  exact ⟨⟨lt_of_lt_of_le (lt_min hu.1 hv.1) hz.1,
    lt_of_le_of_lt hz.2 (max_lt hu.2 hv.2)⟩,
    hr.trans_le (he ▸ hlow z hz)⟩

/-- Before separation the two lengths coincide. If either first passage occurs strictly
before separation then both first passages, and hence both cells, coincide. -/
theorem t155_hit_after_split (f : C(I, ℝ)) (u v : I) (a : ℝ)
    (hpre : ∀ r < a, v ∈ taggedCell f u r) (ε : Set.Ioi (0 : ℝ))
    (hne : taggedCell f u (taggedHittingTime f u ε) ≠
      taggedCell f v (taggedHittingTime f v ε)) :
    a ≤ taggedHittingTime f u ε ∧ a ≤ taggedHittingTime f v ε := by
  have heq (r : ℝ) (hr : r < a) := taggedCell_eq_of_mem (hpre r hr)
  have aux (x y : I) (he : ∀ r < a, taggedCell f x r = taggedCell f y r) :
      min a (taggedHittingTime f y ε) ≤ taggedHittingTime f x ε := by
    by_contra! h
    obtain ⟨r, hr, hlen, hr'⟩ :=
      (KillingEstimates.taggedHittingTime_lt_iff_exists_height _ _ _ _).mp h
    obtain ⟨hra, hry⟩ := lt_min_iff.mp hr'
    rw [taggedFragmentLength, he r hra] at hlen
    exact (not_le_of_gt hry) (csInf_le (taggedHittingTime_set_nonempty f y ε).2 ⟨hr, hlen⟩)
  have h1 := aux u v (fun r hr => (heq r hr).symm)
  have h2 := aux v u heq
  by_contra hbad
  have h : taggedHittingTime f u ε < a ∨ taggedHittingTime f v ε < a := by
    simpa only [not_le, not_and_or] using hbad
  have he : taggedHittingTime f u ε = taggedHittingTime f v ε := by
    rcases min_le_iff.mp h1 with h1 | h1 <;> rcases min_le_iff.mp h2 with h2 | h2 <;>
      rcases h with h | h <;> linarith
  rw [he] at h hne
  exact hne (heq _ (h.elim id id)).symm

private abbrev SplitAtom (f : C(I, ℝ)) (s : ℕ → Sign) (u : I) :=
  {x : ℝ × Sign // 0 < x.1 ∧ x.1 ∈ branchingHeights f s x.2 ∧
    0 < taggedFragmentLength f u x.1 ∧
    taggedFragmentLength f u x.1 < taggedFragmentLengthLeft f u x.1}

private theorem countable_atoms (f : C(I, ℝ)) (s : ℕ → Sign) (u : I) :
    Countable (SplitAtom f s u) := by
  choose q hq hq' using fun i : SplitAtom f s u => exists_rat_btwn i.2.2.2.2
  have horder (i j : SplitAtom f s u) (h : i.val.1 < j.val.1) : q j < q i := by
    have hle : taggedFragmentLengthLeft f u j.val.1 ≤ taggedFragmentLength f u i.val.1 :=
      ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact ENNReal.toReal_nonneg⟩
        (⟨_, h⟩ : Set.Iio j.val.1)
    exact_mod_cast (hq' j).trans_le (hle.trans (hq i).le) |>.trans_le le_rfl
  have hinj : Function.Injective (fun i : SplitAtom f s u => (q i, i.val.2)) := by
    intro i j he
    obtain ⟨heq, hsg⟩ := Prod.mk.inj he
    refine Subtype.ext (Prod.ext ?_ hsg)
    exact le_antisymm (le_of_not_gt (fun h => (horder j i h).ne heq))
      (le_of_not_gt (fun h => (horder i j h).ne heq.symm))
  exact hinj.countable

private def sibling (f : C(I, ℝ)) (u : I) (a : ℝ) : Set I :=
  (⋂ r ∈ Set.Iio a, taggedCell f u r) \ taggedCell f u a

private theorem sibling_meas (f : C(I, ℝ)) (u : I) (a : ℝ) :
    MeasurableSet (sibling f u a) :=
  (Set.ordConnected_iInter fun r => Set.ordConnected_iInter fun _ =>
    ordConnected_taggedCell f u r).measurableSet.diff (isOpen_taggedCell f u a).measurableSet

private theorem sibling_mass (f : C(I, ℝ)) (u : I) (a : ℝ) :
    volume (sibling f u a) = ENNReal.ofReal
      (taggedFragmentLengthLeft f u a - taggedFragmentLength f u a) := by
  have hsub : taggedCell f u a ⊆ ⋂ r ∈ Set.Iio a, taggedCell f u r :=
    fun _ hx => Set.mem_iInter₂.mpr fun _ hr => taggedCell_antitone f u hr.le hx
  rw [sibling, measure_sdiff hsub (isOpen_taggedCell f u a).measurableSet.nullMeasurableSet
    (measure_ne_top _ _), taggedFragmentLengthLeft_eq, ENNReal.ofReal_sub _ (show 0 ≤ taggedFragmentLength f u a from ENNReal.toReal_nonneg),
    ENNReal.ofReal_toReal (measure_ne_top _ _), ofReal_taggedFragmentLength_eq_volume]

private theorem exists_sibling_atom (f : C(I, ℝ)) (s : ℕ → Sign) (u v : I)
    (hp : Regularity.HasStrictDistinctInteriorLocalMinima f)
    (hpos : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < f t)
    (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hu : IsRegularPoint f u) (hv : IsRegularPoint f v) (hne : u ≠ v) :
    ∃ i : SplitAtom f s u, v ∈ sibling f u i.val.1 ∧
      splitLengths f u v = (taggedFragmentLength f u i.val.1,
        taggedFragmentLengthLeft f u i.val.1 - taggedFragmentLength f u i.val.1) := by
  obtain ⟨hg, ha⟩ := t155_good_split f u v hp hpos hu hv hne
  obtain ⟨hb, hU, hV, hn, hpre⟩ := t155_split_facts f u v hg ha
  obtain ⟨m, hm, hm', hmin⟩ := exists_unique_strict_min_between_regular_tags f hp hne hu hv
  have he := twoTagIntervalMinimum_eq_of_strict_min f hm hm' hmin
  have hx : min u v ∈ Set.Ioo (0 : I) 1 :=
    ⟨lt_min hg.1.1 hg.2.1.1, (min_le_left _ _).trans_lt hg.1.2⟩
  have hy : max u v ∈ Set.Ioo (0 : I) 1 :=
    ⟨hg.1.1.trans_le (le_max_left _ _), max_lt hg.1.2 hg.2.1.2⟩
  obtain ⟨hi, _, hw⟩ := localMinPackage_of_strictUniqueMinBetween f hx hy hm hm' hmin
  obtain ⟨hl, hr⟩ := uniqueMin_endpoints_mem_splitCell f ⟨hi, hw⟩ hx hy hm hm' hmin
  have hm0 : f 0 < f m := by rw [h0, ← he]; exact ha
  have hm1 : f 1 < f m := by rw [h1, ← he]; exact ha
  have hl' := taggedFragmentLength_leftSplit f ⟨hi, hw⟩ hm0 hm1 hp hl hm
  have hr' := taggedFragmentLength_rightSplit f ⟨hi, hw⟩ hm0 hm1 hp hr hm'
  have hlen : taggedFragmentLength f v (twoTagIntervalMinimum f u v) =
      taggedFragmentLengthLeft f u (twoTagIntervalMinimum f u v) -
        taggedFragmentLength f u (twoTagIntervalMinimum f u v) := by
    rw [he]
    rcases le_total u v with huv | hvu
    · rw [min_eq_left huv] at hl'
      rw [max_eq_right huv] at hr'
      exact hr'.1.trans hl'.2.symm
    · rw [min_eq_right hvu] at hl'
      rw [max_eq_left hvu] at hr'
      exact hl'.1.trans hr'.2.symm
  obtain ⟨sg, hsg⟩ := Setup.W3Perm.exists_minSign f s
    (show Setup.W3Perm.IsMinPt f (min u v) (max u v) m from ⟨hm, hm', hmin⟩)
  have hfu : 0 < taggedFragmentLength f u (twoTagIntervalMinimum f u v) :=
    ENNReal.toReal_pos (volume_taggedCell_pos hU).ne' (measure_ne_top _ _)
  have hfv : 0 < taggedFragmentLength f v (twoTagIntervalMinimum f u v) :=
    ENNReal.toReal_pos (volume_taggedCell_pos hV).ne' (measure_ne_top _ _)
  refine ⟨⟨(twoTagIntervalMinimum f u v, sg), ha, ⟨m, hi, hsg, he.symm⟩, hfu,
    sub_pos.mp (hlen ▸ hfv)⟩, ⟨Set.mem_iInter₂.mpr hpre, hn⟩, ?_⟩
  simp only [splitLengths, hb, hlen]


/-- Integrate the sibling indicators over the second tag before compensating the marked
jump measure. No measurable enumeration of jumps across sample paths is required. -/
theorem t155_sibling_integral_le (f : C(I, ℝ)) (s : ℕ → Sign) (u : I)
    (hp : Regularity.HasStrictDistinctInteriorLocalMinima f)
    (hpos : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < f t)
    (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hu : IsRegularPoint f u) (hv : ∀ᵐ v ∂volume, IsRegularPoint f v)
    (hX : Monotone (fun b => (taggedLampertiXi f u b).toReal))
    (hzero : (taggedLampertiXi f u 0).toReal = 0) (l : ℝ) (hl : l < 1 / 2) :
    (∫⁻ v, splitWeight l (splitLengths f u v) ∂volume) ≤
      ∫⁻ z, splitKernel l (Function.leftLim (fun b => (taggedLampertiXi f u b).toReal) z.1,
        (z.2.1 : ℝ)) ∂taggedMarkedJumpMeasure f s u := by
  have : Countable (SplitAtom f s u) := countable_atoms f s u
  let W (i : SplitAtom f s u) := splitWeight l (taggedFragmentLength f u i.val.1,
    taggedFragmentLengthLeft f u i.val.1 - taggedFragmentLength f u i.val.1)
  let G (i : SplitAtom f s u) := (sibling f u i.val.1).indicator (fun _ => W i)
  have hmeas (i) : Measurable (G i) := measurable_const.indicator (sibling_meas _ _ _)
  refine le_trans (b := ∫⁻ v, ∑' i, G i v ∂volume) (lintegral_mono_ae ?_) ?_
  · have hne : ∀ᵐ v ∂(volume : Measure I), u ≠ v := by
      rw [ae_iff]
      simp
    filter_upwards [hv, hne] with v hreg hne'
    obtain ⟨i, hi, heq⟩ := exists_sibling_atom f s u v hp hpos h0 h1 hu hreg hne'
    refine le_trans ?_ (le_tsum (fun j => G j v) i)
    rw [heq, show G i v = W i from Set.indicator_of_mem hi _]
  · rw [lintegral_tsum (fun i => (hmeas i).aemeasurable), taggedMarkedJumpMeasure,
      lintegral_sum_measure]
    apply tsum_le_tsum
    intro i
    dsimp only [G]
    rw [lintegral_indicator (sibling_meas _ _ _), setLIntegral_const,
      sibling_mass, lintegral_dirac]
    exact t155_jump_mass_le l _ _ _ hl i.2.2.2.1 i.2.2.2.2
      (t155_prejump_le f u i.val.1 i.2.1 i.2.2.2.1 hX hzero)

universe u

private theorem split_integral_eq {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs : AEMeasurable s P)
    (hU : HasLaw U (volume : Measure I) P) (hV : HasLaw V (volume : Measure I) P)
    (hUV : IndepFun U V P)
    (hUVind : IndepFun (fun ω => (U ω, V ω)) (fun ω => ((fun t => e ω t), s ω)) P)
    (l : ℝ) :
    (∫⁻ ω, splitWeight l (splitLengths (e ω) (U ω) (V ω)) ∂P) =
      ∫⁻ ω, ∫⁻ v, splitWeight l (splitLengths (e ω) (U ω) v) ∂volume ∂P := by
  let Z := (C(I, ℝ) × (ℕ → Sign)) × I × I
  let g : Z → ℝ≥0∞ := fun z => splitWeight l (splitLengths z.1.1 z.2.1 z.2.2)
  have hg : Measurable g := (measurable_splitWeight l).comp
    (measurable_t155_twoTagStoppedCellLengths (fun z : Z => z.1.1)
      (fun z => z.2.1) (fun z => z.2.2) measurable_fst.fst measurable_snd.fst measurable_snd.snd)
  let k : Z → ℝ≥0∞ := fun z => ∫⁻ v, g (z.1, z.2.1, v) ∂volume
  have hk : Measurable k := Measurable.lintegral_prod_right
    (hg.comp (show Measurable (fun z : Z × I => (z.1.1, z.1.2.1, z.2)) by unfold Z; fun_prop))
  have H := twoTag_continuous_state_pair_hasLaw_prod P e s U V he_meas hs hU hV hUV hUVind
  refine (H.lintegral_comp hg.aemeasurable).trans (Eq.trans ?_
    (H.lintegral_comp hk.aemeasurable).symm)
  rw [lintegral_prod _ hg.aemeasurable, lintegral_prod _ hk.aemeasurable]
  apply lintegral_congr
  intro z
  rw [lintegral_prod (fun y => g (z, y)) (hg.comp (measurable_const.prodMk measurable_id)).aemeasurable,
    lintegral_prod (fun y => k (z, y)) (hk.comp (measurable_const.prodMk measurable_id)).aemeasurable]
  simp [k]

theorem t155_inverse_moment {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P) (hV : HasLaw V (volume : Measure I) P)
    (hUV : IndepFun U V P)
    (hUVind : IndepFun (fun ω => (U ω, V ω)) (fun ω => ((fun t => e ω t), s ω)) P)
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h126 : GateStatements.taggedXi_compensation.{u}) :
    (∫⁻ ω, splitWeight (lambdaLower ⟨p, hp0, hp1⟩)
      (splitLengths (e ω) (U ω) (V ω)) ∂P) < ⊤ := by
  let l := lambdaLower ⟨p, hp0, hp1⟩
  obtain ⟨hl, hl'⟩ := (lambdaLower_spec ⟨p, hp0, hp1⟩).1
  have hind := (twoTag_indep_state hUVind).1.symm
  have hX := (h119 P e U he_meas he hU (hind.comp measurable_fst measurable_id)).2.1
  have H := h126 P p hp0 hp1 e s U he_meas he hs hes hU hind (splitKernel l)
    (measurable_splitKernel l)
  rw [split_integral_eq P e s U V he_meas hs.aemeasurable hU hV hUV hUVind]
  apply lt_of_le_of_lt _ (H.trans_lt (t155_compensated_integral_lt_top P _ hX l hl hl'))
  apply lintegral_mono_ae
  filter_upwards [ae_regularPathBundle e he_meas he,
    ae_twoTag_regular_points e s U V he_meas hs.aemeasurable he hU hV hUVind,
    Regularity.ae_volume_not_isRegularPoint he_meas he, hX.2.1] with ω hw ht hv hx
  obtain ⟨hp, _, _, hpos, h0, h1, _⟩ := hw
  exact t155_sibling_integral_le _ _ _ hp hpos h0 h1 ht.1 (ae_iff.mpr hv) hx.2.1 hx.1 l hl'

end

end LISPowerLaw.Proofs.TwoTagBranching

end
