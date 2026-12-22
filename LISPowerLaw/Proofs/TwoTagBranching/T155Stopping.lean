module

public import LISPowerLaw.Proofs.TwoTagBranching.T155Separating
public import LISPowerLaw.Proofs.TwoTagBranching.T155Survival

/-! Stopping-height and two-child partition consequences for T155. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TwoTagBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

universe u

/-- A strict local minimum has at most one sign under the canonical least-rational-interval
indexing used by `MinSign`. -/
theorem minSign_unique_sign (f : I → ℝ) (s : ℕ → Sign) (m : I)
    {sg₁ sg₂ : Sign} (h₁ : MinSign f s m sg₁) (h₂ : MinSign f s m sg₂) :
    sg₁ = sg₂ := by
  rcases h₁ with ⟨j, hj, hleastj, hsj⟩
  rcases h₂ with ⟨k, hk, hleastk, hsk⟩
  have hEq : j = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hjk | hkj
    · exact hleastk j hjk hj
    · exact hleastj k hkj hk
  subst k
  calc
    sg₁ = s j := hsj.symm
    _ = sg₂ := hsk
/-- For a fixed rational child interval, `cellSignRelation` cannot assign two signs: its unique
child minimum determines one parent point, whose canonical `MinSign` is unique. -/
theorem cellSignRelation_unique_sign (f : C(I, ℝ)) (s : ℕ → Sign)
    (a c : I) (hac : a < c) (h : ℝ) (j : ℕ) {sg₁ sg₂ : Sign}
    (h₁ : cellSignRelation f s a c hac h j sg₁)
    (h₂ : cellSignRelation f s a c hac h j sg₂) : sg₁ = sg₂ := by
  rcases h₁ with ⟨u₁, m₁, hu₁, hmin₁, hm₁, hsign₁⟩
  rcases h₂ with ⟨u₂, m₂, hu₂, hmin₂, hm₂, hsign₂⟩
  have huEq : u₁ = u₂ := by
    by_contra hne
    have hne21 : u₂ ≠ u₁ := fun heq => hne heq.symm
    have hlt₁ := hmin₁.2.2 u₂ hmin₂.1.le hmin₂.2.1.le hne21
    have hlt₂ := hmin₂.2.2 u₁ hmin₁.1.le hmin₁.2.1.le hne
    linarith
  have hmEq : m₁ = m₂ := by
    apply Subtype.ext
    rw [hm₁, hm₂, huEq]
  subst m₂
  exact minSign_unique_sign f s m₁ hsign₁ hsign₂
/-- The guard that makes the clipped interval minimum a finite stopped barrier. -/
def twoTagSeparatingGuard (f : C(I, ℝ)) (u v : I) : Prop :=
  u ∈ Set.Ioo (0 : I) 1 ∧ v ∈ Set.Ioo (0 : I) 1 ∧ u ≠ v ∧
    max 0 (twoTagIntervalMinimum f u v) < f u ∧
    max 0 (twoTagIntervalMinimum f u v) < f v

/-- Any finite stopped-barrier cut certifies the separating guard. -/
theorem twoTagStoppedBarrier_le_guard (f : C(I, ℝ)) (u v : I) {h : ℝ}
    (hτ : twoTagStoppedBarrier f u v ≤ (h : EReal)) :
    twoTagSeparatingGuard f u v := by
  by_cases hG : twoTagSeparatingGuard f u v
  · exact hG
  · have hG' : ¬ (u ∈ Set.Ioo (0 : I) 1 ∧ v ∈ Set.Ioo (0 : I) 1 ∧
        u ≠ v ∧ max 0 (twoTagIntervalMinimum f u v) < f u ∧
        max 0 (twoTagIntervalMinimum f u v) < f v) := by
      simpa [twoTagSeparatingGuard] using hG
    have hbad : False := by
      dsimp [twoTagStoppedBarrier] at hτ
      simp only [ite_eq_right hG'] at hτ
      simp at hτ
    exact hbad.elim

/-- If two interior tags lie in the same positive excursion component, the path minimum on
between them is strictly positive. -/
theorem twoTagIntervalMinimum_pos_of_sameZeroCell
    (f : C(I, ℝ)) (u v : I)
    (hu : u ∈ Set.Ioo (0 : I) 1) (hv : v ∈ Set.Ioo (0 : I) 1)
    (hUf : 0 < f u) (hVf : 0 < f v)
    (hcell : taggedCell f u 0 = taggedCell f v 0) :
    0 < twoTagIntervalMinimum f u v := by
  have huFrag : u ∈ excursionFragment f 0 := ⟨hu, hUf⟩
  have hvFrag : v ∈ excursionFragment f 0 := ⟨hv, hVf⟩
  have huMember : u ∈ taggedCell f u 0 := mem_connectedComponentIn huFrag
  have hvMember : v ∈ taggedCell f v 0 := mem_connectedComponentIn hvFrag
  have hvInU : v ∈ taggedCell f u 0 := by rw [hcell]; exact hvMember
  obtain ⟨m, hm, hvalue, _hmin⟩ := exists_twoTagIntervalMinimum_minimizer f u v
  have hmU : m ∈ Set.uIcc u v := by
    rcases le_total u v with huv | hvu
    · simpa [Set.uIcc_of_le huv, min_eq_left huv, max_eq_right huv] using hm
    · simpa [Set.uIcc_of_ge hvu, min_eq_right hvu, max_eq_left hvu] using hm
  have hmCell : m ∈ taggedCell f u 0 :=
    (FragmentCells.ordConnected_taggedCell f u 0).uIcc_subset huMember hvInU hmU
  have hmFrag := (FragmentCells.mem_taggedCell_iff f u m 0).mp hmCell
  have hmIn : m ∈ excursionFragment f 0 := hmFrag Set.right_mem_uIcc
  rw [← hvalue]
  exact hmIn.2

/-- A positive minimum throughout the interval puts both tags in the same zero-level
excursion cell. -/
theorem twoTagZeroCell_eq_of_positive_intervalMinimum
    (f : C(I, ℝ)) (u v : I)
    (hu : u ∈ Set.Ioo (0 : I) 1) (hv : v ∈ Set.Ioo (0 : I) 1)
    (hpos : 0 < twoTagIntervalMinimum f u v) :
    taggedCell f u 0 = taggedCell f v 0 := by
  obtain ⟨m, hm, hvalue, hmin⟩ := exists_twoTagIntervalMinimum_minimizer f u v
  have huMin : min u v ≤ u ∧ u ≤ max u v := ⟨min_le_left _ _, le_max_left _ _⟩
  have hvMin : min u v ≤ v ∧ v ≤ max u v := ⟨min_le_right _ _, le_max_right _ _⟩
  have hminU : twoTagIntervalMinimum f u v ≤ f u := by rw [← hvalue]; exact hmin u huMin
  have hminV : twoTagIntervalMinimum f u v ≤ f v := by rw [← hvalue]; exact hmin v hvMin
  have hUf : 0 < f u := lt_of_lt_of_le hpos hminU
  have hVf : 0 < f v := lt_of_lt_of_le hpos hminV
  have huFrag : u ∈ excursionFragment f 0 := ⟨hu, hUf⟩
  have huMember : u ∈ taggedCell f u 0 := mem_connectedComponentIn huFrag
  have hseg : Set.uIcc u v ⊆ excursionFragment f 0 := by
    intro x hx
    have hxIcc : x ∈ Set.Icc (min u v) (max u v) := by
      rcases le_total u v with huv | hvu
      · simpa [Set.uIcc_of_le huv, min_eq_left huv, max_eq_right huv] using hx
      · simpa [Set.uIcc_of_ge hvu, min_eq_right hvu, max_eq_left hvu] using hx
    have hxMin : twoTagIntervalMinimum f u v ≤ f x := by rw [← hvalue]; exact hmin x hxIcc
    have hxPos : 0 < f x := lt_of_lt_of_le hpos hxMin
    have hxInterior : x ∈ Set.Ioo (0 : I) 1 := by
      have hlo : (0 : ℝ) < (min u v : ℝ) := lt_min hu.1 hv.1
      have hhi : (max u v : ℝ) < 1 := max_lt_iff.mpr ⟨hu.2, hv.2⟩
      constructor
      · exact_mod_cast lt_of_lt_of_le hlo hxIcc.1
      · exact_mod_cast lt_of_le_of_lt hxIcc.2 hhi
    exact ⟨hxInterior, hxPos⟩
  have hvMemberU : v ∈ taggedCell f u 0 := by
    change v ∈ connectedComponentIn (excursionFragment f 0) u
    exact isPreconnected_uIcc.subset_connectedComponentIn Set.left_mem_uIcc hseg Set.right_mem_uIcc
  have hcellEq : taggedCell f u 0 = taggedCell f v 0 := by
    change connectedComponentIn (excursionFragment f 0) u =
      connectedComponentIn (excursionFragment f 0) v
    exact connectedComponentIn_eq hvMemberU
  exact hcellEq

/-- At a positive separating minimum, the stopped barrier is that minimum and the two
endpoint tags occupy distinct live cells. -/
theorem twoTagStoppedBarrier_separates_at_positive_minimum
    (f : C(I, ℝ)) (u v : I)
    (hgood : u ∈ Set.Ioo (0 : I) 1 ∧ v ∈ Set.Ioo (0 : I) 1 ∧ u ≠ v ∧
      twoTagIntervalMinimum f u v < f u ∧ twoTagIntervalMinimum f u v < f v)
    (hpos : 0 < twoTagIntervalMinimum f u v) :
    twoTagStoppedBarrier f u v = (twoTagIntervalMinimum f u v : EReal) ∧
      (taggedCell f u (twoTagIntervalMinimum f u v)).Nonempty ∧
      (taggedCell f v (twoTagIntervalMinimum f u v)).Nonempty ∧
      Disjoint (taggedCell f u (twoTagIntervalMinimum f u v))
        (taggedCell f v (twoTagIntervalMinimum f u v)) := by
  rcases hgood with ⟨hu, hv, huv, hU, hV⟩
  have hmin_nonneg : 0 ≤ twoTagIntervalMinimum f u v := hpos.le
  have hU' : max 0 (twoTagIntervalMinimum f u v) < f u := by
    rw [max_eq_right hmin_nonneg]
    exact hU
  have hV' : max 0 (twoTagIntervalMinimum f u v) < f v := by
    rw [max_eq_right hmin_nonneg]
    exact hV
  have hguard : u ∈ Set.Ioo (0 : I) 1 ∧ v ∈ Set.Ioo (0 : I) 1 ∧
      u ≠ v ∧ max 0 (twoTagIntervalMinimum f u v) < f u ∧
      max 0 (twoTagIntervalMinimum f u v) < f v := ⟨hu, hv, huv, hU', hV'⟩
  have hbarrier : twoTagStoppedBarrier f u v =
      (twoTagIntervalMinimum f u v : EReal) := by
    unfold twoTagStoppedBarrier
    rw [ite_eq_left hguard]
    exact congrArg (fun x : ℝ => (x : EReal)) (max_eq_right hmin_nonneg)
  obtain ⟨m, hm, hvalue, hmin⟩ := exists_twoTagIntervalMinimum_minimizer f u v
  have huFrag : u ∈ excursionFragment f (twoTagIntervalMinimum f u v) :=
    ⟨hu, hU⟩
  have hvFrag : v ∈ excursionFragment f (twoTagIntervalMinimum f u v) :=
    ⟨hv, hV⟩
  have huNe : (taggedCell f u (twoTagIntervalMinimum f u v)).Nonempty :=
    ⟨u, mem_connectedComponentIn huFrag⟩
  have hvNe : (taggedCell f v (twoTagIntervalMinimum f u v)).Nonempty :=
    ⟨v, mem_connectedComponentIn hvFrag⟩
  have hmBarrier : f m ≤ twoTagIntervalMinimum f u v := by rw [hvalue]
  have hdisj : Disjoint (taggedCell f u (twoTagIntervalMinimum f u v))
      (taggedCell f v (twoTagIntervalMinimum f u v)) := by
    rcases lt_or_gt_of_ne huv with huv' | hvu
    · have hmi : m ∈ Set.Icc u v := by
        simpa [min_eq_left huv'.le, max_eq_right huv'.le] using hm
      exact taggedCells_disjoint_of_between_point_below f _ huv' hmi hmBarrier
    · have hmi : m ∈ Set.Icc v u := by
        simpa [min_eq_right hvu.le, max_eq_left hvu.le] using hm
      rw [disjoint_comm]
      exact taggedCells_disjoint_of_between_point_below f _ hvu hmi hmBarrier
  exact ⟨hbarrier, huNe, hvNe, hdisj⟩

/-- Replace the two almost-everywhere measurable tags by measurable versions while preserving
their laws and both independence relations. -/
theorem exists_measurable_twoTag_versions
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (U V : Ω → I)
    (hU : HasLaw U (volume : Measure I) P)
    (hV : HasLaw V (volume : Measure I) P)
    (hUV : IndepFun U V P)
    {X : Ω → β}
    (hUVind : IndepFun (fun ω => (U ω, V ω)) X P) :
    ∃ U' V' : Ω → I,
      Measurable U' ∧ Measurable V' ∧
      U' =ᵐ[P] U ∧ V' =ᵐ[P] V ∧
      HasLaw U' (volume : Measure I) P ∧ HasLaw V' (volume : Measure I) P ∧
      IndepFun U' V' P ∧
      IndepFun (fun ω => (U' ω, V' ω)) X P := by
  let U' := hU.aemeasurable.mk U
  let V' := hV.aemeasurable.mk V
  have hUm : Measurable U' := hU.aemeasurable.measurable_mk
  have hVm : Measurable V' := hV.aemeasurable.measurable_mk
  have hUeq : U =ᵐ[P] U' := hU.aemeasurable.ae_eq_mk
  have hVeq : V =ᵐ[P] V' := hV.aemeasurable.ae_eq_mk
  have hUlaw : HasLaw U' (volume : Measure I) P := hU.congr hUeq.symm
  have hVlaw : HasLaw V' (volume : Measure I) P := hV.congr hVeq.symm
  have hUV' : IndepFun U' V' P := hUV.congr hUeq hVeq
  have hUVind' : IndepFun (fun ω => (U' ω, V' ω)) X P :=
    hUVind.congr (hUeq.prodMk hVeq) Filter.EventuallyEq.rfl
  exact ⟨U', V', hUm, hVm, hUeq.symm, hVeq.symm, hUlaw, hVlaw, hUV', hUVind'⟩

/-- At height zero, two live cells have the same interval exactly when their endpoint pairs
agree. -/
def twoTagAliveSameAtZero (f : C(I, ℝ)) (u v : I) : Prop :=
  sInf (taggedCell f u 0) < sSup (taggedCell f u 0) ∧
  sInf (taggedCell f v 0) < sSup (taggedCell f v 0) ∧
  (sInf (taggedCell f u 0), sSup (taggedCell f u 0)) =
    (sInf (taggedCell f v 0), sSup (taggedCell f v 0))

theorem taggedCell_endpoint_length_pos_of_nonempty
    (f : C(I, ℝ)) (t : I) (r : ℝ) (hne : (taggedCell f t r).Nonempty) :
    sInf (taggedCell f t r) < sSup (taggedCell f t r) := by
  have hne' := hne
  obtain ⟨x, hx⟩ := hne
  have hrep := taggedCell_eq_Ioo_endpoints f t r hne' 
  rw [hrep] at hx
  exact hx.1.trans hx.2

theorem taggedCell_eq_of_endpoint_pair_eq
    (f : C(I, ℝ)) (u v : I) (r : ℝ)
    (hu : (taggedCell f u r).Nonempty) (hv : (taggedCell f v r).Nonempty)
    (hpair : (sInf (taggedCell f u r), sSup (taggedCell f u r)) =
      (sInf (taggedCell f v r), sSup (taggedCell f v r))) :
    taggedCell f u r = taggedCell f v r := by
  obtain ⟨hInf, hSup⟩ := Prod.mk.inj hpair
  rw [taggedCell_eq_Ioo_endpoints f u r hu, taggedCell_eq_Ioo_endpoints f v r hv,
    hInf, hSup]

theorem twoTagAliveSameAtZero_iff_cell_eq (f : C(I, ℝ)) (u v : I) :
    twoTagAliveSameAtZero f u v ↔
      (taggedCell f u 0).Nonempty ∧ (taggedCell f v 0).Nonempty ∧
        taggedCell f u 0 = taggedCell f v 0 := by
  constructor
  · rintro ⟨huLen, hvLen, hpair⟩
    have huNe : (taggedCell f u 0).Nonempty := by
      by_contra h
      have hEmpty : taggedCell f u 0 = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      simp [hEmpty] at huLen
    have hvNe : (taggedCell f v 0).Nonempty := by
      by_contra h
      have hEmpty : taggedCell f v 0 = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      simp [hEmpty] at hvLen
    exact ⟨huNe, hvNe, taggedCell_eq_of_endpoint_pair_eq f u v 0 huNe hvNe hpair⟩
  · rintro ⟨huNe, hvNe, hcell⟩
    have huLen := taggedCell_endpoint_length_pos_of_nonempty f u 0 huNe
    have hvLen := taggedCell_endpoint_length_pos_of_nonempty f v 0 hvNe
    exact ⟨huLen, hvLen, by rw [hcell]⟩

/-- Under the separating guard, the minimum is positive exactly when the two tags are still in
one live cell at level zero. -/
theorem twoTagSeparatingGuard_and_min_pos_iff_sameZeroCell
    (f : C(I, ℝ)) (u v : I) (hG : twoTagSeparatingGuard f u v) :
    0 < twoTagIntervalMinimum f u v ↔ twoTagAliveSameAtZero f u v := by
  rcases hG with ⟨hu, hv, huv, hU, hV⟩
  constructor
  · intro hpos
    have hcell := twoTagZeroCell_eq_of_positive_intervalMinimum f u v hu hv hpos
    have huFrag : u ∈ excursionFragment f 0 :=
      ⟨hu, lt_of_le_of_lt (le_max_left 0 _) hU⟩
    have hvFrag : v ∈ excursionFragment f 0 :=
      ⟨hv, lt_of_le_of_lt (le_max_left 0 _) hV⟩
    have huNe : (taggedCell f u 0).Nonempty := ⟨u, mem_connectedComponentIn huFrag⟩
    have hvNe : (taggedCell f v 0).Nonempty := ⟨v, mem_connectedComponentIn hvFrag⟩
    exact (twoTagAliveSameAtZero_iff_cell_eq f u v).2 ⟨huNe, hvNe, hcell⟩
  · intro hsame
    have hu0 : 0 < f u := by
      exact lt_of_le_of_lt (le_max_left 0 (twoTagIntervalMinimum f u v)) hU
    have hv0 : 0 < f v := by
      exact lt_of_le_of_lt (le_max_left 0 (twoTagIntervalMinimum f u v)) hV
    have hcell := (twoTagAliveSameAtZero_iff_cell_eq f u v).mp hsame
    exact twoTagIntervalMinimum_pos_of_sameZeroCell f u v hu hv hu0 hv0 hcell.2.2

/-- With measurable paths and tags, the event of a positive, strictly separating minimum is
measurable in the ambient sigma-algebra. -/
theorem measurableSet_twoTagGoodBranch {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (U V : Ω → I)
    (he : Measurable e) (hU : Measurable U) (hV : Measurable V) :
    MeasurableSet {ω | twoTagSeparatingGuard (e ω) (U ω) (V ω) ∧
      0 < twoTagIntervalMinimum (e ω) (U ω) (V ω)} := by
  have hmin := measurable_twoTagIntervalMinimum_comp e U V he hU hV
  have hevalU : Measurable fun ω => e ω (U ω) :=
    continuous_eval.measurable.comp (he.prodMk hU)
  have hevalV : Measurable fun ω => e ω (V ω) :=
    continuous_eval.measurable.comp (he.prodMk hV)
  have hUint : MeasurableSet {ω | U ω ∈ Set.Ioo (0 : I) 1} :=
    measurableSet_preimage hU isOpen_Ioo.measurableSet
  have hVint : MeasurableSet {ω | V ω ∈ Set.Ioo (0 : I) 1} :=
    measurableSet_preimage hV isOpen_Ioo.measurableSet
  have hUVeq : MeasurableSet {ω | U ω = V ω} :=
    isClosed_diagonal.measurableSet.preimage (hU.prodMk hV)
  have hUVneq : MeasurableSet {ω | U ω ≠ V ω} := by
    convert hUVeq.compl using 1
  have hbase : Measurable fun ω => max 0 (twoTagIntervalMinimum (e ω) (U ω) (V ω)) :=
    measurable_const.max hmin
  have hUhigh : MeasurableSet {ω | max 0
      (twoTagIntervalMinimum (e ω) (U ω) (V ω)) < e ω (U ω)} :=
    measurableSet_lt hbase hevalU
  have hVhigh : MeasurableSet {ω | max 0
      (twoTagIntervalMinimum (e ω) (U ω) (V ω)) < e ω (V ω)} :=
    measurableSet_lt hbase hevalV
  have hguard : MeasurableSet {ω | twoTagSeparatingGuard (e ω) (U ω) (V ω)} := by
    simpa [twoTagSeparatingGuard, Set.ofPred_and] using
      hUint.inter (hVint.inter (hUVneq.inter (hUhigh.inter hVhigh)))
  have hpos : MeasurableSet {ω | 0 < twoTagIntervalMinimum (e ω) (U ω) (V ω)} :=
    measurableSet_lt measurable_const hmin
  simpa [Set.ofPred_and] using hguard.inter hpos

/-- The state observed by the raw branching-past filtration at a fixed height. -/
noncomputable def t155BranchingPastState {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (h : Set.Ici (0 : ℝ)) := fun ω =>
  ((fun t : I => min (e ω t) (h : ℝ)),
    (fun (j : ℕ) (sg : Sign) => ∃ m : I, m ∈ Set.Ioo (0 : I) 1 ∧
      IsUniqueMinOn (e ω) (ratInterval j).1 (ratInterval j).2 m ∧
      e ω m ≤ (h : ℝ) ∧ MinSign (e ω) (s ω) m sg),
    (fun (i : Fin k) (q : Set.Ici (0 : ℚ)) =>
      (sInf (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (h : ℝ))),
        sSup (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (h : ℝ))))))

/-- The encoded branching-past observation is measurable in its defining σ-algebra. -/
theorem measurable_t155BranchingPastState {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (h : Set.Ici (0 : ℝ)) :
    Measurable[branchingPast e s U h] (t155BranchingPastState e s U h) :=
  comap_measurable (t155BranchingPastState e s U h)

/-- A cell endpoint probe from the branching-past state is measurable. -/
theorem measurable_t155CellEndpointObservation {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (h : Set.Ici (0 : ℝ)) (i : Fin k)
    (q : Set.Ici (0 : ℚ)) :
    Measurable[branchingPast e s U h]
      (fun ω => (t155BranchingPastState e s U h ω).2.2 i q) := by
  have hstate := measurable_t155BranchingPastState e s U h
  exact (measurable_pi_apply q).comp
    ((measurable_pi_apply i).comp
      (measurable_snd.comp (measurable_snd.comp hstate)))

/-- At a rational probe height, the event that two tags are alive in distinct cells is visible in
the branching-past filtration. -/
theorem measurableSet_t155AliveDistinctCellsAtProbe {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (h : Set.Ici (0 : ℝ)) (i j : Fin k)
    (q : Set.Ici (0 : ℚ)) :
    MeasurableSet[branchingPast e s U h]
      {ω | let left := (t155BranchingPastState e s U h ω).2.2 i q
        let right := (t155BranchingPastState e s U h ω).2.2 j q
        left.1 < left.2 ∧ right.1 < right.2 ∧ left ≠ right} := by
  let leftObs : Ω → I × I := fun ω =>
    (t155BranchingPastState e s U h ω).2.2 i q
  let rightObs : Ω → I × I := fun ω =>
    (t155BranchingPastState e s U h ω).2.2 j q
  have hleftObs : Measurable[branchingPast e s U h] leftObs :=
    measurable_t155CellEndpointObservation e s U h i q
  have hrightObs : Measurable[branchingPast e s U h] rightObs :=
    measurable_t155CellEndpointObservation e s U h j q
  have hleft := measurable_fst.comp hleftObs
  have hleft' := measurable_snd.comp hleftObs
  have hright := measurable_fst.comp hrightObs
  have hright' := measurable_snd.comp hrightObs
  have hnonempty₁ : MeasurableSet[branchingPast e s U h]
      {ω | (leftObs ω).1 < (leftObs ω).2} := measurableSet_lt hleft hleft'
  have hnonempty₂ : MeasurableSet[branchingPast e s U h]
      {ω | (rightObs ω).1 < (rightObs ω).2} := measurableSet_lt hright hright'
  have heq : MeasurableSet[branchingPast e s U h] {ω | leftObs ω = rightObs ω} :=
    isClosed_diagonal.measurableSet.preimage (hleftObs.prodMk hrightObs)
  have hne : MeasurableSet[branchingPast e s U h] {ω | leftObs ω ≠ rightObs ω} := heq.compl
  have hp₁ : Measurable[branchingPast e s U h]
      (fun ω => (leftObs ω).1 < (leftObs ω).2) :=
    (@measurableSet_setOfPred Ω (branchingPast e s U h) _).1 hnonempty₁
  have hp₂ : Measurable[branchingPast e s U h]
      (fun ω => (rightObs ω).1 < (rightObs ω).2) :=
    (@measurableSet_setOfPred Ω (branchingPast e s U h) _).1 hnonempty₂
  have hp₃ : Measurable[branchingPast e s U h]
      (fun ω => leftObs ω ≠ rightObs ω) :=
    (@measurableSet_setOfPred Ω (branchingPast e s U h) _).1 hne
  have hp : Measurable[branchingPast e s U h]
      (fun ω => (leftObs ω).1 < (leftObs ω).2 ∧
        (rightObs ω).1 < (rightObs ω).2 ∧ leftObs ω ≠ rightObs ω) :=
    @Measurable.and Ω (branchingPast e s U h) _ _ hp₁
      (@Measurable.and Ω (branchingPast e s U h) _ _ hp₂ hp₃)
  exact (@measurableSet_setOfPred Ω (branchingPast e s U h) _).2
    (by simpa [leftObs, rightObs] using hp)


/-- At a rational probe, equality of the endpoint pairs together with positive interval
lengths is a measurable same-live-cell event. -/
theorem measurableSet_t155AliveSameCellsAtProbe {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (h : Set.Ici (0 : ℝ)) (i j : Fin k)
    (q : Set.Ici (0 : ℚ)) :
    MeasurableSet[branchingPast e s U h]
      {ω | let left := (t155BranchingPastState e s U h ω).2.2 i q
        let right := (t155BranchingPastState e s U h ω).2.2 j q
        left.1 < left.2 ∧ right.1 < right.2 ∧ left = right} := by
  let leftObs : Ω → I × I := fun ω =>
    (t155BranchingPastState e s U h ω).2.2 i q
  let rightObs : Ω → I × I := fun ω =>
    (t155BranchingPastState e s U h ω).2.2 j q
  have hleftObs : Measurable[branchingPast e s U h] leftObs :=
    measurable_t155CellEndpointObservation e s U h i q
  have hrightObs : Measurable[branchingPast e s U h] rightObs :=
    measurable_t155CellEndpointObservation e s U h j q
  have hleft := measurable_fst.comp hleftObs
  have hleft' := measurable_snd.comp hleftObs
  have hright := measurable_fst.comp hrightObs
  have hright' := measurable_snd.comp hrightObs
  have hnonempty₁ : MeasurableSet[branchingPast e s U h]
      {ω | (leftObs ω).1 < (leftObs ω).2} := measurableSet_lt hleft hleft'
  have hnonempty₂ : MeasurableSet[branchingPast e s U h]
      {ω | (rightObs ω).1 < (rightObs ω).2} := measurableSet_lt hright hright'
  have heq : MeasurableSet[branchingPast e s U h] {ω | leftObs ω = rightObs ω} :=
    isClosed_diagonal.measurableSet.preimage (hleftObs.prodMk hrightObs)
  have hp₁ : Measurable[branchingPast e s U h]
      (fun ω => (leftObs ω).1 < (leftObs ω).2) :=
    (@measurableSet_setOfPred Ω (branchingPast e s U h) _).1 hnonempty₁
  have hp₂ : Measurable[branchingPast e s U h]
      (fun ω => (rightObs ω).1 < (rightObs ω).2) :=
    (@measurableSet_setOfPred Ω (branchingPast e s U h) _).1 hnonempty₂
  have hp₃ : Measurable[branchingPast e s U h]
      (fun ω => leftObs ω = rightObs ω) :=
    (@measurableSet_setOfPred Ω (branchingPast e s U h) _).1 heq
  have hp : Measurable[branchingPast e s U h]
      (fun ω => (leftObs ω).1 < (leftObs ω).2 ∧
        (rightObs ω).1 < (rightObs ω).2 ∧ leftObs ω = rightObs ω) :=
    @Measurable.and Ω (branchingPast e s U h) _ _ hp₁
      (@Measurable.and Ω (branchingPast e s U h) _ _ hp₂ hp₃)
  exact (@measurableSet_setOfPred Ω (branchingPast e s U h) _).2
    (by simpa [leftObs, rightObs] using hp)

/-- The event that two tags have already split while both cells are alive at some rational probe
below a fixed height is visible in the branching-past filtration. -/
theorem measurableSet_t155ExistsAliveDistinctProbeBeforeBound {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (h : Set.Ici (0 : ℝ)) (b : ℝ) (i j : Fin k) :
    MeasurableSet[branchingPast e s U h]
      {ω | ∃ q : Set.Ici (0 : ℚ), (q : ℚ) < b ∧
        let left := (t155BranchingPastState e s U h ω).2.2 i q
        let right := (t155BranchingPastState e s U h ω).2.2 j q
        left.1 < left.2 ∧ right.1 < right.2 ∧ left ≠ right} := by
  have hEq : {ω | ∃ q : Set.Ici (0 : ℚ), (q : ℚ) < b ∧
      let left := (t155BranchingPastState e s U h ω).2.2 i q
      let right := (t155BranchingPastState e s U h ω).2.2 j q
      left.1 < left.2 ∧ right.1 < right.2 ∧ left ≠ right} =
    ⋃ q : Set.Ici (0 : ℚ), if hq : (q : ℚ) < b then
      {ω | let left := (t155BranchingPastState e s U h ω).2.2 i q
        let right := (t155BranchingPastState e s U h ω).2.2 j q
        left.1 < left.2 ∧ right.1 < right.2 ∧ left ≠ right} else ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨q, hq, hp⟩
      exact ⟨q, by simp [hq, hp]⟩
    · rintro ⟨q, hq⟩
      split at hq
      · exact ⟨q, ‹(q : ℚ) < b›, hq⟩
      · simp at hq
  rw [hEq]
  refine MeasurableSet.iUnion fun q => ?_
  by_cases hq : (q : ℚ) < b
  · simpa [hq] using measurableSet_t155AliveDistinctCellsAtProbe e s U h i j q
  · simp [hq]

/-- At the stopped separating height, the two tags give the identity partition of their
live cells, which is the two-tag `hAJ` conclusion. -/
theorem twoTagStoppedBarrier_identity_partition
    (f : C(I, ℝ)) (u v : I)
    (hgood : u ∈ Set.Ioo (0 : I) 1 ∧ v ∈ Set.Ioo (0 : I) 1 ∧ u ≠ v ∧
      twoTagIntervalMinimum f u v < f u ∧ twoTagIntervalMinimum f u v < f v)
    (hpos : 0 < twoTagIntervalMinimum f u v) :
    (∀ i : Fin 2, i ∈ (Finset.univ : Finset (Fin 2)) ↔
      0 < taggedFragmentLength f (if i.val = 0 then u else v)
        (twoTagStoppedBarrier f u v).toReal) ∧
    (∀ i j : Fin 2,
      (if j.val = 0 then u else v) ∈
        taggedCell f (if i.val = 0 then u else v) (twoTagStoppedBarrier f u v).toReal ↔
        i = j) := by
  obtain ⟨hτ, huNe, hvNe, hdisj⟩ :=
    twoTagStoppedBarrier_separates_at_positive_minimum f u v hgood hpos
  have huMember : u ∈ taggedCell f u (twoTagIntervalMinimum f u v) := by
    have huFrag : u ∈ excursionFragment f (twoTagIntervalMinimum f u v) :=
      ⟨hgood.1, hgood.2.2.2.1⟩
    exact mem_connectedComponentIn huFrag
  have hvMember : v ∈ taggedCell f v (twoTagIntervalMinimum f u v) := by
    have hvFrag : v ∈ excursionFragment f (twoTagIntervalMinimum f u v) :=
      ⟨hgood.2.1, hgood.2.2.2.2⟩
    exact mem_connectedComponentIn hvFrag
  have huLen : sInf (taggedCell f u (twoTagIntervalMinimum f u v)) <
      sSup (taggedCell f u (twoTagIntervalMinimum f u v)) := by
    have hrep := taggedCell_eq_Ioo_endpoints f u (twoTagIntervalMinimum f u v) huNe
    rw [hrep] at huMember
    exact huMember.1.trans huMember.2
  have hvLen : sInf (taggedCell f v (twoTagIntervalMinimum f u v)) <
      sSup (taggedCell f v (twoTagIntervalMinimum f u v)) := by
    have hrep := taggedCell_eq_Ioo_endpoints f v (twoTagIntervalMinimum f u v) hvNe
    rw [hrep] at hvMember
    exact hvMember.1.trans hvMember.2
  have huLengthPos : 0 < taggedFragmentLength f u (twoTagIntervalMinimum f u v) := by
    rw [taggedFragmentLength]
    apply ENNReal.toReal_pos
    · rw [taggedCell_eq_Ioo_endpoints f u _ huNe, unitInterval.volume_Ioo]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr huLen))
    · exact measure_ne_top _ _
  have hvLengthPos : 0 < taggedFragmentLength f v (twoTagIntervalMinimum f u v) := by
    rw [taggedFragmentLength]
    apply ENNReal.toReal_pos
    · rw [taggedCell_eq_Ioo_endpoints f v _ hvNe, unitInterval.volume_Ioo]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hvLen))
    · exact measure_ne_top _ _
  constructor
  · intro i
    constructor
    · intro _
      fin_cases i
      · simpa [hτ] using huLengthPos
      · simpa [hτ] using hvLengthPos
    · intro _
      simp
  · intro i j
    fin_cases i <;> fin_cases j
    · simp [hτ, huMember]
    · change v ∈ taggedCell f u (twoTagStoppedBarrier f u v).toReal ↔
        (⟨0, by omega⟩ : Fin 2) = ⟨1, by omega⟩
      rw [hτ]
      simp only [EReal.toReal_coe]
      constructor
      · intro hmem
        exact (Set.disjoint_left.mp hdisj hmem hvMember).elim
      · intro hEq
        norm_num at hEq
    · change u ∈ taggedCell f v (twoTagStoppedBarrier f u v).toReal ↔
        (⟨1, by omega⟩ : Fin 2) = ⟨0, by omega⟩
      rw [hτ]
      simp only [EReal.toReal_coe]
      constructor
      · intro hmem
        exact (Set.disjoint_left.mp (disjoint_comm.mp hdisj) hmem huMember).elim
      · intro hEq
        norm_num at hEq
    · simp [hτ, hvMember]

/-- Package the two tag maps in the finite-index format used by the branching-past state. -/
def t155PairTags {Ω : Type*} (U V : Ω → I) : Fin 2 → Ω → I := fun i ω =>
  if i.val = 0 then U ω else V ω

/-- The rational probes at or below a fixed cutoff form a measurable event in the
branching-past filtration. -/
theorem measurableSet_t155ExistsAliveDistinctProbeAtMost {Ω : Type*}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U V : Ω → I) (h : Set.Ici (0 : ℝ)) :
    MeasurableSet[branchingPast e s (t155PairTags U V) h]
      {ω | ∃ q : Set.Ici (0 : ℚ), (q : ℚ) ≤ (h : ℝ) ∧
        twoTagAliveDistinctAtLevel (e ω) (U ω) (V ω) (q : ℚ)} := by
  let T := t155PairTags U V
  have hEq : {ω | ∃ q : Set.Ici (0 : ℚ), (q : ℚ) ≤ (h : ℝ) ∧
      twoTagAliveDistinctAtLevel (e ω) (U ω) (V ω) (q : ℚ)} =
    ⋃ q : Set.Ici (0 : ℚ), if hq : (q : ℚ) ≤ (h : ℝ) then
      {ω | twoTagAliveDistinctAtLevel (e ω) (U ω) (V ω) (q : ℚ)} else ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨q, hq, hp⟩
      exact ⟨q, by simp [hq, hp]⟩
    · rintro ⟨q, hq⟩
      split at hq
      · exact ⟨q, ‹(q : ℚ) ≤ (h : ℝ)›, hq⟩
      · simp at hq
  rw [hEq]
  refine MeasurableSet.iUnion fun q => ?_
  by_cases hq : (q : ℚ) ≤ (h : ℝ)
  · have hqr : ((q : ℚ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hq
    have hprobe := measurableSet_t155AliveDistinctCellsAtProbe e s T h
      ⟨0, by omega⟩ ⟨1, by omega⟩ q
    have heq : {ω | twoTagAliveDistinctAtLevel (e ω) (U ω) (V ω) (q : ℚ)} =
        {ω | let left := (t155BranchingPastState e s T h ω).2.2 ⟨0, by omega⟩ q
          let right := (t155BranchingPastState e s T h ω).2.2 ⟨1, by omega⟩ q
          left.1 < left.2 ∧ right.1 < right.2 ∧ left ≠ right} := by
      ext ω
      simp [twoTagAliveDistinctAtLevel, t155BranchingPastState, T, t155PairTags, min_eq_left hqr]
    rw [heq]
    simpa [hq] using hprobe
  · simp [hq]

/-- Two independent uniform tags, packaged as a `Fin 2` family, have the finite product law
and remain independent of the excursion and sign sequence. -/
theorem t155_pairTags_hasLaw_and_indep
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (U V : Ω → I)
    (hU : HasLaw U (volume : Measure I) P)
    (hV : HasLaw V (volume : Measure I) P)
    (hUV : IndepFun U V P) (X : Ω → β)
    (hUVind : IndepFun (fun ω => (U ω, V ω)) X P) :
    HasLaw (fun ω i => t155PairTags U V i ω)
      (Measure.pi fun _ : Fin 2 => (volume : Measure I)) P ∧
    IndepFun X (fun ω i => t155PairTags U V i ω) P := by
  let E : MeasurableEquiv (Fin 2 → I) (I × I) :=
    MeasurableEquiv.piFinTwo (fun _ : Fin 2 => I)
  have hmp : MeasurePreserving E (Measure.pi fun _ : Fin 2 => (volume : Measure I))
      ((volume : Measure I).prod volume) :=
    measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure I))
  have hpair : HasLaw (fun ω => (U ω, V ω))
      ((volume : Measure I).prod volume) P := hUV.hasLaw_prod hU hV
  have hE : HasLaw (fun ω => E.symm (U ω, V ω))
      (Measure.pi fun _ : Fin 2 => (volume : Measure I)) P :=
    hmp.symm.hasLaw.comp hpair
  have htags : (fun ω i => t155PairTags U V i ω) =ᵐ[P]
      (fun ω => E.symm (U ω, V ω)) := by
    filter_upwards [] with ω
    funext i
    fin_cases i <;> simp [E, t155PairTags, MeasurableEquiv.piFinTwo]
  have hLaw := hE.congr htags
  have hInd0 : IndepFun X (fun ω => E.symm (U ω, V ω)) P :=
    hUVind.symm.comp measurable_id E.symm.measurable
  have hInd := hInd0.congr Filter.EventuallyEq.rfl htags.symm
  exact ⟨hLaw, hInd⟩

/-- The stopped separating height is a stopping time for the branching-past filtration. -/
theorem measurableSet_twoTagStoppedBarrier_le {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (h : Set.Ici (0 : ℝ)) :
    MeasurableSet[branchingPast e s (t155PairTags U V) h]
      {ω | twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal)} := by
  have hmeas := measurableSet_t155ExistsAliveDistinctProbeAtMost e s U V h
  obtain ⟨q, hq⟩ := exists_rat_gt (h : ℝ)
  have hq0 : (0 : ℚ) ≤ q := by
    exact_mod_cast le_trans (show (0 : ℝ) ≤ (h : ℝ) from h.2) hq.le
  let qI : Set.Ici (0 : ℚ) := ⟨q, hq0⟩
  have hdirect := measurableSet_t155AliveDistinctCellsAtProbe e s (t155PairTags U V) h
    ⟨0, by omega⟩ ⟨1, by omega⟩ qI
  have hEq : {ω | twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal)} =
      {ω | ∃ q : Set.Ici (0 : ℚ), (q : ℚ) ≤ (h : ℝ) ∧
          twoTagAliveDistinctAtLevel (e ω) (U ω) (V ω) (q : ℚ)} ∪
        {ω | twoTagAliveDistinctAtLevel (e ω) (U ω) (V ω) (h : ℝ)} := by
    ext ω
    exact twoTagStoppedBarrier_le_iff_probe (e ω) (U ω) (V ω) h.2
  rw [hEq]
  refine hmeas.union ?_
  have hdirectEq : {ω | twoTagAliveDistinctAtLevel (e ω) (U ω) (V ω) (h : ℝ)} =
      {ω | let left := (t155BranchingPastState e s (t155PairTags U V) h ω).2.2 ⟨0, by omega⟩ qI
        let right := (t155BranchingPastState e s (t155PairTags U V) h ω).2.2 ⟨1, by omega⟩ qI
        left.1 < left.2 ∧ right.1 < right.2 ∧ left ≠ right} := by
    ext ω
    simp [twoTagAliveDistinctAtLevel, t155BranchingPastState, t155PairTags, qI,
      min_eq_right (show (h : ℝ) ≤ q by exact_mod_cast hq.le)]
  rw [hdirectEq]
  exact hdirect

/-- The stopped-height event intersected with the zero-level same-live-cell event is visible
in the same branching-past filtration. This is the `hAτ` cut used for the two-child branch. -/
theorem measurableSet_t155StoppedBarrier_le_and_sameZeroCell {Ω : Type*}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U V : Ω → I) (h : Set.Ici (0 : ℝ)) :
    MeasurableSet[branchingPast e s (t155PairTags U V) h]
      {ω | twoTagSeparatingGuard (e ω) (U ω) (V ω) ∧
        twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal) ∧
        let left := ((t155BranchingPastState e s (t155PairTags U V) h ω).2.2
          ⟨0, by omega⟩ ⟨(0 : ℚ), by norm_num⟩)
        let right := ((t155BranchingPastState e s (t155PairTags U V) h ω).2.2
          ⟨1, by omega⟩ ⟨(0 : ℚ), by norm_num⟩)
        left.1 < left.2 ∧ right.1 < right.2 ∧ left = right} := by
  let B : Set Ω := {ω | let left := ((t155BranchingPastState e s (t155PairTags U V) h ω).2.2
      ⟨0, by omega⟩ ⟨(0 : ℚ), by norm_num⟩)
    let right := ((t155BranchingPastState e s (t155PairTags U V) h ω).2.2
      ⟨1, by omega⟩ ⟨(0 : ℚ), by norm_num⟩)
    left.1 < left.2 ∧ right.1 < right.2 ∧ left = right}
  have hτ := measurableSet_twoTagStoppedBarrier_le e s U V h
  have hzero := measurableSet_t155AliveSameCellsAtProbe e s (t155PairTags U V) h
    ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨(0 : ℚ), by norm_num⟩
  have hzero' : MeasurableSet[branchingPast e s (t155PairTags U V) h] B := by
    simpa [B] using hzero
  have hEq : {ω | twoTagSeparatingGuard (e ω) (U ω) (V ω) ∧
      twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal) ∧ ω ∈ B} =
      {ω | twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal)} ∩ B := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨_hG, hcut, hB⟩
      exact ⟨hcut, hB⟩
    · rintro ⟨hcut, hB⟩
      exact ⟨twoTagStoppedBarrier_le_guard (e ω) (U ω) (V ω) hcut, hcut, hB⟩
  change MeasurableSet[branchingPast e s (t155PairTags U V) h]
    {ω | twoTagSeparatingGuard (e ω) (U ω) (V ω) ∧
      twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal) ∧ ω ∈ B}
  rw [hEq]
  exact hτ.inter hzero'

/-- The globally measurable good-branch event, intersected with the stopping cut, is visible
in the branching-past filtration. -/
theorem measurableSet_t155GoodBranch_inter_stoppedCut {Ω : Type*}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U V : Ω → I) (h : Set.Ici (0 : ℝ)) :
    MeasurableSet[branchingPast e s (t155PairTags U V) h]
      {ω | twoTagSeparatingGuard (e ω) (U ω) (V ω) ∧
        0 < twoTagIntervalMinimum (e ω) (U ω) (V ω) ∧
        twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal)} := by
  let B : Set Ω := {ω | let left := ((t155BranchingPastState e s (t155PairTags U V) h ω).2.2
      ⟨0, by omega⟩ ⟨(0 : ℚ), by norm_num⟩)
    let right := ((t155BranchingPastState e s (t155PairTags U V) h ω).2.2
      ⟨1, by omega⟩ ⟨(0 : ℚ), by norm_num⟩)
    left.1 < left.2 ∧ right.1 < right.2 ∧ left = right}
  have hraw := measurableSet_t155StoppedBarrier_le_and_sameZeroCell e s U V h
  have hEq : {ω | twoTagSeparatingGuard (e ω) (U ω) (V ω) ∧
      0 < twoTagIntervalMinimum (e ω) (U ω) (V ω) ∧
      twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal)} =
      {ω | twoTagSeparatingGuard (e ω) (U ω) (V ω) ∧
        twoTagStoppedBarrier (e ω) (U ω) (V ω) ≤ (h : EReal) ∧ ω ∈ B} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hG, hpos, hcut⟩
      refine ⟨hG, hcut, ?_⟩
      have hsame := (twoTagSeparatingGuard_and_min_pos_iff_sameZeroCell
        (e ω) (U ω) (V ω) hG).mp hpos
      simpa [B, twoTagAliveSameAtZero, t155BranchingPastState, t155PairTags, min_eq_left h.2] using hsame
    · rintro ⟨hG, hcut, hB⟩
      refine ⟨hG, ?_, hcut⟩
      have hsame : twoTagAliveSameAtZero (e ω) (U ω) (V ω) := by
        simpa [B, twoTagAliveSameAtZero, t155BranchingPastState, t155PairTags, min_eq_left h.2] using hB
      exact (twoTagSeparatingGuard_and_min_pos_iff_sameZeroCell
        (e ω) (U ω) (V ω) hG).mpr hsame
  rw [hEq]
  exact hraw
end LISPowerLaw.Proofs.TwoTagBranching

end
