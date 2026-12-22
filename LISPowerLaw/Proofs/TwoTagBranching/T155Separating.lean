module

public import LISPowerLaw.Proofs.TwoTagBranching.T155SameCell

/-! Deterministic geometry for the distinct-cell branch in T155. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TwoTagBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- A point between two tags where the path is at most the barrier height separates their
tagged cells at that height. -/
theorem taggedCells_disjoint_of_between_point_below
    (f : C(I, ℝ)) {u v m : I} (h : ℝ) (hUV : u < v)
    (hm : m ∈ Set.Icc u v) (hbarrier : f m ≤ h) :
    Disjoint (taggedCell f u h) (taggedCell f v h) := by
  rw [Set.disjoint_left]
  intro x hxU hxV
  have hEqU : taggedCell f u h = taggedCell f x h := by
    change connectedComponentIn (excursionFragment f h) u =
      connectedComponentIn (excursionFragment f h) x
    exact connectedComponentIn_eq hxU
  have hEqV : taggedCell f v h = taggedCell f x h := by
    change connectedComponentIn (excursionFragment f h) v =
      connectedComponentIn (excursionFragment f h) x
    exact connectedComponentIn_eq hxV
  have hEq : taggedCell f u h = taggedCell f v h := hEqU.trans hEqV.symm
  have huFrag : u ∈ excursionFragment f h := by
    apply connectedComponentIn_nonempty_iff.mp
    exact ⟨x, hxU⟩
  have hvFrag : v ∈ excursionFragment f h := by
    apply connectedComponentIn_nonempty_iff.mp
    exact ⟨x, hxV⟩
  have huCell : u ∈ taggedCell f u h := by
    change u ∈ connectedComponentIn (excursionFragment f h) u
    exact mem_connectedComponentIn huFrag
  have hvCell : v ∈ taggedCell f v h := by
    change v ∈ connectedComponentIn (excursionFragment f h) v
    exact mem_connectedComponentIn hvFrag
  have hvCell' : v ∈ taggedCell f u h := by
    rw [← hEq] at hvCell
    exact hvCell
  have hmIcc : m ∈ Set.uIcc u v := by
    simpa only [Set.uIcc_of_le hUV.le] using hm
  have hmCell : m ∈ taggedCell f u h :=
    (FragmentCells.ordConnected_taggedCell f u h).uIcc_subset huCell hvCell' hmIcc
  have hmFrag := (FragmentCells.mem_taggedCell_iff f u m h).mp hmCell
  exact (not_lt_of_ge hbarrier) (hmFrag Set.right_mem_uIcc).2
/-- The minimum height of a continuous path between two (unordered) unit-interval times. -/
noncomputable def twoTagIntervalMinimum (f : C(I, ℝ)) (u v : I) : ℝ :=
  sInf (f '' Set.Icc (min u v) (max u v))

/-- The minimum height is measurable jointly in the path and the two endpoints. -/
theorem measurable_twoTagIntervalMinimum :
    Measurable (fun p : C(I, ℝ) × I × I => twoTagIntervalMinimum p.1 p.2.1 p.2.2) := by
  refine measurable_of_Iic fun c => ?_
  let K : Set ((C(I, ℝ) × I × I) × I) := {z | z.2 ∈ Set.Icc (min z.1.2.1 z.1.2.2) (max z.1.2.1 z.1.2.2) ∧ z.1.1 z.2 ≤ c}
  have hKclosed : IsClosed K := by
    have htime : Continuous fun z : (C(I, ℝ) × I × I) × I => z.2 :=
      continuous_snd
    have hu : Continuous fun z : (C(I, ℝ) × I × I) × I => ((z.1.2.1 : I) : ℝ) :=
      continuous_subtypeVal.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
    have hv : Continuous fun z : (C(I, ℝ) × I × I) × I => ((z.1.2.2 : I) : ℝ) :=
      continuous_subtypeVal.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
    have hval : Continuous fun z : (C(I, ℝ) × I × I) × I => z.1.1 z.2 :=
      continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd))
    have hmin : Continuous fun z : (C(I, ℝ) × I × I) × I => min z.1.2.1 z.1.2.2 :=
      continuous_min.comp (continuous_fst.comp (continuous_snd.comp continuous_fst) |>.prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_fst)))
    have hmax : Continuous fun z : (C(I, ℝ) × I × I) × I => max z.1.2.1 z.1.2.2 :=
      continuous_max.comp (continuous_fst.comp (continuous_snd.comp continuous_fst) |>.prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_fst)))
    have hleft : IsClosed {z : (C(I, ℝ) × I × I) × I |
        (min z.1.2.1 z.1.2.2 : I) ≤ z.2} := by
      exact isClosed_le hmin htime
    have hright : IsClosed {z : (C(I, ℝ) × I × I) × I |
        z.2 ≤ max z.1.2.1 z.1.2.2} := by
      exact isClosed_le htime hmax
    exact (hleft.inter hright).inter (isClosed_le hval continuous_const)
  have hexists_closed : IsClosed {p : C(I, ℝ) × I × I | ∃ x : I,
      x ∈ Set.Icc (min p.2.1 p.2.2) (max p.2.1 p.2.2) ∧ p.1 x ≤ c} := by
    have hproj := isClosedMap_fst_of_compactSpace
      (X := C(I, ℝ) × I × I) (Y := I) K hKclosed
    change IsClosed (Prod.fst '' K) at hproj
    have heq : Prod.fst '' K = {p : C(I, ℝ) × I × I | ∃ x : I,
        x ∈ Set.Icc (min p.2.1 p.2.2) (max p.2.1 p.2.2) ∧ p.1 x ≤ c} := by
      ext p
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨z, hz, hzp⟩
        cases z with
        | mk q x =>
          cases hzp
          exact ⟨x, hz.1, hz.2⟩
      · rintro ⟨x, hx, hxc⟩
        exact ⟨(p, x), ⟨hx, hxc⟩, rfl⟩
    rw [heq] at hproj
    exact hproj
  have hpre : (fun p : C(I, ℝ) × I × I => twoTagIntervalMinimum p.1 p.2.1 p.2.2) ⁻¹'
      Set.Iic c = {p | ∃ x : I,
        x ∈ Set.Icc (min p.2.1 p.2.2) (max p.2.1 p.2.2) ∧ p.1 x ≤ c} := by
    ext p
    let J := Set.Icc (min p.2.1 p.2.2) (max p.2.1 p.2.2)
    have hne : J.Nonempty := ⟨min p.2.1 p.2.2, ⟨le_rfl, min_le_max⟩⟩
    obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn hne p.1.continuous.continuousOn
    have hInf : sInf (p.1 '' J) = p.1 m := by
      apply le_antisymm
      · exact csInf_le ⟨p.1 m, fun y hy => by
          obtain ⟨x, hx, rfl⟩ := hy
          exact hmin hx⟩ ⟨m, hm, rfl⟩
      · apply le_csInf
        · exact ⟨p.1 m, ⟨m, hm, rfl⟩⟩
        · intro y hy
          obtain ⟨x, hx, rfl⟩ := hy
          exact hmin hx
    change sInf (p.1 '' J) ≤ c ↔ _
    rw [hInf]
    constructor
    · intro hc
      exact ⟨m, hm, hc.trans (le_rfl)⟩
    · rintro ⟨x, hx, hxc⟩
      exact (hmin hx).trans hxc
  rw [hpre]
  exact hexists_closed.measurableSet




/-- Measurable paths and tags give a measurable separating minimum height. -/
theorem measurable_twoTagIntervalMinimum_comp {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (U V : Ω → I)
    (he : Measurable e) (hU : Measurable U) (hV : Measurable V) :
    Measurable (fun ω => twoTagIntervalMinimum (e ω) (U ω) (V ω)) := by
  exact measurable_twoTagIntervalMinimum.comp (he.prodMk (hU.prodMk hV))
/-- Regular distinct tags delimit an interval with a unique strict minimum whenever the path has
strict distinct interior local minima. -/
theorem exists_unique_strict_min_between_regular_tags (f : C(I, ℝ))
    (hprops : Regularity.HasStrictDistinctInteriorLocalMinima f) {u v : I}
    (huv : u ≠ v) (hu : IsRegularPoint f u) (hv : IsRegularPoint f v) :
    ∃ m : I, min u v < m ∧ m < max u v ∧
      ∀ x : I, min u v ≤ x → x ≤ max u v → x ≠ m → f m < f x := by
  rcases lt_or_gt_of_ne huv with huv' | hvu'
  · have hm := Regularity.uniqueMin_of_isRegularPoint f hprops huv' hu hv
    rcases hm with ⟨m, hUm, hVm, hstrict, _⟩
    refine ⟨m, ?_, ?_, ?_⟩
    · simpa [min_eq_left huv'.le] using hUm
    · simpa [max_eq_right huv'.le] using hVm
    · simpa [min_eq_left huv'.le, max_eq_right huv'.le] using hstrict
  · have hm := Regularity.uniqueMin_of_isRegularPoint f hprops hvu' hv hu
    rcases hm with ⟨m, hVm, hUm, hstrict, _⟩
    refine ⟨m, ?_, ?_, ?_⟩
    · simpa [min_eq_right hvu'.le] using hVm
    · simpa [max_eq_left hvu'.le] using hUm
    · simpa [min_eq_right hvu'.le, max_eq_left hvu'.le] using fun x hx₁ hx₂ hxm =>
        hstrict x hx₁ hx₂ hxm

/-- The jointly defined minimum height is attained between ordered tags and separates their cells. -/
theorem exists_twoTagIntervalMinimum_barrier (f : C(I, ℝ)) {u v : I} (huv : u < v) :
    ∃ m ∈ Set.Icc u v,
      f m = twoTagIntervalMinimum f u v ∧
      (∀ x ∈ Set.Icc u v, f m ≤ f x) ∧
      Disjoint (taggedCell f u (twoTagIntervalMinimum f u v))
        (taggedCell f v (twoTagIntervalMinimum f u v)) := by
  let J : Set I := Set.Icc u v
  have hJ : J = Set.Icc (min u v) (max u v) := by
    simp [J, min_eq_left huv.le, max_eq_right huv.le]
  have hne : J.Nonempty := ⟨u, ⟨le_rfl, huv.le⟩⟩
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn hne f.continuous.continuousOn
  have hInf : twoTagIntervalMinimum f u v = f m := by
    rw [twoTagIntervalMinimum, ← hJ]
    apply le_antisymm
    · exact csInf_le ⟨f m, fun y hy => by
        obtain ⟨x, hx, rfl⟩ := hy
        exact hmin hx⟩ ⟨m, hm, rfl⟩
    · apply le_csInf
      · exact ⟨f m, ⟨m, hm, rfl⟩⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact hmin hx
  refine ⟨m, ?_, hInf.symm, ?_, ?_⟩
  · simpa [J] using hm
  · intro x hx
    exact hmin hx
  · rw [hInf]
    exact taggedCells_disjoint_of_between_point_below f (f m) huv hm le_rfl


/-- For regular distinct tags, strict-distinct local minima make the measurable barrier height
attained at the unique strict minimum between the tags. -/
theorem twoTagIntervalMinimum_eq_of_strict_min (f : C(I, ℝ)) {u v m : I}
    (hm : min u v < m) (hm' : m < max u v)
    (hstrict : ∀ x : I, min u v ≤ x → x ≤ max u v → x ≠ m → f m < f x) :
    twoTagIntervalMinimum f u v = f m := by
  let a := min u v
  let b := max u v
  have hmab : m ∈ Set.Icc a b := ⟨hm.le, hm'.le⟩
  have hmin : ∀ x ∈ Set.Icc a b, f m ≤ f x := by
    intro x hx
    by_cases hxm : x = m
    · simp [hxm]
    · exact (hstrict x hx.1 hx.2 hxm).le
  have hInf : sInf (f '' Set.Icc a b) = f m := by
    apply le_antisymm
    · exact csInf_le ⟨f m, fun y hy => by
        obtain ⟨x, hx, rfl⟩ := hy
        exact hmin x hx⟩ ⟨m, hmab, rfl⟩
    · apply le_csInf
      · exact ⟨f m, ⟨m, hmab, rfl⟩⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact hmin x hx
  simpa [twoTagIntervalMinimum, a, b] using hInf
/-- If two interior tags are in disjoint cells, the minimum of the path between them is at most
the cell height. -/
theorem twoTagIntervalMinimum_le_of_cells_disjoint (f : C(I, ℝ)) {u v : I}
    (huv : u < v) (hu : u ∈ Set.Ioo (0 : I) 1) (hv : v ∈ Set.Ioo (0 : I) 1)
    (r : ℝ) (hdisj : Disjoint (taggedCell f u r) (taggedCell f v r)) :
    twoTagIntervalMinimum f u v ≤ r := by
  by_contra hnot
  have hr : r < twoTagIntervalMinimum f u v := lt_of_not_ge hnot
  obtain ⟨m, hm, hvalue, hmin, _⟩ := exists_twoTagIntervalMinimum_barrier f huv
  have hrm : r < f m := by rw [hvalue]; exact hr
  have hpath : ∀ x ∈ Set.Icc u v, x ∈ excursionFragment f r := by
    intro x hx
    have hfx : r < f x := lt_of_lt_of_le hrm (hmin x hx)
    have hxInterior : x ∈ Set.Ioo (0 : I) 1 :=
      ⟨lt_of_lt_of_le hu.1 hx.1, lt_of_le_of_lt hx.2 hv.2⟩
    exact ⟨hxInterior, hfx⟩
  have hvInU : v ∈ taggedCell f u r :=
    (FragmentCells.mem_taggedCell_iff f u v r).mpr (by
      intro x hx
      have hx' : x ∈ Set.Icc u v := by
        simpa only [Set.uIcc_of_le huv.le] using hx
      exact hpath x hx')
  have hEq : taggedCell f v r = taggedCell f u r :=
    FragmentCells.taggedCell_eq_of_mem hvInU
  have hvFrag : v ∈ excursionFragment f r := hpath v ⟨huv.le, le_rfl⟩
  have hvInV : v ∈ taggedCell f v r := by
    change v ∈ connectedComponentIn (excursionFragment f r) v
    exact mem_connectedComponentIn hvFrag
  have hvInU' : v ∈ taggedCell f u r := by rw [hEq] at hvInV; exact hvInV
  exact (Set.disjoint_left.mp hdisj hvInU') hvInV


/-- A nonempty tagged cell is the open interval between its infimum and supremum. -/
theorem taggedCell_eq_Ioo_endpoints (f : C(I, ℝ)) (t : I) (r : ℝ)
    (hne : (taggedCell f t r).Nonempty) :
    taggedCell f t r = Set.Ioo (sInf (taggedCell f t r)) (sSup (taggedCell f t r)) := by
  let A := taggedCell f t r
  have hAopen : IsOpen A := by simpa [A] using FragmentCells.isOpen_taggedCell f t r
  have hAord : A.OrdConnected := by simpa [A] using FragmentCells.ordConnected_taggedCell f t r
  have hsubset : A ⊆ excursionFragment f r := connectedComponentIn_subset _ _
  ext x
  constructor
  · intro hx
    have hxF : x ∈ excursionFragment f r := hsubset hx
    obtain ⟨a, b, hxI, hI⟩ :=
      (mem_nhds_iff_exists_Ioo_subset' ⟨0, hxF.1.1⟩ ⟨1, hxF.1.2⟩).mp (hAopen.mem_nhds hx)
    obtain ⟨y, hay, hyx⟩ := exists_between hxI.1
    obtain ⟨z, hxz, hzb⟩ := exists_between hxI.2
    have hyA : y ∈ A := hI ⟨hay, hyx.trans hxI.2⟩
    have hzA : z ∈ A := hI ⟨hxI.1.trans hxz, hzb⟩
    constructor
    · exact lt_of_le_of_lt (csInf_le (OrderBot.bddBelow A) hyA) hyx
    · exact lt_of_lt_of_le hxz (le_csSup (OrderTop.bddAbove A) hzA)
  · intro hx
    obtain ⟨y, hyA, hyx⟩ := (exists_lt_of_csInf_lt hne hx.1)
    obtain ⟨z, hzA, hxz⟩ := (exists_lt_of_lt_csSup hne hx.2)
    have hyz : y < z := hyx.trans hxz
    have hxIcc : x ∈ Set.Icc y z := ⟨hyx.le, hxz.le⟩
    have hxU : x ∈ Set.uIcc y z := by
      simpa only [Set.uIcc_of_le hyz.le] using hxIcc
    exact hAord.uIcc_subset hyA hzA hxU

/-- Distinct nonempty tagged cells have different endpoint pairs. -/
theorem taggedCell_endpoint_pair_ne_of_disjoint (f : C(I, ℝ)) {u v : I} {r : ℝ}
    (hdisj : Disjoint (taggedCell f u r) (taggedCell f v r))
    (hu : (taggedCell f u r).Nonempty) (hv : (taggedCell f v r).Nonempty) :
    (sInf (taggedCell f u r), sSup (taggedCell f u r)) ≠
      (sInf (taggedCell f v r), sSup (taggedCell f v r)) := by
  intro hpair
  have hInf : sInf (taggedCell f u r) = sInf (taggedCell f v r) := by
    simpa using congrArg Prod.fst hpair
  have hSup : sSup (taggedCell f u r) = sSup (taggedCell f v r) := by
    simpa using congrArg Prod.snd hpair
  have hEq : taggedCell f u r = taggedCell f v r := by
    rw [taggedCell_eq_Ioo_endpoints f u r hu, taggedCell_eq_Ioo_endpoints f v r hv,
      hInf, hSup]
  obtain ⟨x, hx⟩ := hu
  have hxv : x ∈ taggedCell f v r := hEq ▸ hx
  exact (Set.disjoint_left.mp hdisj hx) hxv

/-- Different endpoint pairs force tagged cells to be disjoint. -/
theorem taggedCells_disjoint_of_endpoint_pair_ne (f : C(I, ℝ)) {u v : I} {r : ℝ}
    (hpair : (sInf (taggedCell f u r), sSup (taggedCell f u r)) ≠
      (sInf (taggedCell f v r), sSup (taggedCell f v r))) :
    Disjoint (taggedCell f u r) (taggedCell f v r) := by
  by_contra hdisj
  obtain ⟨x, hxU, hxV⟩ := Set.not_disjoint_iff.mp hdisj
  have hEqU : taggedCell f u r = taggedCell f x r := by
    change connectedComponentIn (excursionFragment f r) u =
      connectedComponentIn (excursionFragment f r) x
    exact connectedComponentIn_eq hxU
  have hEqV : taggedCell f v r = taggedCell f x r := by
    change connectedComponentIn (excursionFragment f r) v =
      connectedComponentIn (excursionFragment f r) x
    exact connectedComponentIn_eq hxV
  have hEq : taggedCell f u r = taggedCell f v r := hEqU.trans hEqV.symm
  apply hpair
  exact Prod.ext (congrArg sInf hEq) (congrArg sSup hEq)
/-- Strict separation of the endpoint pairs means the tagged cells are disjoint. -/
def twoTagAliveDistinctAtLevel (f : C(I, ℝ)) (u v : I) (r : ℝ) : Prop :=
  sInf (taggedCell f u r) < sSup (taggedCell f u r) ∧
  sInf (taggedCell f v r) < sSup (taggedCell f v r) ∧
  (sInf (taggedCell f u r), sSup (taggedCell f u r)) ≠
    (sInf (taggedCell f v r), sSup (taggedCell f v r))

/-- The alive-and-distinct endpoint observation is equivalent to two nonempty disjoint cells. -/
theorem twoTagAliveDistinctAtLevel_iff (f : C(I, ℝ)) (u v : I) (r : ℝ) :
    twoTagAliveDistinctAtLevel f u v r ↔
      (taggedCell f u r).Nonempty ∧ (taggedCell f v r).Nonempty ∧
        Disjoint (taggedCell f u r) (taggedCell f v r) := by
  constructor
  · rintro ⟨huLen, hvLen, hpair⟩
    have huNe : (taggedCell f u r).Nonempty := by
      by_contra h
      have hEq : taggedCell f u r = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      simp [hEq] at huLen
    have hvNe : (taggedCell f v r).Nonempty := by
      by_contra h
      have hEq : taggedCell f v r = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      simp [hEq] at hvLen
    exact ⟨huNe, hvNe, taggedCells_disjoint_of_endpoint_pair_ne f hpair⟩
  · rintro ⟨hUNonempty, hVNonempty, hdisj⟩
    obtain ⟨x, hx⟩ := hUNonempty
    obtain ⟨y, hy⟩ := hVNonempty
    have hUNe : (taggedCell f u r).Nonempty := ⟨x, hx⟩
    have hVNe : (taggedCell f v r).Nonempty := ⟨y, hy⟩
    rw [taggedCell_eq_Ioo_endpoints f u r hUNe] at hx
    rw [taggedCell_eq_Ioo_endpoints f v r hVNe] at hy
    exact ⟨hx.1.trans hx.2, hy.1.trans hy.2,
      taggedCell_endpoint_pair_ne_of_disjoint f hdisj hUNe hVNe⟩

/-- A cell probe at any two distinct interior tags bounds the path minimum, independent of their
order. -/
theorem twoTagIntervalMinimum_le_of_cells_disjoint_unordered (f : C(I, ℝ)) {u v : I}
    (huv : u ≠ v) (hu : u ∈ Set.Ioo (0 : I) 1) (hv : v ∈ Set.Ioo (0 : I) 1)
    (r : ℝ) (hdisj : Disjoint (taggedCell f u r) (taggedCell f v r)) :
    twoTagIntervalMinimum f u v ≤ r := by
  rcases lt_or_gt_of_ne huv with huv' | hvu'
  · exact twoTagIntervalMinimum_le_of_cells_disjoint f huv' hu hv r hdisj
  · have hmin := twoTagIntervalMinimum_le_of_cells_disjoint f hvu' hv hu r (by
      simpa only [disjoint_comm] using hdisj)
    simpa [twoTagIntervalMinimum, min_comm, max_comm] using hmin
/-- If a nonnegative barrier point is below both endpoint heights and the cutoff, a nonnegative
rational probe records the split in the branching-past state. -/
theorem exists_rational_probe_at_nonnegative_cutoff (f : C(I, ℝ)) {u v m : I}
    (huv : u < v) (hu : u ∈ Set.Ioo (0 : I) 1) (hv : v ∈ Set.Ioo (0 : I) 1)
    (hm : m ∈ Set.Icc u v)
    (hbaseU : max 0 (f m) < f u) (hbaseV : max 0 (f m) < f v)
    {h δ : ℝ} (hcut : max 0 (f m) ≤ h) (hδ : 0 < δ) :
    ∃ q : Set.Ici (0 : ℚ), (q : ℚ) < h + δ ∧ (q : ℚ) < f u ∧ (q : ℚ) < f v ∧
      sInf (taggedCell f u (min ((q : ℚ) : ℝ) h)) < sSup (taggedCell f u (min ((q : ℚ) : ℝ) h)) ∧
      sInf (taggedCell f v (min ((q : ℚ) : ℝ) h)) < sSup (taggedCell f v (min ((q : ℚ) : ℝ) h)) ∧
      (sInf (taggedCell f u (min ((q : ℚ) : ℝ) h)), sSup (taggedCell f u (min ((q : ℚ) : ℝ) h))) ≠
        (sInf (taggedCell f v (min ((q : ℚ) : ℝ) h)), sSup (taggedCell f v (min ((q : ℚ) : ℝ) h))) := by
  have hlow : max 0 (f m) < h + δ := lt_of_le_of_lt hcut (lt_add_of_pos_right h hδ)
  have hupper : max 0 (f m) < min (h + δ) (min (f u) (f v)) :=
    lt_min hlow (lt_min hbaseU hbaseV)
  obtain ⟨q, hmq, hqUpper⟩ := exists_rat_btwn hupper
  have hq0 : (0 : ℚ) ≤ q := by
    exact_mod_cast (le_trans (le_max_left 0 (f m)) hmq.le)
  let qI : Set.Ici (0 : ℚ) := ⟨q, hq0⟩
  have hqCut : (q : ℚ) < h + δ := by
    exact_mod_cast lt_of_lt_of_le hqUpper (min_le_left (h + δ) (min (f u) (f v)))
  have hqu : (q : ℚ) < f u := by
    exact_mod_cast lt_of_lt_of_le
      (lt_of_lt_of_le hqUpper (min_le_right (h + δ) (min (f u) (f v))))
      (min_le_left (f u) (f v))
  have hqv : (q : ℚ) < f v := by
    exact_mod_cast lt_of_lt_of_le
      (lt_of_lt_of_le hqUpper (min_le_right (h + δ) (min (f u) (f v))))
      (min_le_right (f u) (f v))
  have hfmq : f m ≤ (q : ℚ) := le_trans (le_max_right 0 (f m)) hmq.le
  have hfmh : f m ≤ h := le_trans (le_max_right 0 (f m)) hcut
  have hlevel : f m ≤ min ((q : ℚ) : ℝ) h := le_min hfmq hfmh
  have hdisj : Disjoint (taggedCell f u (min ((q : ℚ) : ℝ) h))
      (taggedCell f v (min ((q : ℚ) : ℝ) h)) :=
    taggedCells_disjoint_of_between_point_below f (min ((q : ℚ) : ℝ) h) huv hm hlevel
  have huFrag : u ∈ excursionFragment f (min ((q : ℚ) : ℝ) h) :=
    ⟨hu, lt_of_le_of_lt (min_le_left ((q : ℚ) : ℝ) h) hqu⟩
  have hvFrag : v ∈ excursionFragment f (min ((q : ℚ) : ℝ) h) :=
    ⟨hv, lt_of_le_of_lt (min_le_left ((q : ℚ) : ℝ) h) hqv⟩
  have huNe : (taggedCell f u (min ((q : ℚ) : ℝ) h)).Nonempty :=
    ⟨u, mem_connectedComponentIn huFrag⟩
  have hvNe : (taggedCell f v (min ((q : ℚ) : ℝ) h)).Nonempty :=
    ⟨v, mem_connectedComponentIn hvFrag⟩
  have huLen : sInf (taggedCell f u (min ((q : ℚ) : ℝ) h)) <
      sSup (taggedCell f u (min ((q : ℚ) : ℝ) h)) := by
    have huCell : u ∈ taggedCell f u (min ((q : ℚ) : ℝ) h) := mem_connectedComponentIn huFrag
    have hrep := taggedCell_eq_Ioo_endpoints f u (min ((q : ℚ) : ℝ) h) huNe
    rw [hrep] at huCell
    exact huCell.1.trans huCell.2
  have hvLen : sInf (taggedCell f v (min ((q : ℚ) : ℝ) h)) <
      sSup (taggedCell f v (min ((q : ℚ) : ℝ) h)) := by
    have hvCell : v ∈ taggedCell f v (min ((q : ℚ) : ℝ) h) := mem_connectedComponentIn hvFrag
    have hrep := taggedCell_eq_Ioo_endpoints f v (min ((q : ℚ) : ℝ) h) hvNe
    rw [hrep] at hvCell
    exact hvCell.1.trans hvCell.2
  have hpairNe := taggedCell_endpoint_pair_ne_of_disjoint f hdisj huNe hvNe
  exact ⟨qI, hqCut, hqu, hqv, huLen, hvLen, hpairNe⟩


/-- The interval minimum is attained, with its value equal to the jointly measurable height. -/
theorem exists_twoTagIntervalMinimum_minimizer (f : C(I, ℝ)) (u v : I) :
    ∃ m ∈ Set.Icc (min u v) (max u v),
      f m = twoTagIntervalMinimum f u v ∧
      ∀ x ∈ Set.Icc (min u v) (max u v), f m ≤ f x := by
  let J : Set I := Set.Icc (min u v) (max u v)
  have hne : J.Nonempty := ⟨min u v, ⟨le_rfl, min_le_max⟩⟩
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn hne f.continuous.continuousOn
  have hInf : sInf (f '' J) = f m := by
    apply le_antisymm
    · exact csInf_le ⟨f m, fun y hy => by
        obtain ⟨x, hx, rfl⟩ := hy
        exact hmin hx⟩ ⟨m, hm, rfl⟩
    · apply le_csInf
      · exact ⟨f m, ⟨m, hm, rfl⟩⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact hmin hx
  refine ⟨m, hm, ?_, ?_⟩
  · simpa [twoTagIntervalMinimum, J] using hInf.symm
  · intro x hx
    exact hmin hx

/-- The stopping barrier is the nonnegative interval minimum when both tags survive strictly
above it, and `⊤` when there is no such separating alive interval. -/
noncomputable def twoTagStoppedBarrier (f : C(I, ℝ)) (u v : I) : EReal :=
  let a := max 0 (twoTagIntervalMinimum f u v)
  if u ∈ Set.Ioo (0 : I) 1 ∧ v ∈ Set.Ioo (0 : I) 1 ∧ u ≠ v ∧
      a < f u ∧ a < f v then (a : EReal) else ⊤


/-- Nonempty membership in a tagged cell records an interior tag above the cell height. -/
theorem taggedCell_tag_data_of_nonempty (f : C(I, ℝ)) (t : I) (r : ℝ)
    (hne : (taggedCell f t r).Nonempty) : t ∈ Set.Ioo (0 : I) 1 ∧ r < f t := by
  have ht : t ∈ excursionFragment f r := by
    apply connectedComponentIn_nonempty_iff.mp
    exact hne
  exact ht

/-- The stopped barrier has crossed a deterministic height exactly when a rational tagged-cell
probe records an alive split below that height, or the cells are already split at the height. -/
theorem twoTagStoppedBarrier_le_iff_probe (f : C(I, ℝ)) (u v : I) {h : ℝ}
    (hh : 0 ≤ h) :
    twoTagStoppedBarrier f u v ≤ (h : EReal) ↔
      (∃ q : Set.Ici (0 : ℚ), (q : ℚ) ≤ h ∧
        twoTagAliveDistinctAtLevel f u v (q : ℚ)) ∨
      twoTagAliveDistinctAtLevel f u v h := by
  let a := max 0 (twoTagIntervalMinimum f u v)
  let G := u ∈ Set.Ioo (0 : I) 1 ∧ v ∈ Set.Ioo (0 : I) 1 ∧
    u ≠ v ∧ a < f u ∧ a < f v
  have probeData (r : ℝ) (hr : 0 ≤ r) (hp : twoTagAliveDistinctAtLevel f u v r) :
      G ∧ a ≤ r := by
    obtain ⟨huNe, hvNe, hdisj⟩ := (twoTagAliveDistinctAtLevel_iff f u v r).mp hp
    have huData := taggedCell_tag_data_of_nonempty f u r huNe
    have hvData := taggedCell_tag_data_of_nonempty f v r hvNe
    have huv : u ≠ v := by
      intro hEq
      subst v
      exact hp.2.2 rfl
    have hmin : twoTagIntervalMinimum f u v ≤ r :=
      twoTagIntervalMinimum_le_of_cells_disjoint_unordered f huv huData.1 hvData.1 r hdisj
    have ha : a ≤ r := by
      dsimp [a]
      exact max_le_iff.mpr ⟨hr, hmin⟩
    refine ⟨⟨huData.1, hvData.1, huv, ?_, ?_⟩, ha⟩
    · exact lt_of_le_of_lt ha huData.2
    · exact lt_of_le_of_lt ha hvData.2
  constructor
  · intro hτ
    by_cases hG : G
    · have ha : a ≤ h := by
        simpa [twoTagStoppedBarrier, a, G, hG] using hτ
      rcases hG with ⟨hu, hv, huv, hU, hV⟩
      obtain ⟨m, hm, hvalue, hmin⟩ := exists_twoTagIntervalMinimum_minimizer f u v
      by_cases hsmall : h < min (f u) (f v)
      · have huFrag : u ∈ excursionFragment f h := ⟨hu, lt_of_lt_of_le hsmall (min_le_left _ _)⟩
        have hvFrag : v ∈ excursionFragment f h := ⟨hv, lt_of_lt_of_le hsmall (min_le_right _ _)⟩
        have huNe : (taggedCell f u h).Nonempty := ⟨u, mem_connectedComponentIn huFrag⟩
        have hvNe : (taggedCell f v h).Nonempty := ⟨v, mem_connectedComponentIn hvFrag⟩
        have hmBarrier : f m ≤ h := by
          rw [hvalue]
          exact le_trans (le_max_right 0 (twoTagIntervalMinimum f u v)) ha
        have hdisj : Disjoint (taggedCell f u h) (taggedCell f v h) := by
          rcases lt_or_gt_of_ne huv with huv' | hvu'
          · have hmi : m ∈ Set.Icc u v := by
              simpa [min_eq_left huv'.le, max_eq_right huv'.le] using hm
            exact taggedCells_disjoint_of_between_point_below f h huv' hmi hmBarrier
          · have hmi : m ∈ Set.Icc v u := by
              simpa [min_eq_right hvu'.le, max_eq_left hvu'.le] using hm
            rw [disjoint_comm]
            exact taggedCells_disjoint_of_between_point_below f h hvu' hmi hmBarrier
        exact Or.inr ((twoTagAliveDistinctAtLevel_iff f u v h).2 ⟨huNe, hvNe, hdisj⟩)
      · have hminLe : min (f u) (f v) ≤ h := le_of_not_gt hsmall
        have hcut : max 0 (f m) ≤ h := by
          rw [hvalue]
          exact ha
        have hU' : max 0 (twoTagIntervalMinimum f u v) < f u := by
          simpa [a] using hU
        have hV' : max 0 (twoTagIntervalMinimum f u v) < f v := by
          simpa [a] using hV
        have hbaseU : max 0 (f m) < f u := by rw [hvalue]; exact hU'
        have hbaseV : max 0 (f m) < f v := by rw [hvalue]; exact hV'
        rcases lt_or_gt_of_ne huv with huv' | hvu
        · have hm' : m ∈ Set.Icc u v := by
            simpa [min_eq_left huv'.le, max_eq_right huv'.le] using hm
          obtain ⟨q, hqb, hqu, hqv, hlenU, hlenV, hpair⟩ :=
            exists_rational_probe_at_nonnegative_cutoff f huv' hu hv hm' hbaseU hbaseV hcut zero_lt_one
          have hqle : (q : ℚ) ≤ h := le_trans (lt_min hqu hqv).le hminLe
          have hqleR : ((q : ℚ) : ℝ) ≤ h := by exact_mod_cast hqle
          have hprobe : twoTagAliveDistinctAtLevel f u v (q : ℚ) := by
            simpa [twoTagAliveDistinctAtLevel, min_eq_left hqleR] using
              (show sInf (taggedCell f u (min ((q : ℚ) : ℝ) h)) <
                sSup (taggedCell f u (min ((q : ℚ) : ℝ) h)) ∧
                sInf (taggedCell f v (min ((q : ℚ) : ℝ) h)) <
                sSup (taggedCell f v (min ((q : ℚ) : ℝ) h)) ∧
                (sInf (taggedCell f u (min ((q : ℚ) : ℝ) h)),
                  sSup (taggedCell f u (min ((q : ℚ) : ℝ) h))) ≠
                (sInf (taggedCell f v (min ((q : ℚ) : ℝ) h)),
                  sSup (taggedCell f v (min ((q : ℚ) : ℝ) h))) from ⟨hlenU, hlenV, hpair⟩)
          exact Or.inl ⟨q, hqle, hprobe⟩
        · have hm' : m ∈ Set.Icc v u := by
            simpa [min_eq_right hvu.le, max_eq_left hvu.le] using hm
          obtain ⟨q, hqb, hqv, hqu, hlenV, hlenU, hpair⟩ :=
            exists_rational_probe_at_nonnegative_cutoff f hvu hv hu hm' hbaseV hbaseU hcut zero_lt_one
          have hminLe' : min (f v) (f u) ≤ h := by simpa [min_comm] using hminLe
          have hqle : (q : ℚ) ≤ h := le_trans (lt_min hqv hqu).le hminLe'
          have hqleR : ((q : ℚ) : ℝ) ≤ h := by exact_mod_cast hqle
          have hprobe : twoTagAliveDistinctAtLevel f u v (q : ℚ) := by
            have hpair' : (sInf (taggedCell f u (min ((q : ℚ) : ℝ) h)),
                sSup (taggedCell f u (min ((q : ℚ) : ℝ) h))) ≠
                (sInf (taggedCell f v (min ((q : ℚ) : ℝ) h)),
                sSup (taggedCell f v (min ((q : ℚ) : ℝ) h))) := by
              intro heq
              exact hpair heq.symm
            have hdata : sInf (taggedCell f u (min ((q : ℚ) : ℝ) h)) <
                sSup (taggedCell f u (min ((q : ℚ) : ℝ) h)) ∧
                sInf (taggedCell f v (min ((q : ℚ) : ℝ) h)) <
                sSup (taggedCell f v (min ((q : ℚ) : ℝ) h)) ∧
                (sInf (taggedCell f u (min ((q : ℚ) : ℝ) h)),
                  sSup (taggedCell f u (min ((q : ℚ) : ℝ) h))) ≠
                (sInf (taggedCell f v (min ((q : ℚ) : ℝ) h)),
                  sSup (taggedCell f v (min ((q : ℚ) : ℝ) h))) :=
              ⟨hlenU, hlenV, hpair'⟩
            simpa [twoTagAliveDistinctAtLevel, min_eq_left hqleR] using hdata
          exact Or.inl ⟨q, hqle, hprobe⟩
    · have hcond : ¬ (u ∈ Set.Ioo (0 : I) 1 ∧ v ∈ Set.Ioo (0 : I) 1 ∧
          u ≠ v ∧ max 0 (twoTagIntervalMinimum f u v) < f u ∧
          max 0 (twoTagIntervalMinimum f u v) < f v) := by
        simpa [G, a] using hG
      have hbad : False := by
        dsimp [twoTagStoppedBarrier] at hτ
        simp only [ite_eq_right hcond] at hτ
        simp at hτ
      exact hbad.elim
  · rintro (⟨q, hqh, hp⟩ | hp)
    · have hq0 : (0 : ℚ) ≤ (q : ℚ) := q.property
      have hdata := probeData (q : ℚ) (by exact_mod_cast hq0) hp
      have hG : G := hdata.1
      have ha : a ≤ h := hdata.2.trans hqh
      simpa [twoTagStoppedBarrier, a, G, hG] using ha
    · have hdata := probeData h hh hp
      have hG : G := hdata.1
      have ha : a ≤ h := hdata.2
      simpa [twoTagStoppedBarrier, a, G, hG] using ha


end LISPowerLaw.Proofs.TwoTagBranching

end
