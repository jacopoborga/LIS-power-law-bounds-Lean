module

public import Mathlib
public import LISPowerLaw.Proofs.FragmentCells.Core
public import LISPowerLaw.Proofs.LowerBoundCells.Regularity

/-! Pathwise ingredients for the retained-jump gate T168. -/

@[expose] public section

namespace LISPowerLaw.Proofs.LowerBoundCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.FragmentCells
open scoped unitInterval ENNReal NNReal

/-- On a strictly positive interior path with zero endpoints, sufficiently low levels leave the
tagged component with volume greater than one half. -/
theorem taggedFragmentLength_gt_half_of_small_level (f : C(I, ℝ)) {t : I}
    (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1)
    (hpos : ∀ x : I, 0 < (x : ℝ) → (x : ℝ) < 1 → 0 < f x) :
    ∃ η : ℝ, 0 < η ∧ ∀ h : ℝ, 0 < h → h < η →
      1 / 2 < taggedFragmentLength f t h := by
  let δ : ℝ := min ((t : ℝ) / 2) (min ((1 - (t : ℝ)) / 2) (1 / 8))
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  have hδt : δ < (t : ℝ) := by
    dsimp [δ]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith [ht₀])
  have hδright : δ < 1 - (t : ℝ) := by
    dsimp [δ]
    exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _))
      (by linarith [ht₁])
  have hδquarter : δ < 1 / 4 := by
    dsimp [δ]
    exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num)
  let a : I := ⟨δ, ⟨le_of_lt hδpos, by linarith [hδright, ht₀]⟩⟩
  let b : I := ⟨1 - δ, ⟨by linarith [hδquarter], by linarith [hδpos]⟩⟩
  have hab : a ≤ b := by
    change δ ≤ 1 - δ
    linarith [hδquarter]
  let K : Set I := Set.Icc a b
  have hKpos : ∀ x ∈ K, 0 < f x := by
    intro x hx
    apply hpos x
    · exact lt_of_lt_of_le hδpos (by exact_mod_cast hx.1)
    · have hb_lt : (b : ℝ) < 1 := by
        change 1 - δ < 1
        linarith [hδpos]
      exact lt_of_le_of_lt (by exact_mod_cast hx.2) hb_lt
  obtain ⟨x, hxK, hmin⟩ := (isCompact_Icc : IsCompact K).exists_isMinOn
    (Set.nonempty_Icc.mpr hab) f.continuous.continuousOn
  let η : ℝ := f x
  have hη : 0 < η := by
    dsimp [η]
    exact hKpos x hxK
  refine ⟨η, hη, ?_⟩
  intro h hhpos hhη
  have hKsub : K ⊆ excursionFragment f h := by
    intro y hy
    have hyint : y ∈ Set.Ioo (0 : I) 1 := by
      constructor
      · exact lt_of_lt_of_le (by exact_mod_cast hδpos) hy.1
      · have hb_lt : (b : I) < 1 := by
          change (1 - δ : ℝ) < 1
          exact_mod_cast (by linarith [hδpos])
        exact lt_of_le_of_lt hy.2 hb_lt
    have hminy := hmin hy
    exact ⟨hyint, lt_of_lt_of_le hhη (by simpa [η] using hminy)⟩
  have htK : t ∈ K := by
    constructor
    · exact_mod_cast le_of_lt hδt
    · change (t : ℝ) ≤ 1 - δ
      linarith [hδright]
  have hinterval : Set.Ioo a b ⊆ taggedCell f t h := by
    intro y hy
    apply (mem_taggedCell_iff f t y h).2
    intro z hz
    have hzK : z ∈ K := by
      rcases le_total t y with hty | hyt
      · have hzy : z ∈ Set.Icc t y := by
          simpa only [Set.uIcc_of_le hty] using hz
        exact ⟨le_trans htK.1 hzy.1, le_trans hzy.2 hy.2.le⟩
      · have hyz : z ∈ Set.Icc y t := by
          have hz' : z ∈ Set.uIcc y t := by simpa only [Set.uIcc_comm] using hz
          simpa only [Set.uIcc_of_le hyt] using hz'
        exact ⟨le_trans hy.1.le hyz.1, le_trans hyz.2 htK.2⟩
    exact hKsub hzK
  have hmeasure :
      (volume (Set.Ioo a b)).toReal ≤ taggedFragmentLength f t h := by
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hinterval)
  have hvol : (volume (Set.Ioo a b)).toReal = 1 - 2 * δ := by
    rw [unitInterval.volume_Ioo]
    rw [ENNReal.toReal_ofReal]
    · simp [a, b]
      ring
    · exact sub_nonneg.mpr (by exact_mod_cast hab)
  calc
    1 / 2 < 1 - 2 * δ := by linarith [hδquarter]
    _ = (volume (Set.Ioo a b)).toReal := hvol.symm
    _ ≤ taggedFragmentLength f t h := hmeasure

/-- A strict interior local minimum splits a cell containing a point to its right: the full left
limit of the tagged fragment has strictly more volume than the fragment at the minimum level. -/
theorem taggedFragmentLength_lt_left_at_splitMinimum {f : C(I, ℝ)} {m t : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : I,
      |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x)
    (hstrict : Regularity.HasStrictDistinctInteriorLocalMinima f)
    (hmMem : m ∈ splitCell f m hm) (htMem : t ∈ splitCell f m hm) (hmt : m < t) :
    taggedFragmentLength f t (f m) < taggedFragmentLengthLeft f t (f m) := by
  let S : Set I := splitCell f m hm
  let A : Set I := S ∩ Set.Ioi m
  have hOpen : IsOpen S := isOpen_interior
  have hNhd := hOpen.mem_nhds hmMem
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hNhd
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm.1.1
  have hm1 : (m : ℝ) < 1 := by exact_mod_cast hm.1.2
  let d : ℝ := min (r / 2) ((m : ℝ) / 2)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdm : d < (m : ℝ) := by
    dsimp [d]
    have hhalf : (m : ℝ) / 2 < (m : ℝ) := by linarith [hm0]
    exact lt_of_le_of_lt (min_le_right _ _) hhalf
  let c : I := ⟨(m : ℝ) - d, ⟨by linarith [hdm], by linarith [hm1, hd]⟩⟩
  have hcm : (c : ℝ) < (m : ℝ) := by
    change (m : ℝ) - d < (m : ℝ)
    exact sub_lt_self _ hd
  have hleftBall : Set.Ioo c m ⊆ Metric.ball m r := by
    intro x hx
    change dist x m < r
    have hdist : dist (x : I) m = dist (x : ℝ) (m : ℝ) := rfl
    have hxm : (x : ℝ) ≤ (m : ℝ) := by exact_mod_cast hx.2.le
    rw [hdist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxm)]
    rw [show -((x : ℝ) - (m : ℝ)) = (m : ℝ) - (x : ℝ) by ring]
    have hcx : (c : ℝ) < (x : ℝ) := hx.1
    calc
      (m : ℝ) - (x : ℝ) < (m : ℝ) - (c : ℝ) := by linarith
      _ = d := by simp [c]
      _ ≤ r / 2 := min_le_left _ _
      _ < r := by linarith [hr]
  have hleftSub : Set.Ioo c m ⊆ S \ A := by
    intro x hx
    constructor
    · exact hball (hleftBall hx)
    · intro hxA
      exact (not_lt_of_ge (le_of_lt hx.2)) hxA.2
  have hleftPos : 0 < volume (Set.Ioo c m) := by
    rw [unitInterval.volume_Ioo]
    apply ENNReal.ofReal_pos.mpr
    exact sub_pos.mpr hcm
  have hdiffPos : 0 < volume (S \ A) := lt_of_lt_of_le hleftPos (measure_mono hleftSub)
  have hAsub : A ⊆ S := Set.inter_subset_left
  have hAmeas : MeasurableSet A := hOpen.measurableSet.inter isOpen_Ioi.measurableSet
  have hAdd : volume (S \ A) + volume A = volume S := by
    simpa [A, Set.inter_eq_right.mpr hAsub] using
      (measure_sdiff_add_inter (μ := (volume : Measure I)) S hAmeas)
  have hmeasure : volume A < volume S := by
    calc
      volume A < volume A + volume (S \ A) :=
        ENNReal.lt_add_right (measure_ne_top _ _) (ne_of_gt hdiffPos)
      _ = volume (S \ A) + volume A := add_comm _ _
      _ = volume S := hAdd
  have hmeasureReal : (volume A).toReal < (volume S).toReal :=
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2 hmeasure
  have hLeft : taggedFragmentLengthLeft f t (f m) = (volume S).toReal := by
    exact taggedFragmentLengthLeft_of_mem_splitCell hm htMem
  have hCell : taggedCell f t (f m) = A := by
    exact taggedCell_eq_splitCell_inter_Ioi hm hstrict htMem hmt
  calc
    taggedFragmentLength f t (f m) = (volume A).toReal := by
      simp [taggedFragmentLength, hCell, A, S]
    _ < (volume S).toReal := hmeasureReal
    _ = taggedFragmentLengthLeft f t (f m) := hLeft.symm

/-- The local minimum itself is an interior point of its split cell. -/
theorem splitCell_self_mem_of_localMinWitness {f : C(I, ℝ)} {m : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : I,
      |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x) :
    m ∈ splitCell f m hm := by
  obtain ⟨ε, hε, hmin⟩ := hm.2
  let ρ : ℝ := min (ε / 2) (min ((m : ℝ) / 2) ((1 - (m : ℝ)) / 2))
  have hρ : 0 < ρ := by
    dsimp [ρ]
    have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm.1.1
    have hm1 : (m : ℝ) < 1 := by exact_mod_cast hm.1.2
    positivity
  have hρε : ρ < ε := by
    dsimp [ρ]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hε])
  have hρm : ρ < (m : ℝ) := by
    dsimp [ρ]
    have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm.1.1
    exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _))
      (by linarith [hm0])
  have hρone : ρ < 1 - (m : ℝ) := by
    dsimp [ρ]
    have hm1 : (m : ℝ) < 1 := by exact_mod_cast hm.1.2
    exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _))
      (by linarith [hm1])
  have hballSubset : Metric.ball m ρ ⊆ ⋂ l ∈ Set.Iio (f m), taggedCell f m l := by
    intro y hy
    have hyMetric : dist (y : ℝ) (m : ℝ) < ρ := by
      have hdist : dist (y : I) m = dist (y : ℝ) (m : ℝ) := rfl
      simpa only [Metric.mem_ball, hdist, Real.dist_eq] using hy
    have hyAbs : |(y : ℝ) - (m : ℝ)| < ρ := by
      simpa only [Real.dist_eq, abs_sub_comm] using hyMetric
    apply Set.mem_iInter₂.2
    intro l hl
    apply (mem_taggedCell_iff f m y l).2
    intro z hz
    have hzAbs : |(z : ℝ) - (m : ℝ)| ≤ |(y : ℝ) - (m : ℝ)| := by
      rcases le_total m y with hmy | hym
      · have hz' : z ∈ Set.Icc m y := by
          simpa only [Set.uIcc_of_le hmy] using hz
        have hzm : (m : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz'.1
        have hzy : (z : ℝ) ≤ (y : ℝ) := by exact_mod_cast hz'.2
        rw [abs_of_nonneg (sub_nonneg.mpr hzm), abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hmy))]
        exact sub_le_sub_right hzy _
      · have hz' : z ∈ Set.Icc y m := by
          have hzcomm : z ∈ Set.uIcc y m := by simpa only [Set.uIcc_comm] using hz
          simpa only [Set.uIcc_of_le hym] using hzcomm
        have hyz : (y : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz'.1
        have hzm : (z : ℝ) ≤ (m : ℝ) := by exact_mod_cast hz'.2
        rw [abs_of_nonpos (sub_nonpos.mpr hzm), abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hym))]
        have hneg : (m : ℝ) - (z : ℝ) ≤ (m : ℝ) - (y : ℝ) := sub_le_sub_left hyz (m : ℝ)
        linarith
    have hzAbsLt : |(z : ℝ) - (m : ℝ)| < ρ := lt_of_le_of_lt hzAbs hyAbs
    have hzε : |(z : ℝ) - (m : ℝ)| < ε := lt_trans hzAbsLt hρε
    have hzmin := hmin z hzε
    have hzint : z ∈ Set.Ioo (0 : I) 1 := by
      have habs := abs_lt.mp hzAbsLt
      constructor
      · change (0 : ℝ) < (z : ℝ)
        linarith [habs.1, hρm]
      · change (z : ℝ) < 1
        linarith [habs.2, hρone]
    exact ⟨hzint, lt_of_lt_of_le hl hzmin⟩
  have hballNhd : Metric.ball m ρ ∈ 𝓝 m := Metric.ball_mem_nhds m hρ
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hballNhd hballSubset)

/-- A local minimum supplies the explicit neighborhood witness used by `splitCell`. -/
theorem exists_localMinWitness {f : C(I, ℝ)} {m : I}
    (hmin : IsLocalMin (fun x : I => f x) m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : I,
      |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x := by
  change ∀ᶠ x : I in 𝓝 m, f m ≤ f x at hmin
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmin
  refine ⟨ε, hε, ?_⟩
  intro x hx
  have hdist : dist x m < ε := by
    have hdist' : dist (x : I) m = dist (x : ℝ) (m : ℝ) := rfl
    rw [hdist', Real.dist_eq]
    simpa only [abs_sub_comm] using hx
  exact hball (Metric.mem_ball.mpr hdist)

/-- A right record at a local minimum puts the record endpoint in the split cell. -/
theorem recordRightEndpoint_mem_splitCell {f : C(I, ℝ)} {m t : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : I,
      |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x)
    (hrecord : ∀ x : I, m ≤ x → x ≤ t → f m ≤ f x)
    (hmt : m < t) (ht : t ∈ Set.Ioo (0 : I) 1) (hft : f m < f t) :
    t ∈ splitCell f m hm := by
  have hlevels : t ∈ ⋂ l ∈ Set.Iio (f m), taggedCell f m l := by
    apply Set.mem_iInter₂.2
    intro l hl
    apply (mem_taggedCell_iff f m t l).2
    intro x hx
    have hxt : x ∈ Set.Icc m t := by
      simpa only [Set.uIcc_of_le hmt.le] using hx
    have hxint : x ∈ Set.Ioo (0 : I) 1 :=
      ⟨lt_of_lt_of_le hm.1.1 hxt.1, lt_of_le_of_lt hxt.2 ht.2⟩
    exact ⟨hxint, lt_of_lt_of_le hl (hrecord x hxt.1 hxt.2)⟩
  let h : ℝ := (f m + f t) / 2
  have hmh : f m ≤ h := by dsimp [h]; linarith
  have hht : h < f t := by dsimp [h]; linarith
  have htCell : t ∈ taggedCell f t h := by
    change t ∈ connectedComponentIn (excursionFragment f h) t
    exact mem_connectedComponentIn ⟨ht, hht⟩
  exact (taggedCell_subset_splitCell hm hlevels hmh) htCell

/-- Dense local minima near a zero endpoint yield a local record minimum below any prescribed
positive level beneath the tagged endpoint height. -/
theorem exists_small_record_localMin {f : C(I, ℝ)} {t : I}
    (ht : t ∈ Set.Ioo (0 : I) 1) (h0 : f 0 = 0)
    (hpos : ∀ x : I, 0 < (x : ℝ) → (x : ℝ) < 1 → 0 < f x)
    (hdense : Dense {x : I | IsLocalMin (fun y : I => f y) x})
    {c : ℝ} (hc : 0 < c) (hct : c < f t) :
    ∃ m : I, 0 < (m : ℝ) ∧ m < t ∧ IsLocalMin (fun y : I => f y) m ∧ 0 < f m ∧ f m < c ∧
      ∀ x : I, m ≤ x → x ≤ t → f m ≤ f x := by
  have hcontAt : ContinuousAt (fun x : I => f x) (0 : I) := f.continuous.continuousAt
  have hcont :=
    (Metric.continuousAt_iff (f := fun x : I => f x) (a := (0 : I))).mp hcontAt c hc
  obtain ⟨δ, hδ, hδf⟩ := hcont
  let β : ℝ := min (δ / 2) ((t : ℝ) / 2)
  have hβ : 0 < β := by
    dsimp [β]
    have htpos : 0 < (t : ℝ) := by exact_mod_cast ht.1
    positivity
  have hβδ : β < δ := by
    dsimp [β]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hδ])
  have hβt : β < (t : ℝ) := by
    dsimp [β]
    have htpos : 0 < (t : ℝ) := by exact_mod_cast ht.1
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith [htpos])
  let b : I := ⟨β, ⟨le_of_lt hβ,
    le_of_lt (lt_trans hβt (by exact_mod_cast ht.2))⟩⟩
  have hbpos : (0 : I) < b := by exact_mod_cast hβ
  have hne : (Set.Ioo (0 : I) b).Nonempty := by
    obtain ⟨x, hx0, hxb⟩ := exists_between hbpos
    exact ⟨x, ⟨hx0, hxb⟩⟩
  obtain ⟨x₀, hx₀local, hx₀open⟩ := hdense.exists_mem_open isOpen_Ioo hne
  have hx₀int : x₀ ∈ Set.Ioo (0 : I) b := hx₀open
  have hx₀small : dist x₀ (0 : I) < δ := by
    have hdist : dist (x₀ : I) 0 = dist (x₀ : ℝ) 0 := rfl
    rw [hdist, Real.dist_eq]
    have hx₀real : 0 < (x₀ : ℝ) ∧ (x₀ : ℝ) < β := by
      exact_mod_cast hx₀int
    rw [sub_zero, abs_of_pos hx₀real.1]
    exact lt_trans hx₀real.2 hβδ
  have hfx₀ : f x₀ < c := by
    have hdist := hδf hx₀small
    rw [h0] at hdist
    have hdist' : |f x₀| < c := by simpa only [Real.dist_eq, sub_zero] using hdist
    exact (abs_lt.mp hdist').2
  have hx₀t : x₀ < t := by
    have hx₀real : (x₀ : ℝ) < β := by exact_mod_cast hx₀int.2
    exact_mod_cast lt_trans hx₀real hβt
  have hcompact : IsCompact (Set.Icc x₀ t) := isCompact_Icc
  obtain ⟨m, hmIcc, hmin⟩ := hcompact.exists_isMinOn
    (Set.nonempty_Icc.mpr hx₀t.le) f.continuous.continuousOn
  have hrecord : ∀ x : I, m ≤ x → x ≤ t → f m ≤ f x := by
    intro x hmx hxt
    exact hmin ⟨le_trans hmIcc.1 hmx, hxt⟩
  have hfmxc : f m < c := lt_of_le_of_lt (hmin ⟨le_rfl, hx₀t.le⟩) hfx₀
  have hfmpos : 0 < f m := by
    apply hpos m
    · have hmpos : 0 < (m : ℝ) := lt_of_lt_of_le (by exact_mod_cast hx₀int.1) (by exact_mod_cast hmIcc.1)
      exact hmpos
    · have hmle : (m : ℝ) ≤ (t : ℝ) := by exact_mod_cast hmIcc.2
      have htlt : (t : ℝ) < 1 := by exact_mod_cast ht.2
      have hmtReal : (m : ℝ) < 1 := lt_of_le_of_lt hmle htlt
      exact hmtReal
  have hmt : m < t := by
    by_contra hnot
    have htm : t ≤ m := le_of_not_gt hnot
    have hEq : m = t := le_antisymm hmIcc.2 htm
    have : f t < c := by simpa [hEq] using hfmxc
    exact (not_lt_of_ge hct.le) this
  have hlocal : IsLocalMin (fun y : I => f y) m := by
    by_cases hmx : m = x₀
    · subst m
      exact hx₀local
    · have hxm : x₀ < m := lt_of_le_of_ne hmIcc.1 (Ne.symm hmx)
      have hneigh : Set.Icc x₀ t ∈ 𝓝 m := by
        apply Filter.mem_of_superset (Ioo_mem_nhds hxm hmt)
        exact Set.Ioo_subset_Icc_self
      exact hmin.isLocalMin hneigh
  have hm0 : 0 < (m : ℝ) := by
    exact lt_of_lt_of_le (by exact_mod_cast hx₀int.1) (by exact_mod_cast hmIcc.1)
  exact ⟨m, hm0, hmt, hlocal, hfmpos, hfmxc, hrecord⟩

/-- At arbitrarily low positive heights, a right-record local minimum gives a retained jump while
the tagged fragment still has volume greater than one half. -/
theorem exists_qualifyingHeight_below {f : C(I, ℝ)} {t : I}
    (ht : t ∈ Set.Ioo (0 : I) 1) (h0 : f 0 = 0)
    (hpos : ∀ x : I, 0 < (x : ℝ) → (x : ℝ) < 1 → 0 < f x)
    (hdense : Dense {x : I | IsLocalMin (fun y : I => f y) x})
    (hstrict : Regularity.HasStrictDistinctInteriorLocalMinima f)
    {c : ℝ} (hc : 0 < c) (hct : c < f t) :
    ∃ h : ℝ, 0 < h ∧ h < c ∧
      taggedFragmentLength f t h < taggedFragmentLengthLeft f t h ∧
      1 / 2 < taggedFragmentLength f t h := by
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast ht.1
  have ht1 : (t : ℝ) < 1 := by exact_mod_cast ht.2
  obtain ⟨η, hη, hηF⟩ := taggedFragmentLength_gt_half_of_small_level f ht0 ht1 hpos
  let d : ℝ := min c η
  have hd : 0 < d := by dsimp [d]; positivity
  have hdc : d ≤ c := min_le_left _ _
  have hdη : d ≤ η := min_le_right _ _
  have hdt : d < f t := lt_of_le_of_lt hdc hct
  obtain ⟨m, hm0, hmt, hlocal, hmfpos, hmfc, hrecord⟩ :=
    exists_small_record_localMin ht h0 hpos hdense hd hdt
  obtain ⟨ε, hε, hweak⟩ := exists_localMinWitness hlocal
  let hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : I,
      |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x :=
    ⟨⟨by exact_mod_cast hm0, by exact_mod_cast lt_trans hmt (by exact_mod_cast ht.2)⟩,
      ⟨ε, hε, hweak⟩⟩
  have hmMem : m ∈ splitCell f m hm := splitCell_self_mem_of_localMinWitness hm
  have htMem : t ∈ splitCell f m hm :=
    recordRightEndpoint_mem_splitCell hm hrecord hmt ht (lt_trans hmfc hdt)
  have hjump : taggedFragmentLength f t (f m) < taggedFragmentLengthLeft f t (f m) :=
    taggedFragmentLength_lt_left_at_splitMinimum hm hstrict hmMem htMem hmt
  have hlarge : 1 / 2 < taggedFragmentLength f t (f m) :=
    hηF (f m) hmfpos (lt_of_lt_of_le hmfc hdη)
  exact ⟨f m, hmfpos, lt_of_lt_of_le hmfc hdc, hjump, hlarge⟩

/-- The small qualifying heights constructed above retain their local-minimum witnesses. -/
theorem exists_qualifyingLocalMinValue_below {f : C(I, ℝ)} {t : I}
    (ht : t ∈ Set.Ioo (0 : I) 1) (h0 : f 0 = 0)
    (hpos : ∀ x : I, 0 < (x : ℝ) → (x : ℝ) < 1 → 0 < f x)
    (hdense : Dense {x : I | IsLocalMin (fun y : I => f y) x})
    (hstrict : Regularity.HasStrictDistinctInteriorLocalMinima f)
    {c : ℝ} (hc : 0 < c) (hct : c < f t) :
    ∃ m : I, m ∈ Set.Ioo (0 : I) 1 ∧ IsLocalMin (fun y : I => f y) m ∧
      0 < f m ∧ f m < c ∧
      taggedFragmentLength f t (f m) < taggedFragmentLengthLeft f t (f m) ∧
      1 / 2 < taggedFragmentLength f t (f m) := by
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast ht.1
  have ht1 : (t : ℝ) < 1 := by exact_mod_cast ht.2
  obtain ⟨η, hη, hηF⟩ := taggedFragmentLength_gt_half_of_small_level f ht0 ht1 hpos
  let d : ℝ := min c η
  have hd : 0 < d := by dsimp [d]; positivity
  have hdc : d ≤ c := min_le_left _ _
  have hdη : d ≤ η := min_le_right _ _
  have hdt : d < f t := lt_of_le_of_lt hdc hct
  obtain ⟨m, hm0, hmt, hlocal, hmfpos, hmfc, hrecord⟩ :=
    exists_small_record_localMin ht h0 hpos hdense hd hdt
  obtain ⟨ε, hε, hweak⟩ := exists_localMinWitness hlocal
  let hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : I,
      |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x :=
    ⟨⟨by exact_mod_cast hm0, by exact_mod_cast lt_trans hmt (by exact_mod_cast ht.2)⟩,
      ⟨ε, hε, hweak⟩⟩
  have hmMem : m ∈ splitCell f m hm := splitCell_self_mem_of_localMinWitness hm
  have htMem : t ∈ splitCell f m hm :=
    recordRightEndpoint_mem_splitCell hm hrecord hmt ht (lt_trans hmfc hdt)
  have hjump : taggedFragmentLength f t (f m) < taggedFragmentLengthLeft f t (f m) :=
    taggedFragmentLength_lt_left_at_splitMinimum hm hstrict hmMem htMem hmt
  have hlarge : 1 / 2 < taggedFragmentLength f t (f m) :=
    hηF (f m) hmfpos (lt_of_lt_of_le hmfc hdη)
  have hmInterior : m ∈ Set.Ioo (0 : I) 1 :=
    ⟨by exact_mod_cast hm0, by exact_mod_cast lt_trans hmt (by exact_mod_cast ht.2)⟩
  exact ⟨m, hmInterior, hlocal, hmfpos, lt_of_lt_of_le hmfc hdc, hjump, hlarge⟩

/-- Infinitely many qualifying retained jump heights have a local-minimum witness. -/
theorem infinite_qualifyingLocalMinValues_of_denseLocalMinima {f : C(I, ℝ)} {t : I}
    (ht : t ∈ Set.Ioo (0 : I) 1) (h0 : f 0 = 0)
    (hpos : ∀ x : I, 0 < (x : ℝ) → (x : ℝ) < 1 → 0 < f x)
    (hdense : Dense {x : I | IsLocalMin (fun y : I => f y) x})
    (hstrict : Regularity.HasStrictDistinctInteriorLocalMinima f) :
    Set.Infinite {h : ℝ | ∃ m : I, m ∈ Set.Ioo (0 : I) 1 ∧
      IsLocalMin (fun y : I => f y) m ∧ f m = h ∧
      0 < h ∧ taggedFragmentLength f t h < taggedFragmentLengthLeft f t h ∧
      1 / 2 < taggedFragmentLength f t h} := by
  let Q : Set ℝ := {h | ∃ m : I, m ∈ Set.Ioo (0 : I) 1 ∧
    IsLocalMin (fun y : I => f y) m ∧ f m = h ∧
    0 < h ∧ taggedFragmentLength f t h < taggedFragmentLengthLeft f t h ∧
    1 / 2 < taggedFragmentLength f t h}
  change Set.Infinite Q
  by_contra hnot
  have hfinite : Q.Finite := Set.not_infinite.mp hnot
  have hft : 0 < f t := hpos t (by exact_mod_cast ht.1) (by exact_mod_cast ht.2)
  have hQnon : Q.Nonempty := by
    let c : ℝ := f t / 2
    have hc : 0 < c := by dsimp [c]; positivity
    have hct : c < f t := by dsimp [c]; linarith
    obtain ⟨m, hmI, hlocal, hmpos, _, hjump, hlarge⟩ :=
      exists_qualifyingLocalMinValue_below ht h0 hpos hdense hstrict hc hct
    refine ⟨f m, ?_⟩
    change ∃ m' : I, _
    exact ⟨m, hmI, hlocal, rfl, hmpos, hjump, hlarge⟩
  obtain ⟨q, hq, hqmin⟩ := Set.exists_min_image Q id hfinite hQnon
  rcases hq with ⟨m, hmI, hlocal, rfl, hqpos, hjumpq, hlargeq⟩
  let c : ℝ := min (f m / 2) (f t / 2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hct : c < f t := by
    dsimp [c]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hft])
  have hcq : c < f m := by
    dsimp [c]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hqpos])
  obtain ⟨m', hmI', hlocal', hmpos', hmc, hjump', hlarge'⟩ :=
    exists_qualifyingLocalMinValue_below ht h0 hpos hdense hstrict hc hct
  have hm'Q : f m' ∈ Q := by
    change ∃ n : I, _
    exact ⟨m', hmI', hlocal', rfl, hmpos', hjump', hlarge'⟩
  have hmin := hqmin (f m') hm'Q
  exact (not_lt_of_ge hmin) (lt_trans hmc hcq)

/-- If qualifying retained-jump heights occur below every small positive threshold, there are
infinitely many of them. -/
theorem infinite_qualifyingHeights_of_denseLocalMinima {f : C(I, ℝ)} {t : I}
    (ht : t ∈ Set.Ioo (0 : I) 1) (h0 : f 0 = 0)
    (hpos : ∀ x : I, 0 < (x : ℝ) → (x : ℝ) < 1 → 0 < f x)
    (hdense : Dense {x : I | IsLocalMin (fun y : I => f y) x})
    (hstrict : Regularity.HasStrictDistinctInteriorLocalMinima f) :
    Set.Infinite {h : ℝ | 0 < h ∧
      taggedFragmentLength f t h < taggedFragmentLengthLeft f t h ∧
      1 / 2 < taggedFragmentLength f t h} := by
  let Q : Set ℝ := {h | 0 < h ∧
    taggedFragmentLength f t h < taggedFragmentLengthLeft f t h ∧
    1 / 2 < taggedFragmentLength f t h}
  change Set.Infinite Q
  by_contra hnot
  have hfinite : Q.Finite := Set.not_infinite.mp hnot
  have hQnon : Q.Nonempty := by
    have hft : 0 < f t := hpos t (by exact_mod_cast ht.1) (by exact_mod_cast ht.2)
    let c : ℝ := f t / 2
    have hc : 0 < c := by dsimp [c]; positivity
    have hct : c < f t := by dsimp [c]; linarith
    obtain ⟨h, hhpos, _, hjump, hlarge⟩ :=
      exists_qualifyingHeight_below ht h0 hpos hdense hstrict hc hct
    refine ⟨h, ?_⟩
    change 0 < h ∧ _
    exact ⟨hhpos, hjump, hlarge⟩
  obtain ⟨q, hq, hqmin⟩ := Set.exists_min_image Q id hfinite hQnon
  have hqpos : 0 < q := hq.1
  have hft : 0 < f t := hpos t (by exact_mod_cast ht.1) (by exact_mod_cast ht.2)
  let c : ℝ := min (q / 2) (f t / 2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hct : c < f t := by
    dsimp [c]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hft])
  have hcq : c < q := by
    dsimp [c]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hqpos])
  obtain ⟨h, hhpos, hhc, hjump, hlarge⟩ :=
    exists_qualifyingHeight_below ht h0 hpos hdense hstrict hc hct
  have hhQ : h ∈ Q := by
    change 0 < h ∧ _
    exact ⟨hhpos, hjump, hlarge⟩
  exact (not_lt_of_ge (hqmin h hhQ)) (lt_trans hhc hcq)

/-- Gate T168, verbatim: almost surely there are infinitely many retained tagged-fragment jumps
whose fragment length exceeds one half. -/
theorem clm3_retained_jumps (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (T : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hT : HasLaw T (volume : Measure I) P)
    (hTind : IndepFun T (fun ω => ((fun t => e ω t : I → ℝ), s ω)) P) :
    ∀ᵐ ω ∂P, Set.Infinite {h : ℝ | 0 < h ∧
      taggedFragmentLength (e ω) (T ω) h < taggedFragmentLengthLeft (e ω) (T ω) h ∧
      1 / 2 < taggedFragmentLength (e ω) (T ω) h} := by
  have _p := p
  have _hp0 := hp0
  have _hp1 := hp1
  have _hs := hs
  have _hes := hes
  have _hTind := hTind
  have hbad : volume {t : I | ¬ t ∈ Set.Ioo (0 : I) 1} = 0 := by
    have hsub : {t : I | ¬ t ∈ Set.Ioo (0 : I) 1} ⊆ ({0, 1} : Set I) := by
      intro t ht
      simp only [Set.mem_Ioo, not_and_or] at ht
      rcases ht with ht0 | ht1
      · have htEq : t = 0 := le_antisymm (le_of_not_gt ht0) t.property.1
        simp [htEq]
      · have htEq : t = 1 := le_antisymm t.property.2 (le_of_not_gt ht1)
        simp [htEq]
    have hpair : volume ({0, 1} : Set I) = 0 := by
      apply le_antisymm
      · calc
          volume ({0, 1} : Set I) = volume (({0} : Set I) ∪ {1}) := by
            congr 1
          _ ≤ volume ({0} : Set I) + volume ({1} : Set I) := measure_union_le _ _
          _ = 0 := by simp
      · exact bot_le
    exact measure_mono_null hsub hpair
  have hTinterior : ∀ᵐ ω ∂P, T ω ∈ Set.Ioo (0 : I) 1 := by
    exact (hT.ae_iff (measurableSet_setOfPred.1 measurableSet_Ioo)).2
      (ae_iff.mpr hbad)
  filter_upwards [ae_regularPathBundle e he_meas he, hTinterior] with ω hpath hTω
  rcases hpath with ⟨hstrict, _, hdense, hpos, hend, _, _⟩
  exact infinite_qualifyingHeights_of_denseLocalMinima (f := e ω) (t := T ω)
    hTω hend hpos hdense hstrict

end LISPowerLaw.Proofs.LowerBoundCells

end
