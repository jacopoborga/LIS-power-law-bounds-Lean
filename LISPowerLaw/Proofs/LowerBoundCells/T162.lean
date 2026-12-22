module

public import Mathlib
public import LISPowerLaw.Proofs.FragmentCells.Core
public import LISPowerLaw.Proofs.ExcursionRegularity.Split
public import LISPowerLaw.Proofs.Regularity.RationalLocalMinima
public import LISPowerLaw.Proofs.Lemma22.GraphLIS
public import LISPowerLaw.Proofs.GateLemmas.InfrastructureW2
public import LISPowerLaw.Proofs.LowerBoundCells.Regularity

/-! First T162 decomposition step: regular sampled points, distinct coordinates, and the unique
strict minimum between each pair. -/

@[expose] public section

namespace LISPowerLaw.Proofs.LowerBoundCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- For two distinct coordinates of the iid sample, almost surely both are regular and they have
a unique strict interior minimum between them in either order. -/
theorem ae_samplePair_regular_uniqueMin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (p : I) (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ =>
      bernoulliMeasure Sign.plus Sign.minus p) P)
    (hV : HasLaw (fun ω i => V i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hVind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
      (fun ω i => V i ω) P)
    {i j : ℕ} (hij : i ≠ j) :
    ∀ᵐ ω ∂P,
      IsRegularPoint (e ω) (V i ω) ∧ IsRegularPoint (e ω) (V j ω) ∧
      V i ω ≠ V j ω ∧
      (V i ω < V j ω → ∃ m : I, V i ω < m ∧ m < V j ω ∧
        ∀ u : I, V i ω ≤ u → u ≤ V j ω → u ≠ m → e ω m < e ω u) ∧
      (V j ω < V i ω → ∃ m : I, V j ω < m ∧ m < V i ω ∧
        ∀ u : I, V j ω ≤ u → u ≤ V i ω → u ≠ m → e ω m < e ω u) := by
  have heC : Measurable e := Regularity.measurable_continuous_sample he_meas
  have hVindC : IndepFun (fun ω => (e ω, s ω)) (fun ω i => V i ω) P :=
    LawTransfer.indepFun_continuousState_of_raw e s V hVind
  have hR1 : ∀ᵐ ω ∂P, volume {t : I | ¬ IsRegularPoint (e ω) t} = 0 :=
    Regularity.ae_volume_not_isRegularPoint he_meas he
  have hprops : ∀ᵐ ω ∂P, Regularity.HasStrictDistinctInteriorLocalMinima (e ω) :=
    Regularity.ae_localMin_strict_distinct he_meas he
  have hR4 : ∀ᵐ ω ∂P, Lemma22.HasR4Minimum (e ω) :=
    Lemma22.ae_hasR4Minimum_of_ae_path_properties hR1 hprops
  have hregi := Lemma22.ae_sampled_point_regular e s V heC hs.aemeasurable
    hV hVindC hR1 i
  have hregj := Lemma22.ae_sampled_point_regular e s V heC hs.aemeasurable
    hV hVindC hR1 j
  have hneq := Lemma22.ae_iid_coordinates_ne V hV hij
  have hminij := Lemma22.ae_uniqueMin_iid_pair e s V heC hs.aemeasurable
    hV hVindC hR4 hij
  have hminji := Lemma22.ae_uniqueMin_iid_pair e s V heC hs.aemeasurable
    hV hVindC hR4 hij.symm
  filter_upwards [hregi, hregj, hneq, hminij, hminji] with ω hri hrj hne hmij hmji
  exact ⟨hri, hrj, hne, hmij, hmji⟩

/-- Disjoint hitting cells on either side of a strict interval minimum force both hitting
heights to reach at least the minimum's height. -/
theorem taggedHittingTime_ge_uniqueMinimum_of_disjoint
    (f : C(I, ℝ)) {x y m : I} (hxy : x < y)
    (_hxm : x < m) (_hmy : m < y)
    (hmin : ∀ u : I, x ≤ u → u ≤ y → u ≠ m → f m < f u)
    (εx εy : Set.Ioi (0 : ℝ))
    (hx : x ∈ taggedCell f x (taggedHittingTime f x εx))
    (hy : y ∈ taggedCell f y (taggedHittingTime f y εy))
    (hdisj : Disjoint (taggedCell f x (taggedHittingTime f x εx))
      (taggedCell f y (taggedHittingTime f y εy))) :
    f m ≤ taggedHittingTime f x εx ∧ f m ≤ taggedHittingTime f y εy := by
  have hxInterior : x ∈ Set.Ioo (0 : I) 1 :=
    (connectedComponentIn_subset _ _ hx).1
  have hyInterior : y ∈ Set.Ioo (0 : I) 1 :=
    (connectedComponentIn_subset _ _ hy).1
  have hsegment (b : ℝ) (hbm : b < f m) :
      Set.uIcc x y ⊆ excursionFragment f b := by
    intro u hu
    have huu : u ∈ Set.Icc x y := by
      simpa only [Set.uIcc_of_le hxy.le] using hu
    have huInterior : u ∈ Set.Ioo (0 : I) 1 := by
      constructor
      · exact lt_of_lt_of_le hxInterior.1 huu.1
      · exact lt_of_le_of_lt huu.2 hyInterior.2
    have hvalue : f m ≤ f u := by
      by_cases hum : u = m
      · subst u
        exact le_rfl
      · exact (hmin u huu.1 huu.2 hum).le
    exact ⟨huInterior, lt_of_lt_of_le hbm hvalue⟩
  constructor
  · by_contra hnot
    have hlt : taggedHittingTime f x εx < f m := lt_of_not_ge hnot
    have hyx : y ∈ taggedCell f x (taggedHittingTime f x εx) :=
      (FragmentCells.mem_taggedCell_iff f x y _).2
        (hsegment _ hlt)
    exact (Set.disjoint_left.mp hdisj) hyx hy
  · by_contra hnot
    have hlt : taggedHittingTime f y εy < f m := lt_of_not_ge hnot
    have hxy' : x ∈ taggedCell f y (taggedHittingTime f y εy) := by
      apply (FragmentCells.mem_taggedCell_iff f y x _).2
      simpa only [Set.uIcc_comm] using hsegment _ hlt
    exact (Set.disjoint_left.mp hdisj) hx hxy'

/-- A surviving tagged hitting height cannot lie above a minus branching height at which the
tagged fragment is the smaller child. -/
theorem not_survive_minusBranchingHeight
    (f : C(I, ℝ)) (s : ℕ → Sign) (t : I) (ε : Set.Ioi (0 : ℝ)) (h : ℝ)
    (hbranch : h ∈ branchingHeights f s Sign.minus)
    (hsmall : taggedFragmentLength f t h <
      taggedFragmentLengthLeft f t h - taggedFragmentLength f t h)
    (hhit : h ≤ taggedHittingTime f t ε)
    (hsurvive : (taggedHittingTime f t ε : EReal) < taggedKillingHeight f s t) :
    False := by
  have hkill : taggedKillingHeight f s t ≤ (h : EReal) := by
    unfold taggedKillingHeight
    exact iInf₂_le h ⟨hbranch, hsmall⟩
  have hhit' : (h : EReal) ≤ (taggedHittingTime f t ε : EReal) := by
    exact_mod_cast hhit
  exact (not_lt_of_ge (hkill.trans hhit')) hsurvive

/-- The no-equal-split regularity input makes the two geometric durations at an interior local
minimum strictly ordered. This is the geometric dichotomy used to identify the smaller child. -/
theorem noEqualSplit_asymmetricDurations
    (f : C(I, ℝ)) (hno : ExcursionRegularity.HasNoEqualSplit f)
    {m : I} (hm₀ : 0 < (m : ℝ)) (hm₁ : (m : ℝ) < 1)
    (hmin : IsLocalMin (fun t : I => f t) m) :
    (m : ℝ) - (ExcursionRegularity.excursionLeftBoundary f m : ℝ) <
        (ExcursionRegularity.excursionRightBoundary f m : ℝ) - (m : ℝ) ∨
      (ExcursionRegularity.excursionRightBoundary f m : ℝ) - (m : ℝ) <
        (m : ℝ) - (ExcursionRegularity.excursionLeftBoundary f m : ℝ) := by
  exact lt_or_gt_of_ne (hno m hm₀ hm₁ hmin)

/-- At an interior local minimum whose level is above both endpoint values, the parent split cell
is the open interval between the neighboring strict sublevel boundaries. -/
theorem splitCell_eq_Ioo_excursionBoundaries
    (f : C(I, ℝ)) {m : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : I,
      |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x)
    (h0 : f 0 < f m) (h1 : f 1 < f m) :
    splitCell f m hm = Set.Ioo (ExcursionRegularity.excursionLeftBoundary f m)
      (ExcursionRegularity.excursionRightBoundary f m) := by
  let g := ExcursionRegularity.excursionLeftBoundary f m
  let r := ExcursionRegularity.excursionRightBoundary f m
  have hleftNonempty : ({t : I | t ≤ m ∧ f t < f m}).Nonempty :=
    ⟨0, ⟨le_of_lt hm.1.1, by simpa using h0⟩⟩
  have hrightNonempty : ({t : I | m ≤ t ∧ f t < f m}).Nonempty :=
    ⟨1, ⟨le_of_lt hm.1.2, by simpa using h1⟩⟩
  have hmin : IsLocalMin (fun t : I => f t) m := by
    change ∀ᶠ t : I in 𝓝 m, f m ≤ f t
    obtain ⟨ε, hε, hloc⟩ := hm.2
    filter_upwards [Metric.ball_mem_nhds m hε] with t ht
    have ht' : dist t m < ε := Metric.mem_ball.mp ht
    have hdist : dist (t : I) m = dist (t : ℝ) (m : ℝ) := rfl
    rw [hdist, Real.dist_eq] at ht'
    exact hloc t ht'
  have hgm : (g : ℝ) < (m : ℝ) :=
    ExcursionRegularity.excursionLeftBoundary_lt_of_localMin f m hleftNonempty hmin
  have hmr : (m : ℝ) < (r : ℝ) :=
    ExcursionRegularity.m_lt_excursionRightBoundary_of_localMin f m hrightNonempty hmin
  have hgf : f g = f m :=
    ExcursionRegularity.excursionLeftBoundary_value_eq f m hleftNonempty hgm
  have hrf : f r = f m :=
    ExcursionRegularity.excursionRightBoundary_value_eq f m hrightNonempty hmr
  have hg_ne_zero : g ≠ 0 := by
    intro hg
    have hEq : f 0 = f m := by simpa [hg] using hgf
    linarith
  have hr_ne_one : r ≠ 1 := by
    intro hr
    have hEq : f 1 = f m := by simpa [hr] using hrf
    linarith
  have h0gR : (0 : ℝ) < (g : ℝ) := by
    by_contra h
    have hEq : (g : ℝ) = 0 := le_antisymm (le_of_not_gt h) g.property.1
    exact hg_ne_zero (Subtype.ext hEq)
  have hr1R : (r : ℝ) < 1 := by
    by_contra h
    have hEq : (r : ℝ) = 1 := le_antisymm r.property.2 (le_of_not_gt h)
    exact hr_ne_one (Subtype.ext hEq)
  have h0g : (0 : I) < g := by exact_mod_cast h0gR
  have hr1 : r < (1 : I) := by exact_mod_cast hr1R
  have hleftBounded : BddAbove {t : I | t ≤ m ∧ f t < f m} :=
    ⟨m, fun _ ht => ht.1⟩
  have hrightBounded : BddBelow {t : I | m ≤ t ∧ f t < f m} :=
    ⟨m, fun _ ht => ht.1⟩
  let S : Set I := ⋂ l ∈ Set.Iio (f m), taggedCell f m l
  have hS_lower (x : I) (hx : x ∈ S) {z : I} (hz : z ∈ Set.uIcc m x) :
      f m ≤ f z := by
    by_contra hnot
    have hzf : f z < f m := lt_of_not_ge hnot
    let l : ℝ := (f z + f m) / 2
    have hl : l < f m := by dsimp [l]; linarith
    have hcell : x ∈ taggedCell f m l := Set.mem_iInter₂.1 hx l hl
    have hfrag := (FragmentCells.mem_taggedCell_iff f m x l).mp hcell
    have hfl : l < f z := (hfrag hz).2
    have hlf : f z < l := by dsimp [l]; linarith
    exact (lt_asymm hfl) hlf
  have hS_subset : S ⊆ Set.Icc g r := by
    intro x hx
    constructor
    · by_contra hnot
      have hxg : x < g := lt_of_not_ge hnot
      obtain ⟨z, hz, hxz⟩ := exists_lt_of_lt_csSup hleftNonempty hxg
      have hxm : x < m := lt_trans hxg hgm
      have hzIcc : z ∈ Set.Icc x m := ⟨hxz.le, hz.1⟩
      have hzseg : z ∈ Set.uIcc m x := by
        have hz' : z ∈ Set.uIcc x m := by
          simpa only [Set.uIcc_of_le hxm.le] using hzIcc
        simpa only [Set.uIcc_comm] using hz'
      have hfmz := hS_lower x hx hzseg
      exact (not_lt_of_ge hfmz) hz.2
    · by_contra hnot
      have hxr : r < x := lt_of_not_ge hnot
      obtain ⟨z, hz, hzx⟩ := exists_lt_of_csInf_lt hrightNonempty hxr
      have hmx : m < x := lt_trans hmr hxr
      have hzIcc : z ∈ Set.Icc m x := ⟨hz.1, hzx.le⟩
      have hzseg : z ∈ Set.uIcc m x := by
        simpa only [Set.uIcc_of_le hmx.le] using hzIcc
      have hfmz := hS_lower x hx hzseg
      exact (not_lt_of_ge hfmz) hz.2
  have hIoo_subset_S : Set.Ioo g r ⊆ S := by
    intro x hx
    have hfxInterior (z : I) (hz : z ∈ Set.uIcc m x) : z ∈ Set.Ioo (0 : I) 1 := by
      rcases le_total x m with hxm | hmx
      · have hzIcc : z ∈ Set.Icc x m := by
          have hz' : z ∈ Set.uIcc x m := by
            simpa only [Set.uIcc_comm] using hz
          simpa only [Set.uIcc_of_le hxm] using hz'
        have h0g' : (0 : I) ≤ g := le_of_lt h0g
        exact ⟨lt_of_lt_of_le (lt_of_le_of_lt h0g' hx.1) hzIcc.1,
          lt_of_le_of_lt hzIcc.2 hm.1.2⟩
      · have hzIcc : z ∈ Set.Icc m x := by
          simpa only [Set.uIcc_of_le hmx] using hz
        have hr1' : r ≤ (1 : I) := le_of_lt hr1
        exact ⟨lt_of_lt_of_le hm.1.1 hzIcc.1,
          lt_of_le_of_lt hzIcc.2 (lt_of_lt_of_le hx.2 hr1')⟩
    have hge (z : I) (hz : z ∈ Set.uIcc m x) : f m ≤ f z := by
      by_cases hzm : z = m
      · simp [hzm]
      · rcases lt_or_gt_of_ne hzm with hzm | hmz
        · rcases le_total x m with hxm | hmx
          · have hzIcc : z ∈ Set.Icc x m := by
              have hz' : z ∈ Set.uIcc x m := by
                simpa only [Set.uIcc_comm] using hz
              simpa only [Set.uIcc_of_le hxm] using hz'
            by_contra hnot
            have hzlow : f z < f m := lt_of_not_ge hnot
            have hzA : z ∈ {t : I | t ≤ m ∧ f t < f m} := ⟨hzIcc.2, hzlow⟩
            have hzg : z ≤ g := le_csSup hleftBounded hzA
            exact (not_le_of_gt (lt_of_lt_of_le hx.1 hzIcc.1)) hzg
          · have hzIcc : z ∈ Set.Icc m x := by
              simpa only [Set.uIcc_of_le hmx] using hz
            exact False.elim ((not_lt_of_ge hzIcc.1) hzm)
        · rcases le_total m x with hmx | hxm
          · have hzIcc : z ∈ Set.Icc m x := by
              simpa only [Set.uIcc_of_le hmx] using hz
            by_contra hnot
            have hzlow : f z < f m := lt_of_not_ge hnot
            have hzA : z ∈ {t : I | m ≤ t ∧ f t < f m} := ⟨hzIcc.1, hzlow⟩
            have hrz : r ≤ z := csInf_le hrightBounded hzA
            exact (not_le_of_gt (lt_of_le_of_lt hzIcc.2 hx.2)) hrz
          · have hzIcc : z ∈ Set.Icc x m := by
              have hz' : z ∈ Set.uIcc x m := by
                simpa only [Set.uIcc_comm] using hz
              simpa only [Set.uIcc_of_le hxm] using hz'
            exact False.elim ((not_lt_of_ge hzIcc.2) hmz)
    have hxcell (l : ℝ) (hl : l ∈ Set.Iio (f m)) :
        x ∈ taggedCell f m l := by
      apply (FragmentCells.mem_taggedCell_iff f m x l).mpr
      intro z hz
      have hzint := hfxInterior z hz
      have hzl : l < f z := lt_of_lt_of_le hl (hge z hz)
      exact ⟨hzint, hzl⟩
    exact Set.mem_iInter₂.2 hxcell
  have hIccInterior : interior (Set.Icc g r) = Set.Ioo g r := by
    rw [show Set.Icc g r = Set.Ici g ∩ Set.Iic r by
      ext z
      simp only [Set.mem_Icc, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iic]]
    rw [interior_inter]
    rw [interior_Ici' (a := g) ⟨0, h0g⟩]
    rw [interior_Iic' (a := r) ⟨1, hr1⟩]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio, Set.mem_Ioo]
  change interior S = Set.Ioo g r
  apply Set.Subset.antisymm
  · calc
      interior S ⊆ interior (Set.Icc g r) := interior_mono hS_subset
      _ = Set.Ioo g r := hIccInterior
  · intro x hx
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) hIoo_subset_S)

/-- On the left child of a split, the tagged fragment and its sibling have lengths equal to the
left and right excursion durations. -/
theorem taggedFragmentLength_leftSplit
    (f : C(I, ℝ)) {m t : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : I,
      |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x)
    (h0 : f 0 < f m) (h1 : f 1 < f m)
    (hprops : Regularity.HasStrictDistinctInteriorLocalMinima f)
    (ht : t ∈ splitCell f m hm) (htm : t < m) :
    taggedFragmentLength f t (f m) =
        (m : ℝ) - (ExcursionRegularity.excursionLeftBoundary f m : ℝ) ∧
      taggedFragmentLengthLeft f t (f m) - taggedFragmentLength f t (f m) =
        (ExcursionRegularity.excursionRightBoundary f m : ℝ) - (m : ℝ) := by
  let g := ExcursionRegularity.excursionLeftBoundary f m
  let r := ExcursionRegularity.excursionRightBoundary f m
  have hsplit := splitCell_eq_Ioo_excursionBoundaries f hm h0 h1
  have hgm : (g : ℝ) < (m : ℝ) := by
    exact ExcursionRegularity.excursionLeftBoundary_lt_of_localMin f m
      (by exact ⟨0, ⟨le_of_lt hm.1.1, by simpa using h0⟩⟩)
      (by
        change ∀ᶠ u : I in 𝓝 m, f m ≤ f u
        obtain ⟨ε, hε, hloc⟩ := hm.2
        filter_upwards [Metric.ball_mem_nhds m hε] with u hu
        have hu' : dist u m < ε := Metric.mem_ball.mp hu
        have hdist : dist (u : I) m = dist (u : ℝ) (m : ℝ) := rfl
        rw [hdist, Real.dist_eq] at hu'
        exact hloc u hu')
  have hmr : (m : ℝ) < (r : ℝ) := by
    exact ExcursionRegularity.m_lt_excursionRightBoundary_of_localMin f m
      (by exact ⟨1, ⟨le_of_lt hm.1.2, by simpa using h1⟩⟩)
      (by
        change ∀ᶠ u : I in 𝓝 m, f m ≤ f u
        obtain ⟨ε, hε, hloc⟩ := hm.2
        filter_upwards [Metric.ball_mem_nhds m hε] with u hu
        have hu' : dist u m < ε := Metric.mem_ball.mp hu
        have hdist : dist (u : I) m = dist (u : ℝ) (m : ℝ) := rfl
        rw [hdist, Real.dist_eq] at hu'
        exact hloc u hu')
  have hcell := FragmentCells.taggedCell_eq_splitCell_inter_Iio hm hprops ht htm
  have hcellSet : splitCell f m hm ∩ Set.Iio m = Set.Ioo g m := by
    rw [hsplit]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
    constructor
    · rintro ⟨⟨hgz, hzr⟩, hzm⟩
      exact ⟨hgz, hzm⟩
    · rintro ⟨hgz, hzm⟩
      exact ⟨⟨hgz, lt_trans hzm hmr⟩, hzm⟩
  have hlen : taggedFragmentLength f t (f m) = (m : ℝ) - (g : ℝ) := by
    simp [taggedFragmentLength, hcell, hcellSet, unitInterval.volume_Ioo,
      ENNReal.toReal_ofReal, sub_nonneg.mpr hgm.le]
  have hleft : taggedFragmentLengthLeft f t (f m) = (r : ℝ) - (g : ℝ) := by
    have hgr : (g : ℝ) ≤ (r : ℝ) := le_of_lt (lt_trans hgm hmr)
    rw [FragmentCells.taggedFragmentLengthLeft_of_mem_splitCell hm ht, hsplit,
      unitInterval.volume_Ioo]
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr hgr)
  exact ⟨hlen, by rw [hleft, hlen]; linarith⟩

/-- On the right child of a split, the tagged fragment and its sibling have lengths equal to the
right and left excursion durations. -/
theorem taggedFragmentLength_rightSplit
    (f : C(I, ℝ)) {m t : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : I,
      |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x)
    (h0 : f 0 < f m) (h1 : f 1 < f m)
    (hprops : Regularity.HasStrictDistinctInteriorLocalMinima f)
    (ht : t ∈ splitCell f m hm) (hmt : m < t) :
    taggedFragmentLength f t (f m) =
        (ExcursionRegularity.excursionRightBoundary f m : ℝ) - (m : ℝ) ∧
      taggedFragmentLengthLeft f t (f m) - taggedFragmentLength f t (f m) =
        (m : ℝ) - (ExcursionRegularity.excursionLeftBoundary f m : ℝ) := by
  let g := ExcursionRegularity.excursionLeftBoundary f m
  let r := ExcursionRegularity.excursionRightBoundary f m
  have hsplit := splitCell_eq_Ioo_excursionBoundaries f hm h0 h1
  have hgm : (g : ℝ) < (m : ℝ) := by
    exact ExcursionRegularity.excursionLeftBoundary_lt_of_localMin f m
      (by exact ⟨0, ⟨le_of_lt hm.1.1, by simpa using h0⟩⟩)
      (by
        change ∀ᶠ u : I in 𝓝 m, f m ≤ f u
        obtain ⟨ε, hε, hloc⟩ := hm.2
        filter_upwards [Metric.ball_mem_nhds m hε] with u hu
        have hu' : dist u m < ε := Metric.mem_ball.mp hu
        have hdist : dist (u : I) m = dist (u : ℝ) (m : ℝ) := rfl
        rw [hdist, Real.dist_eq] at hu'
        exact hloc u hu')
  have hmr : (m : ℝ) < (r : ℝ) := by
    exact ExcursionRegularity.m_lt_excursionRightBoundary_of_localMin f m
      (by exact ⟨1, ⟨le_of_lt hm.1.2, by simpa using h1⟩⟩)
      (by
        change ∀ᶠ u : I in 𝓝 m, f m ≤ f u
        obtain ⟨ε, hε, hloc⟩ := hm.2
        filter_upwards [Metric.ball_mem_nhds m hε] with u hu
        have hu' : dist u m < ε := Metric.mem_ball.mp hu
        have hdist : dist (u : I) m = dist (u : ℝ) (m : ℝ) := rfl
        rw [hdist, Real.dist_eq] at hu'
        exact hloc u hu')
  have hcell := FragmentCells.taggedCell_eq_splitCell_inter_Ioi hm hprops ht hmt
  have hcellSet : splitCell f m hm ∩ Set.Ioi m = Set.Ioo m r := by
    rw [hsplit]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨⟨hgz, hzr⟩, hmz⟩
      exact ⟨hmz, hzr⟩
    · rintro ⟨hmz, hzr⟩
      exact ⟨⟨lt_trans hgm hmz, hzr⟩, hmz⟩
  have hlen : taggedFragmentLength f t (f m) = (r : ℝ) - (m : ℝ) := by
    simp [taggedFragmentLength, hcell, hcellSet, unitInterval.volume_Ioo,
      ENNReal.toReal_ofReal, sub_nonneg.mpr hmr.le]
  have hleft : taggedFragmentLengthLeft f t (f m) = (r : ℝ) - (g : ℝ) := by
    have hgr : (g : ℝ) ≤ (r : ℝ) := le_of_lt (lt_trans hgm hmr)
    rw [FragmentCells.taggedFragmentLengthLeft_of_mem_splitCell hm ht, hsplit,
      unitInterval.volume_Ioo]
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr hgr)
  exact ⟨hlen, by rw [hleft, hlen]; linarith⟩

/-- For two points on opposite sides of a strict split, unequal excursion durations make one
tagged fragment strictly smaller than its sibling. -/
theorem exists_smaller_taggedSide_of_noEqualSplit
    (f : C(I, ℝ)) (hno : ExcursionRegularity.HasNoEqualSplit f)
    {m x y : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ z : I,
      |(z : ℝ) - (m : ℝ)| < ε → f m ≤ f z)
    (h0 : f 0 < f m) (h1 : f 1 < f m)
    (hprops : Regularity.HasStrictDistinctInteriorLocalMinima f)
    (hmin : IsLocalMin (fun t : I => f t) m)
    (hxsplit : x ∈ splitCell f m hm) (hysplit : y ∈ splitCell f m hm)
    (hxm : x < m) (hmy : m < y) :
    taggedFragmentLength f x (f m) <
        taggedFragmentLengthLeft f x (f m) - taggedFragmentLength f x (f m) ∨
      taggedFragmentLength f y (f m) <
        taggedFragmentLengthLeft f y (f m) - taggedFragmentLength f y (f m) := by
  have hunequal := noEqualSplit_asymmetricDurations f hno hm.1.1 hm.1.2 hmin
  have hleft := taggedFragmentLength_leftSplit f hm h0 h1 hprops hxsplit hxm
  have hright := taggedFragmentLength_rightSplit f hm h0 h1 hprops hysplit hmy
  rcases hunequal with hleftShort | hrightShort
  · apply Or.inl
    rw [hleft.1]
    linarith [hleft.2, hleftShort]
  · apply Or.inr
    rw [hright.1]
    linarith [hright.2, hrightShort]

/-- If a path has a unique strict minimum between two interior points, both endpoints belong to
the parent split cell at that minimum. -/
theorem uniqueMin_endpoints_mem_splitCell
    (f : C(I, ℝ)) {x m y : I} (hm : m ∈ Set.Ioo (0 : I) 1 ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ z : I,
        |(z : ℝ) - (m : ℝ)| < ε → f m ≤ f z)
    (hxInterior : x ∈ Set.Ioo (0 : I) 1) (hyInterior : y ∈ Set.Ioo (0 : I) 1)
    (hxm : x < m) (hmy : m < y)
    (hmin : ∀ z : I, x ≤ z → z ≤ y → z ≠ m → f m < f z) :
    x ∈ splitCell f m hm ∧ y ∈ splitCell f m hm := by
  let S : Set I := ⋂ l ∈ Set.Iio (f m), taggedCell f m l
  have hxS : x ∈ S := by
    apply Set.mem_iInter₂.2
    intro l hl
    apply (FragmentCells.mem_taggedCell_iff f m x l).mpr
    intro z hz
    have hzIcc : z ∈ Set.Icc x m := by
      have hz' : z ∈ Set.uIcc x m := by
        simpa only [Set.uIcc_comm] using hz
      simpa only [Set.uIcc_of_le hxm.le] using hz'
    have hzInterior : z ∈ Set.Ioo (0 : I) 1 := by
      exact ⟨lt_of_lt_of_le hxInterior.1 hzIcc.1,
        lt_of_le_of_lt hzIcc.2 hm.1.2⟩
    have hge : f m ≤ f z := by
      by_cases hzm : z = m
      · simp [hzm]
      · exact (hmin z hzIcc.1 (hzIcc.2.trans hmy.le) hzm).le
    exact ⟨hzInterior, lt_of_lt_of_le hl hge⟩
  have hyS : y ∈ S := by
    apply Set.mem_iInter₂.2
    intro l hl
    apply (FragmentCells.mem_taggedCell_iff f m y l).mpr
    intro z hz
    have hzIcc : z ∈ Set.Icc m y := by
      simpa only [Set.uIcc_of_le hmy.le] using hz
    have hzInterior : z ∈ Set.Ioo (0 : I) 1 := by
      exact ⟨lt_of_lt_of_le hm.1.1 hzIcc.1,
        lt_of_le_of_lt hzIcc.2 hyInterior.2⟩
    have hge : f m ≤ f z := by
      by_cases hzm : z = m
      · simp [hzm]
      · exact (hmin z (hxm.le.trans hzIcc.1) hzIcc.2 hzm).le
    exact ⟨hzInterior, lt_of_lt_of_le hl hge⟩
  have hxy : x ≤ y := hxm.le.trans hmy.le
  have hfx : f m < f x := hmin x le_rfl hxy (ne_of_lt hxm)
  have hfy : f m < f y := hmin y hxy le_rfl (ne_of_gt hmy)
  let lx : ℝ := (f m + f x) / 2
  let ly : ℝ := (f m + f y) / 2
  have hxl : f m ≤ lx ∧ lx < f x := by dsimp [lx]; constructor <;> linarith
  have hyl : f m ≤ ly ∧ ly < f y := by dsimp [ly]; constructor <;> linarith
  have hxOwn : x ∈ taggedCell f x lx := by
    change x ∈ connectedComponentIn (excursionFragment f lx) x
    exact mem_connectedComponentIn ⟨hxInterior, hxl.2⟩
  have hyOwn : y ∈ taggedCell f y ly := by
    change y ∈ connectedComponentIn (excursionFragment f ly) y
    exact mem_connectedComponentIn ⟨hyInterior, hyl.2⟩
  have hxsubset := FragmentCells.taggedCell_subset_splitCell hm hxS hxl.1
  have hysubset := FragmentCells.taggedCell_subset_splitCell hm hyS hyl.1
  exact ⟨hxsubset hxOwn, hysubset hyOwn⟩

/-- The pointwise selection rule: two disjoint surviving hitting cells cannot be separated by a
minus minimum, so their intervening minimum carries the plus sign. -/
theorem excPrec_of_disjoint_survivingHittingCells
    (f : C(I, ℝ)) (s : ℕ → Sign) {x y m : I} (ε : Set.Ioi (0 : ℝ))
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z : I,
      |(z : ℝ) - (m : ℝ)| < δ → f m ≤ f z)
    (hxInterior : x ∈ Set.Ioo (0 : I) 1) (hyInterior : y ∈ Set.Ioo (0 : I) 1)
    (hxm : x < m) (hmy : m < y)
    (hmin : ∀ z : I, x ≤ z → z ≤ y → z ≠ m → f m < f z)
    (hprops : Regularity.HasStrictDistinctInteriorLocalMinima f)
    (hno : ExcursionRegularity.HasNoEqualSplit f)
    (h0 : f 0 < f m) (h1 : f 1 < f m)
    (hxSurvive : (taggedHittingTime f x ε : EReal) < taggedKillingHeight f s x)
    (hySurvive : (taggedHittingTime f y ε : EReal) < taggedKillingHeight f s y)
    (hdisj : Disjoint (taggedCell f x (taggedHittingTime f x ε))
      (taggedCell f y (taggedHittingTime f y ε)))
    (hxCell : x ∈ taggedCell f x (taggedHittingTime f x ε))
    (hyCell : y ∈ taggedCell f y (taggedHittingTime f y ε)) :
    ExcPrec (f : I → ℝ) s x y := by
  have hxy : x < y := hxm.trans hmy
  have hminPt : Setup.W3Perm.IsMinPt (f : I → ℝ) x y m := ⟨hxm, hmy, hmin⟩
  obtain ⟨sg, hsg⟩ := Setup.W3Perm.exists_minSign (f : I → ℝ) s hminPt
  cases sg with
  | plus =>
      exact Or.inl ((Setup.W3Perm.minBetween_iff hminPt _).2 hsg)
  | minus =>
      have hbranch : f m ∈ branchingHeights (f : I → ℝ) s Sign.minus :=
        ⟨m, hm.1, hsg, rfl⟩
      have htimes := taggedHittingTime_ge_uniqueMinimum_of_disjoint f hxy hxm hmy hmin
        ε ε hxCell hyCell hdisj
      have hsplit := uniqueMin_endpoints_mem_splitCell f hm hxInterior hyInterior
        hxm hmy hmin
      have hsmall := exists_smaller_taggedSide_of_noEqualSplit f hno hm h0 h1 hprops
        (by
          change ∀ᶠ z : I in 𝓝 m, f m ≤ f z
          obtain ⟨δ, hδ, hloc⟩ := hm.2
          filter_upwards [Metric.ball_mem_nhds m hδ] with z hz
          have hz' : dist z m < δ := Metric.mem_ball.mp hz
          have hdist : dist (z : I) m = dist (z : ℝ) (m : ℝ) := rfl
          rw [hdist, Real.dist_eq] at hz'
          exact hloc z hz')
        hsplit.1 hsplit.2 hxm hmy
      rcases hsmall with hsmallX | hsmallY
      · exact (not_survive_minusBranchingHeight f s x ε (f m) hbranch hsmallX
          htimes.1 hxSurvive).elim
      · exact (not_survive_minusBranchingHeight f s y ε (f m) hbranch hsmallY
          htimes.2 hySurvive).elim

/-- A strict minimum separated from the endpoints of an interval is an interior local minimum,
with the explicit neighborhood data used by `splitCell`. -/
theorem localMinPackage_of_strictUniqueMinBetween
    (f : C(I, ℝ)) {x m y : I}
    (hxInterior : x ∈ Set.Ioo (0 : I) 1) (hyInterior : y ∈ Set.Ioo (0 : I) 1)
    (hxm : x < m) (hmy : m < y)
    (hmin : ∀ z : I, x ≤ z → z ≤ y → z ≠ m → f m < f z) :
    m ∈ Set.Ioo (0 : I) 1 ∧ IsLocalMin (fun z : I => f z) m ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ z : I,
        |(z : ℝ) - (m : ℝ)| < δ → f m ≤ f z := by
  have hxmy : x ≤ y := hxm.le.trans hmy.le
  have hxR : (x : ℝ) < (m : ℝ) := by exact_mod_cast hxm
  have hmR : (m : ℝ) < (y : ℝ) := by exact_mod_cast hmy
  have hdistL : 0 < (m : ℝ) - (x : ℝ) := sub_pos.mpr hxR
  have hdistR : 0 < (y : ℝ) - (m : ℝ) := sub_pos.mpr hmR
  let δ : ℝ := min ((m : ℝ) - (x : ℝ)) ((y : ℝ) - (m : ℝ)) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hnear (z : I) (hz : |(z : ℝ) - (m : ℝ)| < δ) : x < z ∧ z < y := by
    have hδL : δ ≤ (m : ℝ) - (x : ℝ) := by
      dsimp [δ]
      linarith [min_le_left ((m : ℝ) - (x : ℝ)) ((y : ℝ) - (m : ℝ))]
    have hδR : δ ≤ (y : ℝ) - (m : ℝ) := by
      dsimp [δ]
      linarith [min_le_right ((m : ℝ) - (x : ℝ)) ((y : ℝ) - (m : ℝ))]
    have hz' := abs_lt.mp hz
    constructor
    · exact_mod_cast (show (x : ℝ) < (z : ℝ) by linarith)
    · exact_mod_cast (show (z : ℝ) < (y : ℝ) by linarith)
  have hlocalData : ∀ z : I, |(z : ℝ) - (m : ℝ)| < δ → f m ≤ f z := by
    intro z hz
    have hxy := hnear z hz
    by_cases hzm : z = m
    · simp [hzm]
    · exact (hmin z hxy.1.le hxy.2.le hzm).le
  have hmInterior : m ∈ Set.Ioo (0 : I) 1 :=
    ⟨lt_trans hxInterior.1 hxm, lt_trans hmy hyInterior.2⟩
  have hlocal : IsLocalMin (fun z : I => f z) m := by
    change ∀ᶠ z : I in 𝓝 m, f m ≤ f z
    filter_upwards [Metric.ball_mem_nhds m hδ] with z hz
    have hz' : dist z m < δ := Metric.mem_ball.mp hz
    have hdist : dist (z : I) m = dist (z : ℝ) (m : ℝ) := rfl
    rw [hdist, Real.dist_eq] at hz'
    exact hlocalData z hz'
  exact ⟨hmInterior, hlocal, ⟨δ, hδ, hlocalData⟩⟩

/-- A regular point lies in the interior of the unit interval. -/
theorem IsRegularPoint.mem_Ioo {f : I → ℝ} {t : I} (ht : IsRegularPoint f t) :
    t ∈ Set.Ioo (0 : I) 1 := by
  obtain ⟨⟨t₁, _, ht₁, _⟩, ⟨t₂, ht₂, _, _⟩⟩ := ht 1 (by norm_num)
  exact ⟨lt_of_le_of_lt t₁.property.1 ht₁, lt_of_lt_of_le ht₂ t₂.property.2⟩

/-- Gate T162, verbatim: two disjoint surviving hitting cells appear in excursion order. -/
theorem clm1_selection_rule (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hV : HasLaw (fun ω i => V i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hVind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
      (fun ω i => V i ω) P) :
    ∀ (ε : Set.Ioi (0 : ℝ)) (i j : ℕ), ∀ᵐ ω ∂P,
      ((taggedHittingTime (e ω) (V i ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (V i ω)) →
      ((taggedHittingTime (e ω) (V j ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (V j ω)) →
      Disjoint (taggedCell (e ω) (V i ω) (taggedHittingTime (e ω) (V i ω) ε))
        (taggedCell (e ω) (V j ω) (taggedHittingTime (e ω) (V j ω) ε)) →
      V i ω < V j ω → ExcPrec (e ω) (s ω) (V i ω) (V j ω) := by
  have _hp : 0 < (p : ℝ) ∧ (p : ℝ) < 1 := ⟨hp0, hp1⟩
  have _hmarks := hes
  intro ε i j
  by_cases hij : i ≠ j
  · have haePair := ae_samplePair_regular_uniqueMin p e s V he_meas he hs hV hVind hij
    have haeReg := ae_regularPathBundle e he_meas he
    filter_upwards [haePair, haeReg] with ω hpair hreg
    intro hiSurvive hjSurvive hdisj horder
    rcases hpair with ⟨hregI, hregJ, _hne, hminIJ, _hminJI⟩
    obtain ⟨m, hxm, hmy, hmin⟩ := hminIJ horder
    have hxInterior := IsRegularPoint.mem_Ioo hregI
    have hyInterior := IsRegularPoint.mem_Ioo hregJ
    obtain ⟨hmInterior, hminLocal, hmData⟩ :=
      localMinPackage_of_strictUniqueMinBetween (e ω) hxInterior hyInterior hxm hmy hmin
    let hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z : I,
        |(z : ℝ) - (m : ℝ)| < δ → e ω m ≤ e ω z := ⟨hmInterior, hmData⟩
    rcases hreg with ⟨hprops, hno, _hdense, hpos, hzero, hend, _hlevel⟩
    have h0 : e ω 0 < e ω m := by rw [hzero]; exact hpos m hmInterior.1 hmInterior.2
    have h1 : e ω 1 < e ω m := by rw [hend]; exact hpos m hmInterior.1 hmInterior.2
    have hhitI := FragmentCells.taggedHittingTime_lt_of_isRegularPoint hregI
      (hpos (V i ω) hxInterior.1 hxInterior.2) ε
    have hhitJ := FragmentCells.taggedHittingTime_lt_of_isRegularPoint hregJ
      (hpos (V j ω) hyInterior.1 hyInterior.2) ε
    exact excPrec_of_disjoint_survivingHittingCells (e ω) (s ω) ε hm hxInterior hyInterior
      hxm hmy hmin hprops hno h0 h1 hiSurvive hjSurvive hdisj hhitI.2 hhitJ.2
  · have hijEq : i = j := by
      by_contra hne
      exact hij hne
    subst j
    filter_upwards [] with ω
    intro _hiSurvive _hjSurvive _hdisj horder
    exact False.elim ((lt_irrefl (V i ω)) horder)

end LISPowerLaw.Proofs.LowerBoundCells

end
