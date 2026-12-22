module

public import LISPowerLaw.Proofs.FragmentCells.Core
public import LISPowerLaw.Proofs.LowerBoundCells.Regularity
public import LISPowerLaw.Proofs.ExcursionRegularity.LevelSets
public import LISPowerLaw.Frozen.D111_positiveSplitHeight
public import LISPowerLaw.Frozen.D112_positiveSplitTagPiece
public import LISPowerLaw.Frozen.D113_positiveSplitSiblingPiece

/-! Pathwise decomposition for the positive split pieces at T172. -/

@[expose] public section

namespace LISPowerLaw.Proofs.LowerBoundCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.FragmentCells
open scoped unitInterval ENNReal NNReal

/-- A uniformly separated subset of the compact unit interval is finite. This is the elementary
finite-cover argument needed to bound the number of jumps of a fixed size. -/
theorem finite_separated_subset_unitInterval {δ : ℝ} (hδ : 0 < δ) {S : Set ℝ}
    (hS : S ⊆ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) : S.Finite := by
  let ε : ℝ≥0 := ⟨δ / 3, by positivity⟩
  obtain ⟨N, hNsub, hNfinite, hcover⟩ :=
    Metric.exists_finite_isCover_of_isCompact (ε := ε) (s := Set.Icc (0 : ℝ) 1)
      (by
        intro h
        have h' : (ε : ℝ) = 0 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
        change δ / 3 = 0 at h'
        linarith) isCompact_Icc
  have hcoverS := hcover.anti hS
  have hsub : S ⊆ ⋃ c ∈ N, {x ∈ S | dist x c ≤ (ε : ℝ)} := by
    intro x hx
    have hxcover : x ∈ ⋃ c ∈ N, Metric.closedBall c (ε : ℝ) :=
      (Metric.isCover_iff_subset_iUnion_closedBall.mp hcoverS) hx
    rcases Set.mem_iUnion.mp hxcover with ⟨c, hxcover⟩
    rcases Set.mem_iUnion.mp hxcover with ⟨hc, hdist⟩
    refine Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hc, ?_⟩⟩
    exact ⟨hx, by simpa [Metric.mem_closedBall, dist_comm] using hdist⟩
  have hfiber : ∀ c ∈ N, ({x ∈ S | dist x c ≤ (ε : ℝ)}).Finite := by
    intro c hc
    apply Set.Subsingleton.finite
    intro x hx y hy
    by_contra hxy
    have hdist : dist x y ≤ dist x c + dist c y := dist_triangle x c y
    have hxc : dist x c ≤ (ε : ℝ) := hx.2
    have hyc : dist c y ≤ (ε : ℝ) := by simpa [dist_comm] using hy.2
    have hsep' := hsep x hx.1 y hy.1 (by exact hxy)
    have habs : dist x y = |x - y| := Real.dist_eq x y
    rw [habs] at hdist
    rw [Real.dist_eq x c, Real.dist_eq c y] at hdist
    rw [Real.dist_eq x c] at hxc
    rw [Real.dist_eq c y] at hyc
    have hε : (ε : ℝ) = δ / 3 := by rfl
    rw [hε] at hxc hyc
    linarith
  have hunion : (⋃ c ∈ N, {x ∈ S | dist x c ≤ (ε : ℝ)}).Finite := by
    apply hNfinite.biUnion
    intro c hc
    exact hfiber c hc
  exact hunion.subset hsub

/-- At a fixed positive size, only finitely many tagged-fragment jumps can occur. The midpoint
of each jump interval lies in `[0,1]`, and distinct jump intervals give midpoints separated by
at least the jump size. -/
theorem finite_taggedFragment_jumps {f : C(I, ℝ)} {t : I} {δ : ℝ} (hδ : 0 < δ) :
    {h : ℝ | 0 < h ∧ δ ≤ taggedFragmentLengthLeft f t h - taggedFragmentLength f t h}.Finite := by
  let C : Set ℝ := {h | 0 < h ∧ δ ≤ taggedFragmentLengthLeft f t h - taggedFragmentLength f t h}
  let mid : ℝ → ℝ := fun h =>
    (taggedFragmentLengthLeft f t h + taggedFragmentLength f t h) / 2
  have hFbounds (h : ℝ) : 0 ≤ taggedFragmentLength f t h ∧ taggedFragmentLength f t h ≤ 1 := by
    unfold taggedFragmentLength
    constructor
    · exact ENNReal.toReal_nonneg
    · have hmono : volume (taggedCell f t h) ≤ volume (Set.univ : Set I) :=
        measure_mono (Set.subset_univ _)
      have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hmono
      simpa using hreal
  have hLbounds (h : ℝ) : 0 ≤ taggedFragmentLengthLeft f t h ∧
      taggedFragmentLengthLeft f t h ≤ 1 := by
    constructor
    · unfold taggedFragmentLengthLeft
      apply le_ciInf
      intro l
      exact (hFbounds l).1
    · have hex : ∃ l : Set.Iio h, True := ⟨⟨h - 1, by norm_num⟩, trivial⟩
      obtain ⟨l, -⟩ := hex
      change (⨅ l : Set.Iio h, taggedFragmentLength f t (l : ℝ)) ≤ 1
      have hbdd : BddBelow (Set.range fun l : Set.Iio h => taggedFragmentLength f t (l : ℝ)) :=
        ⟨0, by rintro x ⟨l, rfl⟩; exact (hFbounds (l : ℝ)).1⟩
      exact (ciInf_le hbdd l).trans (hFbounds (l : ℝ)).2
  have hmid_mem : mid '' C ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro x ⟨h, hh, rfl⟩
    have hF := hFbounds h
    have hL := hLbounds h
    constructor <;> dsimp [mid] <;> linarith
  have hgap (h k : ℝ) (hh : h ∈ C) (hk : k ∈ C) (hhk : h < k) :
      δ ≤ mid h - mid k := by
    have hhk' : h ∈ Set.Iio k := hhk
    have hLk : taggedFragmentLengthLeft f t k ≤ taggedFragmentLength f t h := by
      change (⨅ l : Set.Iio k, taggedFragmentLength f t (l : ℝ)) ≤ _
      have hbdd : BddBelow (Set.range fun l : Set.Iio k => taggedFragmentLength f t (l : ℝ)) :=
        ⟨0, by rintro x ⟨l, rfl⟩; exact (hFbounds (l : ℝ)).1⟩
      exact ciInf_le hbdd ⟨h, hhk'⟩
    have hgh := hh.2
    have hgk := hk.2
    dsimp [mid]
    linarith
  have hsep : ∀ x ∈ mid '' C, ∀ y ∈ mid '' C, x ≠ y → δ ≤ |x - y| := by
    intro x hx y hy hxy
    rcases hx with ⟨h, hh, rfl⟩
    rcases hy with ⟨k, hk, rfl⟩
    by_cases hhk : h < k
    · have hgap' := hgap h k hh hk hhk
      rw [abs_of_pos (by linarith [hgap'])]
      exact hgap'
    · have hkh : k < h := lt_of_le_of_ne (le_of_not_gt hhk) (Ne.symm (by
        intro heq
        apply hxy
        simp [heq]))
      have hgap' := hgap k h hk hh hkh
      rw [abs_of_neg (by linarith [hgap'])]
      simpa [mid] using hgap'
  have hfiniteMid : (mid '' C).Finite :=
    finite_separated_subset_unitInterval hδ hmid_mem hsep
  apply hfiniteMid.of_finite_image
  intro h hh k hk hmidEq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hgap' := hgap h k hh hk hlt
    rw [hmidEq] at hgap'
    linarith
  · have hgap' := hgap k h hk hh hgt
    rw [hmidEq] at hgap'
    linarith

/-- A finite-valued infimum over qualifying positive jump heights is attained. -/
theorem exists_attained_positiveSplitHeight {f : C(I, ℝ)} {s : ℕ → Sign} {t : I}
    {δ : Set.Ioi (0 : ℝ)}
    (hH : positiveSplitHeight f s t δ < ⊤) :
    ∃ h : ℝ, 0 < h ∧ h ∈ branchingHeights f s Sign.plus ∧
      (δ : ℝ) ≤ taggedFragmentLengthLeft f t h - taggedFragmentLength f t h ∧
      (δ : ℝ) ≤ taggedFragmentLength f t h ∧ 1 / 2 < taggedFragmentLength f t h ∧
      (h : EReal) = positiveSplitHeight f s t δ := by
  let C : Set ℝ := {h : ℝ | 0 < h ∧ h ∈ branchingHeights f s Sign.plus ∧
      (δ : ℝ) ≤ taggedFragmentLengthLeft f t h - taggedFragmentLength f t h ∧
      (δ : ℝ) ≤ taggedFragmentLength f t h ∧ 1 / 2 < taggedFragmentLength f t h}
  have hCfin : C.Finite := by
    apply (finite_taggedFragment_jumps δ.2).subset
    intro h hh
    exact ⟨hh.1, hh.2.2.1⟩
  have hCne : C.Nonempty := by
    by_contra hne
    have hCempty : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have htop : positiveSplitHeight f s t δ = ⊤ := by
      unfold positiveSplitHeight
      apply le_antisymm
      · exact le_top
      · apply le_iInf₂ (α := EReal)
        intro h hh
        have hmem : h ∈ C := by simpa [C] using hh
        have : h ∈ (∅ : Set ℝ) := hCempty ▸ hmem
        exact False.elim ((Set.mem_empty_iff_false h).mp this)
    rw [htop] at hH
    exact (lt_irrefl ⊤) hH
  obtain ⟨h, hh, hmin⟩ := Set.exists_min_image C id hCfin hCne
  refine ⟨h, hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2, ?_⟩
  apply le_antisymm
  · unfold positiveSplitHeight
    apply le_iInf₂ (α := EReal)
    intro k hk
    exact_mod_cast hmin k hk
  · unfold positiveSplitHeight
    exact iInf₂_le (α := EReal) h hh

/-- Once the infimum height is represented by a real height, the tag piece is exactly the
corresponding tagged cell. -/
theorem positiveSplitTagPiece_eq_taggedCell {f : C(I, ℝ)} {s : ℕ → Sign} {t : I}
    {δ : Set.Ioi (0 : ℝ)} {h : ℝ}
    (hh : (h : EReal) = positiveSplitHeight f s t δ) :
    positiveSplitTagPiece f s t δ = taggedCell f t h := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨h', hx'⟩
    rcases Set.mem_iUnion.mp hx' with ⟨hh', hxcell⟩
    have hEq : (h' : EReal) = (h : EReal) := hh'.trans hh.symm
    have hEq' : h' = h := EReal.coe_injective hEq
    simpa [hEq'] using hxcell
  · intro hx
    apply Set.mem_iUnion.mpr ⟨h, ?_⟩
    apply Set.mem_iUnion.mpr ⟨hh, hx⟩

/-- With a represented finite height, the sibling piece is its defining split difference. -/
theorem positiveSplitSiblingPiece_eq_of_height {f : C(I, ℝ)} {s : ℕ → Sign} {t : I}
    {δ : Set.Ioi (0 : ℝ)} {h : ℝ}
    (hh : (h : EReal) = positiveSplitHeight f s t δ) :
    positiveSplitSiblingPiece f s t δ =
      ((⋂ l ∈ Set.Iio h, taggedCell f t l) ∩ excursionFragment f h) \ taggedCell f t h := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨h', hx'⟩
    rcases Set.mem_iUnion.mp hx' with ⟨hh', hxset⟩
    have hEq : (h' : EReal) = (h : EReal) := hh'.trans hh.symm
    have hEq' : h' = h := EReal.coe_injective hEq
    simpa [hEq'] using hxset
  · intro hx
    apply Set.mem_iUnion.mpr ⟨h, ?_⟩
    apply Set.mem_iUnion.mpr ⟨hh, hx⟩

/-- The attained-height candidate condition gives the tag piece its required volume. -/
theorem positiveSplitTagPiece_volume_ge {f : C(I, ℝ)} {s : ℕ → Sign} {t : I}
    {δ : Set.Ioi (0 : ℝ)} {h : ℝ}
    (hh : (h : EReal) = positiveSplitHeight f s t δ)
    (hδ : (δ : ℝ) ≤ taggedFragmentLength f t h) :
    (δ : ℝ) ≤ (volume (positiveSplitTagPiece f s t δ)).toReal := by
  rw [positiveSplitTagPiece_eq_taggedCell hh]
  exact hδ

/-- Every point in the left-limit parent that is lost from the strict excursion at height `h`
lies on the level set `{f = h}`. -/
theorem leftLimitParent_sdiff_excursion_subset_levelSet {f : C(I, ℝ)} {t : I} {h : ℝ} :
    ((⋂ l ∈ Set.Iio h, taggedCell f t l) \ excursionFragment f h) ⊆
      {x : I | f x = h} := by
  intro x hx
  have hxparent : x ∈ ⋂ l ∈ Set.Iio h, taggedCell f t l := hx.1
  have hxinterior : x ∈ Set.Ioo (0 : I) 1 := by
    let l : ℝ := h - 1
    have hl : l ∈ Set.Iio h := by
      change h - 1 < h
      linarith [show (0 : ℝ) < 1 by norm_num]
    exact (connectedComponentIn_subset _ _
      (Set.mem_iInter₂.1 hxparent l hl)).1
  have hnotabove : ¬ h < f x := by
    intro hlt
    exact hx.2 ⟨hxinterior, hlt⟩
  have hbelow : ¬ f x < h := by
    intro hlt
    obtain ⟨l, hfl, hlh⟩ := exists_between hlt
    have hl : l ∈ Set.Iio h := hlh
    have hxcell := Set.mem_iInter₂.1 hxparent l hl
    have hxexc := connectedComponentIn_subset _ _ hxcell
    exact (not_lt_of_ge hfl.le) hxexc.2
  exact le_antisymm (le_of_not_gt hnotabove) (le_of_not_gt hbelow)

/-- Up to the null level set, the sibling at an attained height has exactly the lost left-limit
volume. -/
theorem positiveSplitSiblingPiece_volume_eq_gap {f : C(I, ℝ)} {s : ℕ → Sign} {t : I}
    {δ : Set.Ioi (0 : ℝ)} {h : ℝ}
    (hh : (h : EReal) = positiveSplitHeight f s t δ)
    (hlevel : volume {x : I | f x = h} = 0) :
    (volume (positiveSplitSiblingPiece f s t δ)).toReal =
      taggedFragmentLengthLeft f t h - taggedFragmentLength f t h := by
  let P : Set I := ⋂ l ∈ Set.Iio h, taggedCell f t l
  let A : Set I := P ∩ excursionFragment f h
  let B : Set I := taggedCell f t h
  rw [positiveSplitSiblingPiece_eq_of_height hh]
  have hAP : A ⊆ P := Set.inter_subset_left
  have hPsdiff : P \ A ⊆ {x : I | f x = h} := by
    intro x hx
    have hxnot : x ∉ excursionFragment f h := by
      intro hxE
      exact hx.2 ⟨hx.1, hxE⟩
    exact leftLimitParent_sdiff_excursion_subset_levelSet ⟨hx.1, hxnot⟩
  have hnull : volume (P \ A) = 0 := measure_mono_null hPsdiff hlevel
  have hvolA : volume A = volume P := measure_eq_measure_of_null_sdiff hAP hnull
  have hBsub : B ⊆ A := by
    intro x hx
    constructor
    · apply Set.mem_iInter₂.2
      intro l hl
      exact (taggedCell_antitone f t hl.le) hx
    · exact connectedComponentIn_subset _ _ hx
  have hAB : A ∩ B = B := Set.inter_eq_right.mpr hBsub
  have hsum := measureReal_inter_add_sdiff₀ (μ := (volume : Measure I))
    (s := A) (t := B) (isOpen_taggedCell f t h).measurableSet.nullMeasurableSet
  have hsum' : (volume (A ∩ B)).toReal + (volume (A \ B)).toReal =
      (volume A).toReal := by simpa [Measure.real] using hsum
  have hleft := taggedFragmentLengthLeft_eq f t h
  have hright : taggedFragmentLength f t h = (volume B).toReal := rfl
  have hparent : taggedFragmentLengthLeft f t h = (volume P).toReal := by
    simpa [P] using hleft
  rw [hAB, hvolA] at hsum'
  change (volume (A \ B)).toReal = _
  rw [hparent, hright]
  linarith

/-- A height in `branchingHeights` is the value of an interior local minimum. -/
theorem branchingHeight_has_localMin {f : C(I, ℝ)} {s : ℕ → Sign} {h : ℝ}
    (hh : h ∈ branchingHeights f s Sign.plus) :
    ∃ m : I, m ∈ Set.Ioo (0 : I) 1 ∧ IsLocalMin (fun x : I => f x) m ∧ f m = h := by
  rcases hh with ⟨m, hmI, hsign, rfl⟩
  rcases hsign with ⟨j, huniq, -, -⟩
  let a : ℝ := (ratInterval j).1
  let b : ℝ := (ratInterval j).2
  let ε : ℝ := min ((m : ℝ) - a) (b - (m : ℝ)) / 2
  have ha : a < (m : ℝ) := by simpa [a] using huniq.1
  have hb : (m : ℝ) < b := by simpa [b] using huniq.2.1
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  have hlocal : IsLocalMin (fun x : I => f x) m := by
    change ∀ᶠ x : I in 𝓝 m, f m ≤ f x
    apply Filter.mem_of_superset (Metric.ball_mem_nhds m hε)
    intro x hx
    have hdist : dist (x : ℝ) (m : ℝ) < ε := by
      have hdist' : dist x m = dist (x : ℝ) (m : ℝ) := rfl
      exact hdist'.symm ▸ Metric.mem_ball.mp hx
    have habs : |(x : ℝ) - (m : ℝ)| < ε := by
      simpa [Real.dist_eq] using hdist
    have hxlo : a < (x : ℝ) := by
      dsimp [ε] at habs
      dsimp [a, ε]
      have hmin : min ((m : ℝ) - (ratInterval j).1) ((ratInterval j).2 - (m : ℝ)) ≤
          (m : ℝ) - (ratInterval j).1 := min_le_left _ _
      have habs := (abs_lt.mp habs).1
      linarith [huniq.1]
    have hxhi : (x : ℝ) < b := by
      dsimp [ε] at habs
      dsimp [b, ε]
      have hmin : min ((m : ℝ) - (ratInterval j).1) ((ratInterval j).2 - (m : ℝ)) ≤
          (ratInterval j).2 - (m : ℝ) := min_le_right _ _
      have habs := (abs_lt.mp habs).2
      linarith [huniq.2.1]
    by_cases hxm : x = m
    · simp [hxm]
    · exact (huniq.2.2 x (by exact_mod_cast le_of_lt hxlo)
        (by exact_mod_cast hxhi.le) hxm).le
  exact ⟨m, hmI, hlocal, rfl⟩

/-- The null-level-set input of the sibling-volume argument, extracted from the regularity bundle. -/
theorem ae_localMin_levelSet_volume_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P, ∀ m : I, IsLocalMin (fun t : I => e ω t) m →
      volume {t : I | e ω t = e ω m} = 0 := by
  exact ExcursionRegularity.ae_volume_levelSet_localMin e he_meas he

/-- Gate T172, verbatim: almost surely each finite positive split height gives both pieces volume
at least its cutoff. -/
theorem positiveSplit_pieces_volume (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (T : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hT : HasLaw T (volume : Measure I) P)
    (hTind : IndepFun T (fun ω => ((fun t => e ω t : I → ℝ), s ω)) P) :
    ∀ᵐ ω ∂P, ∀ δ : Set.Ioi (0 : ℝ), positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤ →
      (δ : ℝ) ≤ (volume (positiveSplitTagPiece (e ω) (s ω) (T ω) δ)).toReal ∧
      (δ : ℝ) ≤ (volume (positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ)).toReal := by
  have _p := p
  have _hp0 := hp0
  have _hp1 := hp1
  have _hs := hs
  have _hes := hes
  have _hT := hT
  have _hTind := hTind
  filter_upwards [ae_localMin_levelSet_volume_zero e he_meas he] with ω hlevels
  intro δ hH
  obtain ⟨h, hhpos, hbranch, hgap, hF, hhalf, hh⟩ :=
    exists_attained_positiveSplitHeight hH
  obtain ⟨m, hmI, hmin, hmval⟩ := branchingHeight_has_localMin hbranch
  have hlevel := hlevels m hmin
  have hlevel' : volume {x : I | e ω x = h} = 0 := by
    simpa [hmval] using hlevel
  refine ⟨positiveSplitTagPiece_volume_ge hh hF, ?_⟩
  rw [positiveSplitSiblingPiece_volume_eq_gap hh hlevel']
  exact hgap

end LISPowerLaw.Proofs.LowerBoundCells

end
