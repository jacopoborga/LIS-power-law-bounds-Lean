module

public import Mathlib
public import LISPowerLaw.Frozen.D103_IsDiscardingRule
public import LISPowerLaw.Frozen.D106_NotDiscardedUpTo
public import LISPowerLaw.Frozen.S102_minSign_splitCellWitness
public import LISPowerLaw.Proofs.BalancedCells.SplitCellBasics
public import LISPowerLaw.Proofs.BalancedCells.SurvivalGeometry
public import LISPowerLaw.Proofs.BalancedCells.OrderStatistic

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem volume_notDiscardedUpTo_le_zero (f : C(I, ℝ)) (w : ℕ → Sign)
    (η : I → Set I) (r : Set.Ioo (1 / 2 : ℝ) 1) :
    volume {t : I | NotDiscardedUpTo f w η r t 0 ∧
        nthBalancedNegHeight f w r t 0 < ⊤} ≤ ENNReal.ofReal ((r : ℝ) ^ 0) := by
  calc
    volume {t : I | NotDiscardedUpTo f w η r t 0 ∧
        nthBalancedNegHeight f w r t 0 < ⊤} ≤ volume (Set.univ : Set I) :=
      measure_mono (Set.subset_univ _)
    _ = 1 := by simp
    _ = ENNReal.ofReal ((r : ℝ) ^ 0) := by simp

theorem survivorEvent_zero_eq_univ (f : C(I, ℝ)) (w : ℕ → Sign)
    (η : I → Set I) (r : Set.Ioo (1 / 2 : ℝ) 1) :
    {t : I | NotDiscardedUpTo f w η r t 0 ∧ nthBalancedNegHeight f w r t 0 < ⊤} =
      Set.univ := by
  ext t
  constructor
  · intro _
    exact Set.mem_univ t
  · intro _
    constructor
    · intro m hm hsg hsplit hle
      simp [nthBalancedNegHeight] at hle
      have hle' : (f m : EReal) ≤ ((f m - 1 : ℝ) : EReal) := by
        exact_mod_cast hle (f m - 1)
      exact False.elim (not_le_of_gt (EReal.coe_lt_coe_iff.mpr (by linarith)) hle')
    · simp [nthBalancedNegHeight]

theorem no_survivor_in_empty_rule_splitCell (f : C(I, ℝ)) (w : ℕ → Sign)
    (η : I → Set I) (r : Set.Ioo (1 / 2 : ℝ) 1) (k : ℕ)
    (hη : IsDiscardingRule f w η) {m t : I}
    (hm : m ∈ Set.Ioo (0 : I) 1) (hsg : MinSign f w m Sign.minus)
    (ht : NotDiscardedUpTo f w η r t k)
    (hheight : ((f m : ℝ) : EReal) ≤ nthBalancedNegHeight f w r t k)
    (htSplit : t ∈ splitCell f m (minSign_splitCellWitness f w m Sign.minus hm hsg))
    (hempty : ∃ m' : I, m' ∈ Set.Ioo (0 : I) 1 ∧ MinSign f w m' Sign.minus ∧
      f m' < f m ∧ m ∈ η m') : False := by
  obtain ⟨m', hm', hsg', hlevel, hmη⟩ := hempty
  have hheight' : ((f m' : ℝ) : EReal) ≤ nthBalancedNegHeight f w r t k := by
    have hlevelE : ((f m' : ℝ) : EReal) < ((f m : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr hlevel
    exact le_of_lt hlevelE |>.trans hheight
  have hshape := hη m' hm' hsg'
  rcases hshape with hleft | hright | ⟨hempty', _m'', _hm'', _hsg'', _hlevel'', _hback⟩
  · have hmS := minSign_splitCellWitness f w m Sign.minus hm hsg
    have hm'S := minSign_splitCellWitness f w m' Sign.minus hm' hsg'
    have hsubset := splitCell_subset_side_of_member f hmS hm'S hlevel
      (Or.inl hleft) hmη
    have htEta : t ∈ η m' := hsubset htSplit
    have htSplit' : t ∈ splitCell f m' hm'S := by
      have hpair := hleft ▸ htEta
      exact hpair.1
    exact (ht m' hm' hsg' htSplit' hheight') htEta
  · have hmS := minSign_splitCellWitness f w m Sign.minus hm hsg
    have hm'S := minSign_splitCellWitness f w m' Sign.minus hm' hsg'
    have hsubset := splitCell_subset_side_of_member f hmS hm'S hlevel
      (Or.inr hright) hmη
    have htEta : t ∈ η m' := hsubset htSplit
    have htSplit' : t ∈ splitCell f m' hm'S := by
      have hpair := hright ▸ htEta
      exact hpair.1
    exact (ht m' hm' hsg' htSplit' hheight') htEta
  · have : m ∈ (∅ : Set I) := by simp [hempty'] at hmη
    exact this
theorem volume_le_mul_of_countable_cell_cover {ι : Type*} [Countable ι]
    (q : ℝ≥0∞) (E P : Set I) (C : ι → Set I)
    (hcover : E ⊆ ⋃ i, C i)
    (hslice : ∀ i, volume (E ∩ C i) ≤ q * volume (C i))
    (hparent : ∑' i, volume (C i) ≤ volume P) :
    volume E ≤ q * volume P := by
  have hcover' : E ⊆ ⋃ i, E ∩ C i := by
    intro x hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcover hx)
    exact Set.mem_iUnion.mpr ⟨i, hx, hxi⟩
  calc
    volume E ≤ volume (⋃ i, E ∩ C i) := measure_mono hcover'
    _ ≤ ∑' i, volume (E ∩ C i) := measure_iUnion_le _
    _ ≤ ∑' i, q * volume (C i) := tsum_le_tsum hslice
    _ = q * ∑' i, volume (C i) := by rw [ENNReal.tsum_mul_left]
    _ ≤ q * volume P := by gcongr
theorem nthBalancedNegHeight_mono_index (f : C(I, ℝ)) (w : ℕ → Sign)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (t : I) {k l : ℕ} (hkl : k ≤ l) :
    nthBalancedNegHeight f w r t k ≤ nthBalancedNegHeight f w r t l := by
  unfold nthBalancedNegHeight
  apply le_iInf
  intro h
  apply le_iInf
  intro hh
  have hh' : (k : ℕ∞) ≤
      (balancedNegHeights f w r t ∩ Set.Iic h).encard := by
    exact le_trans (by exact_mod_cast hkl) hh
  exact iInf_le_of_le h (iInf_le_of_le hh' le_rfl)

theorem notDiscardedUpTo_mono_index (f : C(I, ℝ)) (w : ℕ → Sign)
    (η : I → Set I) (r : Set.Ioo (1 / 2 : ℝ) 1) {j k : ℕ} (hjk : j ≤ k)
    {t : I} (ht : NotDiscardedUpTo f w η r t k) :
    NotDiscardedUpTo f w η r t j := by
  intro m hm hsg hsplit hheight
  apply ht m hm hsg hsplit
  exact le_trans hheight (nthBalancedNegHeight_mono_index f w r t hjk)
theorem mem_balancedCell_of_mem_excursionFragment (f : C(I, ℝ))
    (w : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) (t : I) (k : ℕ)
    (hfinite : nthBalancedNegHeight f w r t k ≠ ⊤)
    (hnotbot : nthBalancedNegHeight f w r t k ≠ ⊥)
    (hfragment : t ∈ excursionFragment f
      (nthBalancedNegHeight f w r t k).toReal) :
    t ∈ balancedCell f w r t k := by
  rw [balancedCell]
  simp only [hfinite, hnotbot, or_self, ite_false]
  exact (LISPowerLaw.Proofs.FragmentCells.mem_taggedCell_iff f t t
    (nthBalancedNegHeight f w r t k).toReal).mpr (by
      simpa only [Set.uIcc_self, Set.singleton_subset_iff] using hfragment)
theorem balancedNegHeight_lt_eval_of_not_localMin (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) {t : I} {b : ℝ}
    (ht : ¬ IsLocalMin (fun x : I => f x) t)
    (hb : b ∈ balancedNegHeights f w r t) : b < f t := by
  rw [balancedNegHeights] at hb
  rcases hb with ⟨m, hm, hsg, hmb, htS, _hbal⟩
  have hmS := minSign_splitCellWitness f w m Sign.minus hm hsg
  have hlocal : IsLocalMin (fun x : I => f x) m := by
    change ∀ᶠ x : I in 𝓝 m, f m ≤ f x
    obtain ⟨ε, hε, hmin⟩ := hmS.2
    filter_upwards [Metric.ball_mem_nhds m hε] with x hx
    apply hmin x
    exact_mod_cast (Metric.mem_ball.mp hx)
  have htm : t ≠ m := by
    intro heq
    subst t
    exact ht hlocal
  rw [← hmb]
  exact LISPowerLaw.Proofs.FragmentCells.splitCell_value_strict hmS hf htS htm

theorem interior_of_mem_balancedNegHeight (f : C(I, ℝ)) (w : ℕ → Sign)
    (r : Set.Ioo (1 / 2 : ℝ) 1) {t : I} {b : ℝ}
    (hb : b ∈ balancedNegHeights f w r t) : t ∈ Set.Ioo (0 : I) 1 := by
  rw [balancedNegHeights] at hb
  rcases hb with ⟨m, hm, hsg, _hmb, htS, _hbal⟩
  let hmS := minSign_splitCellWitness f w m Sign.minus hm hsg
  have htI : t ∈ ⋂ l ∈ Set.Iio (f m), taggedCell f m l := interior_subset htS
  let l : ℝ := f m - 1
  have hl : l ∈ Set.Iio (f m) := by
    change l < f m
    dsimp [l]
    linarith
  have htag : t ∈ taggedCell f m l := Set.mem_iInter₂.1 htI l hl
  exact (connectedComponentIn_subset _ _ htag).1

theorem exists_lower_balanced_threshold (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) {t : I} {k : ℕ}
    (hk : 0 < k) (ht : ¬ IsLocalMin (fun x : I => f x) t) {h : ℝ}
    (hh : (k : ℕ∞) ≤
      (balancedNegHeights f w r t ∩ Set.Iic h).encard) :
    ∃ c : ℝ, c < f t ∧ (k : ℕ∞) ≤
      (balancedNegHeights f w r t ∩ Set.Iic c).encard ∧
      t ∈ Set.Ioo (0 : I) 1 := by
  classical
  obtain ⟨T, hTsub, hTcard⟩ := Set.exists_subset_encard_eq hh
  have hTcardNat : T.encard = (k : ℕ∞) := hTcard
  have hTfinite : T.Finite := Set.finite_of_encard_eq_coe (by exact_mod_cast hTcardNat)
  have hTpos : 1 ≤ T.encard := by rw [hTcardNat]; exact_mod_cast hk
  have hTne : T.Nonempty := Set.one_le_encard_iff_nonempty.mp hTpos
  let F := hTfinite.toFinset
  have hFne : F.Nonempty := by simpa [F] using hTne
  let c := F.max' hFne
  have hcT : c ∈ T := by
    have : c ∈ F := Finset.max'_mem F hFne
    simpa [F, c] using this
  have hcS : c ∈ balancedNegHeights f w r t ∩ Set.Iic h := hTsub hcT
  have hcf : c < f t :=
    balancedNegHeight_lt_eval_of_not_localMin f hf w r ht hcS.1
  refine ⟨c, hcf, ?_, interior_of_mem_balancedNegHeight f w r hcS.1⟩
  calc
    (k : ℕ∞) = T.encard := hTcardNat.symm
    _ ≤ (balancedNegHeights f w r t ∩ Set.Iic c).encard := Set.encard_mono (by
      intro b hb
      have hbT : b ∈ T := hb
      have hbF : b ∈ F := hTfinite.mem_toFinset.mpr hbT
      have hbc : b ≤ c := Finset.le_max' F b hbF
      exact ⟨(hTsub hbT).1, hbc⟩)

theorem exists_threshold_of_nth_ne_top (f : C(I, ℝ)) (w : ℕ → Sign)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (t : I) (k : ℕ)
    (hfinite : nthBalancedNegHeight f w r t k ≠ ⊤) :
    ∃ h : ℝ, (k : ℕ∞) ≤
      (balancedNegHeights f w r t ∩ Set.Iic h).encard := by
  by_contra hnone
  apply hfinite
  have hQfalse : ∀ h : ℝ, ¬ (k : ℕ∞) ≤
      (balancedNegHeights f w r t ∩ Set.Iic h).encard := by
    intro h hh
    exact hnone ⟨h, hh⟩
  unfold nthBalancedNegHeight
  simp [hQfalse]

theorem nth_lt_eval_of_not_localMin (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) {t : I} {k : ℕ}
    (hk : 0 < k) (ht : ¬ IsLocalMin (fun x : I => f x) t)
    (hfinite : nthBalancedNegHeight f w r t k ≠ ⊤) :
    nthBalancedNegHeight f w r t k < (f t : EReal) := by
  obtain ⟨h, hh⟩ := exists_threshold_of_nth_ne_top f w r t k hfinite
  obtain ⟨c, hcf, hc, _htInterior⟩ :=
    exists_lower_balanced_threshold f hf w r hk ht hh
  have hle : nthBalancedNegHeight f w r t k ≤ (c : EReal) := by
    unfold nthBalancedNegHeight
    exact iInf_le_of_le c (iInf_le_of_le hc le_rfl)
  exact lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr hcf)

theorem nthBalancedNegHeight_ne_bot_of_pos (f : C(I, ℝ)) (w : ℕ → Sign)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (t : I) {k : ℕ} (hk : 0 < k) :
    nthBalancedNegHeight f w r t k ≠ ⊥ := by
  obtain ⟨m₀, hm₀, hmmin⟩ :=
    isCompact_univ.exists_isMinOn (Set.univ_nonempty : (Set.univ : Set I).Nonempty)
      f.continuous.continuousOn
  let a := f m₀
  have hbound : ∀ h : ℝ,
      (k : ℕ∞) ≤ (balancedNegHeights f w r t ∩ Set.Iic h).encard → a ≤ h := by
    intro h hh
    have hnonempty :
        (balancedNegHeights f w r t ∩ Set.Iic h).Nonempty := by
      apply Set.one_le_encard_iff_nonempty.mp
      exact le_trans (by exact_mod_cast hk) hh
    obtain ⟨b, hb⟩ := hnonempty
    rw [balancedNegHeights] at hb
    rcases hb.1 with ⟨m, hm, hsg, hmb, _htS, _hbal⟩
    have hmin : a ≤ f m := hmmin (Set.mem_univ m)
    rw [hmb] at hmin
    exact le_trans hmin hb.2
  have hle : (a : EReal) ≤ nthBalancedNegHeight f w r t k := by
    unfold nthBalancedNegHeight
    apply le_iInf
    intro h
    apply le_iInf
    intro hh
    exact EReal.coe_le_coe_iff.mpr (hbound h hh)
  intro hbot
  have hlebot : (a : EReal) ≤ (⊥ : EReal) := hbot ▸ hle
  exact EReal.coe_ne_bot a (le_bot_iff.mp hlebot)

theorem nth_mem_excursionFragment_of_not_localMin (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) {t : I} {k : ℕ}
    (hk : 0 < k) (ht : ¬ IsLocalMin (fun x : I => f x) t)
    (hfinite : nthBalancedNegHeight f w r t k ≠ ⊤) :
    t ∈ excursionFragment f (nthBalancedNegHeight f w r t k).toReal := by
  obtain ⟨h, hh⟩ := exists_threshold_of_nth_ne_top f w r t k hfinite
  obtain ⟨c, hcf, hc, htInterior⟩ :=
    exists_lower_balanced_threshold f hf w r hk ht hh
  have hbot := nthBalancedNegHeight_ne_bot_of_pos f w r t hk
  have hcoe : ((nthBalancedNegHeight f w r t k).toReal : EReal) =
      nthBalancedNegHeight f w r t k := EReal.coe_toReal hfinite hbot
  have hlevel : (nthBalancedNegHeight f w r t k).toReal < f t := by
    apply EReal.coe_lt_coe_iff.mp
    rw [hcoe]
    exact nth_lt_eval_of_not_localMin f hf w r hk ht hfinite
  exact ⟨htInterior, hlevel⟩

theorem mem_balancedCell_of_nth_ne_top_of_not_localMin (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) {t : I} {k : ℕ}
    (hk : 0 < k) (ht : ¬ IsLocalMin (fun x : I => f x) t)
    (hfinite : nthBalancedNegHeight f w r t k ≠ ⊤) :
    t ∈ balancedCell f w r t k := by
  exact mem_balancedCell_of_mem_excursionFragment f w r t k hfinite
    (nthBalancedNegHeight_ne_bot_of_pos f w r t hk)
    (nth_mem_excursionFragment_of_not_localMin f hf w r hk ht hfinite)

theorem exists_ratInterval_uniqueMin_of_strictLocalMin {f : C(I, ℝ)} {m : I}
    (hm : m ∈ Set.Ioo (0 : I) 1)
    (hlocal : IsLocalMin (fun x : I => f x) m)
    (hstrict : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f) :
    ∃ j : ℕ, IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m := by
  obtain ⟨ε, hε, hstrictε⟩ := hstrict.1 m
    (by exact_mod_cast hm.1) (by exact_mod_cast hm.2) hlocal
  have hmlo : 0 < (m : ℝ) := by exact_mod_cast hm.1
  have hmhi : (m : ℝ) < 1 := by exact_mod_cast hm.2
  obtain ⟨a, ham, ham'⟩ := exists_rat_btwn (show (m : ℝ) - ε < (m : ℝ) by linarith)
  obtain ⟨b, hbm, hbm'⟩ := exists_rat_btwn (show (m : ℝ) < (m : ℝ) + ε by linarith)
  let j : ℕ := (Denumerable.eqv (ℚ × ℚ)) (a, b)
  have hj : Denumerable.ofNat (ℚ × ℚ) j = (a, b) :=
    (Denumerable.eqv (ℚ × ℚ)).symm_apply_apply (a, b)
  refine ⟨j, ?_⟩
  have huniq : IsUniqueMinOn f a b m := by
    refine ⟨ham', hbm, ?_⟩
    intro x hax hxb hxm
    have hxmlo : (a : ℝ) ≤ (x : ℝ) := by exact_mod_cast hax
    have hxmhi : (x : ℝ) ≤ (b : ℝ) := by exact_mod_cast hxb
    have habs : |(x : ℝ) - (m : ℝ)| < ε := by
      rw [abs_lt]
      constructor <;> linarith
    have hdist : dist (x : ℝ) (m : ℝ) < ε := by simpa [Real.dist_eq] using habs
    exact hstrictε x hdist hxm
  change IsUniqueMinOn f (Denumerable.ofNat (ℚ × ℚ) j).1
    (Denumerable.ofNat (ℚ × ℚ) j).2 m
  rw [hj]
  exact huniq

theorem countable_interior_localMinima (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f) :
    {m : I | m ∈ Set.Ioo (0 : I) 1 ∧ IsLocalMin (fun x : I => f x) m}.Countable := by
  classical
  let M : Set I := {m | m ∈ Set.Ioo (0 : I) 1 ∧ IsLocalMin (fun x : I => f x) m}
  let idx : I → ℕ := fun m => if hm : m ∈ M then Classical.choose
    (exists_ratInterval_uniqueMin_of_strictLocalMin (f := f) (m := m) hm.1 hm.2 hf) else 0
  have hinj : Set.InjOn idx M := by
    intro m hm n hn hij
    have hmU' := Classical.choose_spec
      (exists_ratInterval_uniqueMin_of_strictLocalMin (f := f) (m := m) hm.1 hm.2 hf)
    have hnU' := Classical.choose_spec
      (exists_ratInterval_uniqueMin_of_strictLocalMin (f := f) (m := n) hn.1 hn.2 hf)
    have hmU : IsUniqueMinOn f (ratInterval (idx m)).1 (ratInterval (idx m)).2 m := by
      simpa [idx, hm] using hmU'
    have hnU : IsUniqueMinOn f (ratInterval (idx n)).1 (ratInterval (idx n)).2 n := by
      simpa [idx, hn] using hnU'
    have hJ : ratInterval (idx m) = ratInterval (idx n) := congrArg ratInterval hij
    have hJ1 := congrArg Prod.fst hJ
    have hJ2 := congrArg Prod.snd hJ
    have hnUm : IsUniqueMinOn f (ratInterval (idx m)).1 (ratInterval (idx m)).2 n := by
      simpa only [hJ1, hJ2] using hnU
    rcases hmU with ⟨ham, hmb, hminm⟩
    rcases hnUm with ⟨han, hnb, hminn⟩
    by_contra hne
    rcases lt_trichotomy m n with hmn | heq | hnm
    · have hmnR : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
      have hfm := hminm n (by exact_mod_cast le_of_lt (lt_trans ham hmnR))
        (by exact_mod_cast hnb.le) (fun heq => hmn.ne heq.symm)
      have hfn := hminn m (by exact_mod_cast ham.le)
        (by exact_mod_cast hmb.le) hmn.ne
      exact (not_lt_of_ge (le_of_lt hfm)) hfn
    · exact hne heq
    · have hnmR : (n : ℝ) < (m : ℝ) := by exact_mod_cast hnm
      have hfn := hminn m (by exact_mod_cast le_of_lt (lt_trans han hnmR))
        (by exact_mod_cast hmb.le) hnm.ne.symm
      have hfm := hminm n (by exact_mod_cast han.le)
        (by exact_mod_cast hnb.le) hnm.ne
      exact (not_lt_of_ge (le_of_lt hfn)) hfm
  have himage : (idx '' M).Countable :=
    Set.Countable.mono (Set.subset_univ _) Set.countable_univ
  have hcount : M.Countable := Set.countable_of_injective_of_countable_image hinj himage
  exact hcount

theorem volume_interior_localMinima_eq_zero (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f) :
    volume {m : I | m ∈ Set.Ioo (0 : I) 1 ∧ IsLocalMin (fun x : I => f x) m} = 0 :=
  (countable_interior_localMinima f hf).measure_zero volume
theorem volume_le_mul_of_disjoint_cell_cover {ι : Type*} [Countable ι]
    (q : ℝ≥0∞) (E P : Set I) (C : ι → Set I)
    (hcover : E ⊆ ⋃ i, C i)
    (hdisj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hmeas : ∀ i, MeasurableSet (C i))
    (hslice : ∀ i, volume (E ∩ C i) ≤ q * volume (C i))
    (hparent : ⋃ i, C i ⊆ P) :
    volume E ≤ q * volume P := by
  have hsum : ∑' i, volume (C i) ≤ volume P := by
    calc
      ∑' i, volume (C i) = volume (⋃ i, C i) := (measure_iUnion hdisj hmeas).symm
      _ ≤ volume P := measure_mono hparent
  exact volume_le_mul_of_countable_cell_cover q E P C hcover hslice hsum

theorem exists_split_parent_of_nth_balancedCell (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) {t : I} {k : ℕ}
    (hk : 1 < k) (ht : ¬ IsLocalMin (fun x : I => f x) t)
    (hfinite : nthBalancedNegHeight f w r t k ≠ ⊤) :
    ∃ m : I, ∃ hm : m ∈ Set.Ioo (0 : I) 1,
      ∃ hsg : MinSign f w m Sign.minus,
        f m = (nthBalancedNegHeight f w r t k).toReal ∧
        t ∈ splitCell f m (minSign_splitCellWitness f w m Sign.minus hm hsg) ∧
        splitCell f m (minSign_splitCellWitness f w m Sign.minus hm hsg) ⊆
          balancedCell f w r t (k - 1) ∧
        max (volume (splitCell f m
          (minSign_splitCellWitness f w m Sign.minus hm hsg) ∩ Set.Iio m)).toReal
            (volume (splitCell f m
          (minSign_splitCellWitness f w m Sign.minus hm hsg) ∩ Set.Ioi m)).toReal ≤
          (r : ℝ) * ((volume (splitCell f m
          (minSign_splitCellWitness f w m Sign.minus hm hsg) ∩ Set.Iio m)).toReal +
            (volume (splitCell f m
          (minSign_splitCellWitness f w m Sign.minus hm hsg) ∩ Set.Ioi m)).toReal) := by
  have hkpos : 0 < k := by omega
  have hcurrFrag := nth_mem_excursionFragment_of_not_localMin f hf w r hkpos ht hfinite
  have hcurrBot := nthBalancedNegHeight_ne_bot_of_pos f w r t hkpos
  have hcurrCoe :
      ((nthBalancedNegHeight f w r t k).toReal : EReal) =
        nthBalancedNegHeight f w r t k := EReal.coe_toReal hfinite hcurrBot
  have hcurrStat := nthBalancedNegHeight_eq_coe f hf w r hcurrCoe.symm hcurrFrag
  have hprevPos : 0 < k - 1 := by omega
  have hprevTop : nthBalancedNegHeight f w r t (k - 1) ≠ ⊤ := by
    have hmono := nthBalancedNegHeight_mono_index f w r t (Nat.sub_le k 1)
    intro htop
    have htople : (⊤ : EReal) ≤ nthBalancedNegHeight f w r t k := by
      simpa [htop] using hmono
    exact hfinite (top_unique htople)
  have hprevBot := nthBalancedNegHeight_ne_bot_of_pos f w r t hprevPos
  have hprevFrag := nth_mem_excursionFragment_of_not_localMin f hf w r hprevPos ht hprevTop
  have hprevCoe :
      ((nthBalancedNegHeight f w r t (k - 1)).toReal : EReal) =
        nthBalancedNegHeight f w r t (k - 1) := EReal.coe_toReal hprevTop hprevBot
  have hprevStat := nthBalancedNegHeight_eq_coe f hf w r hprevCoe.symm hprevFrag
  let a : ℝ := (nthBalancedNegHeight f w r t (k - 1)).toReal
  let b : ℝ := (nthBalancedNegHeight f w r t k).toReal
  have hprevCount :
      (balancedNegHeights f w r t ∩ Set.Iic a).encard = (k - 1 : ℕ∞) := by
    simpa [a] using hprevStat.2
  have hcurrCount :
      (balancedNegHeights f w r t ∩ Set.Iic b).encard = (k : ℕ∞) := by
    simpa [b] using hcurrStat.2
  have hab : a < b := by
    by_contra hnot
    have hba : b ≤ a := le_of_not_gt hnot
    have hsub : balancedNegHeights f w r t ∩ Set.Iic b ⊆
        balancedNegHeights f w r t ∩ Set.Iic a := by
      intro x hx
      exact ⟨hx.1, le_trans hx.2 hba⟩
    have hcard := Set.encard_mono hsub
    rw [hcurrCount, hprevCount] at hcard
    have hklt : k - 1 < k := by omega
    exact (not_le_of_gt (by exact_mod_cast hklt)) hcard
  obtain ⟨m, hm, hsg, hmb, htSplit, hbal⟩ := hcurrStat.1
  have hmS := minSign_splitCellWitness f w m Sign.minus hm hsg
  have hsplitSub : splitCell f m hmS ⊆ taggedCell f t a := by
    apply splitCell_subset_taggedCell_of_mem hmS htSplit
    rw [hmb]
    exact hab
  have hprevEq : nthBalancedNegHeight f w r t (k - 1) = (a : EReal) := by
    simpa [a] using hprevCoe.symm
  have hprevCell : balancedCell f w r t (k - 1) = taggedCell f t a := by
    unfold balancedCell
    rw [hprevEq]
    simp
  have hparent : splitCell f m hmS ⊆ balancedCell f w r t (k - 1) := by
    rw [hprevCell]
    exact hsplitSub
  exact ⟨m, hm, hsg, by simpa [b] using hmb, htSplit, hparent, hbal⟩
theorem splitCell_disjoint_of_distinct_balanced_rank_minima (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) {k : ℕ} {m n : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x)
    (hn : n ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : I, |(x : ℝ) - (n : ℝ)| < ε → f n ≤ f x)
    (hsgm : MinSign f w m Sign.minus) (hsgn : MinSign f w n Sign.minus)
    (hbalm : max (volume (splitCell f m hm ∩ Set.Iio m)).toReal
      (volume (splitCell f m hm ∩ Set.Ioi m)).toReal ≤
      (r : ℝ) * ((volume (splitCell f m hm ∩ Set.Iio m)).toReal +
        (volume (splitCell f m hm ∩ Set.Ioi m)).toReal))
    (hbaln : max (volume (splitCell f n hn ∩ Set.Iio n)).toReal
      (volume (splitCell f n hn ∩ Set.Ioi n)).toReal ≤
      (r : ℝ) * ((volume (splitCell f n hn ∩ Set.Iio n)).toReal +
        (volume (splitCell f n hn ∩ Set.Ioi n)).toReal))
    (hcardm : (balancedNegHeights f w r m ∩ Set.Iic (f m)).encard = k)
    (hcardn : (balancedNegHeights f w r n ∩ Set.Iic (f n)).encard = k)
    (hrankm : nthBalancedNegHeight f w r m k = (f m : EReal))
    (hrankn : nthBalancedNegHeight f w r n k = (f n : EReal))
    (hmn : m ≠ n) :
    Disjoint (splitCell f m hm) (splitCell f n hn) := by
  classical
  by_contra hdisj
  obtain ⟨x, hxm, hxn⟩ := Set.not_disjoint_iff.mp hdisj
  have hlocalm : IsLocalMin (fun x : I => f x) m := by
    change ∀ᶠ x : I in 𝓝 m, f m ≤ f x
    obtain ⟨ε, hε, hmin⟩ := hm.2
    filter_upwards [Metric.ball_mem_nhds m hε] with x hx
    apply hmin x
    exact_mod_cast (Metric.mem_ball.mp hx)
  have hlocaln : IsLocalMin (fun x : I => f x) n := by
    change ∀ᶠ x : I in 𝓝 n, f n ≤ f x
    obtain ⟨ε, hε, hmin⟩ := hn.2
    filter_upwards [Metric.ball_mem_nhds n hε] with x hx
    apply hmin x
    exact_mod_cast (Metric.mem_ball.mp hx)
  have hneq : f m ≠ f n := hf.2 m n
    (by exact_mod_cast hm.1.1) (by exact_mod_cast hm.1.2)
    (by exact_mod_cast hn.1.1) (by exact_mod_cast hn.1.2) hlocalm hlocaln hmn
  rcases lt_or_gt_of_ne hneq with hmnval | hnmval
  · have hsubset : splitCell f n hn ⊆
        ⋂ l ∈ Set.Iio (f m), taggedCell f m l := by
      intro z hz
      apply Set.mem_iInter₂.mpr
      intro l hl
      have hxmM : x ∈ taggedCell f m l :=
        (splitCell_subset_taggedCell_of_mem hm
          (LISPowerLaw.Proofs.BalancedCells.mem_splitCell_self f hm) hl) hxm
      have hxmN : x ∈ taggedCell f n l :=
        (splitCell_subset_taggedCell_of_mem hn
          (LISPowerLaw.Proofs.BalancedCells.mem_splitCell_self f hn)
          (lt_trans hl hmnval)) hxn
      have heqM := LISPowerLaw.Proofs.FragmentCells.taggedCell_eq_of_mem hxmM
      have heqN := LISPowerLaw.Proofs.FragmentCells.taggedCell_eq_of_mem hxmN
      have heq : taggedCell f m l = taggedCell f n l := heqM.symm.trans heqN
      have hzN := (splitCell_subset_taggedCell_of_mem hn
        (LISPowerLaw.Proofs.BalancedCells.mem_splitCell_self f hn)
        (lt_trans hl hmnval)) hz
      exact heq.symm ▸ hzN
    have hopenN : IsOpen (splitCell f n hn) := by simp [splitCell]
    have hnInM : n ∈ splitCell f m hm := by
      change n ∈ interior (⋂ l ∈ Set.Iio (f m), taggedCell f m l)
      apply mem_interior_iff_mem_nhds.mpr
      exact Filter.mem_of_superset (hopenN.mem_nhds
        (LISPowerLaw.Proofs.BalancedCells.mem_splitCell_self f hn)) hsubset
    have hsetEq := balancedNegHeights_inter_Iic_eq_of_mem_splitCell w r hsgm hm
      hbalm (LISPowerLaw.Proofs.BalancedCells.mem_splitCell_self f hm) hnInM
    have hcardn : (balancedNegHeights f w r n ∩ Set.Iic (f m)).encard = k := by
      rw [hsetEq]
      exact hcardm
    have hle : nthBalancedNegHeight f w r n k ≤ (f m : EReal) := by
      unfold nthBalancedNegHeight
      have hq : (k : ℕ∞) ≤ (balancedNegHeights f w r n ∩ Set.Iic (f m)).encard := by
        rw [hcardn]
      exact iInf_le_of_le (f m) (iInf_le_of_le hq le_rfl)
    rw [hrankn] at hle
    exact (not_le_of_gt (EReal.coe_lt_coe_iff.mpr hmnval)) hle
  · have hsubset : splitCell f m hm ⊆
        ⋂ l ∈ Set.Iio (f n), taggedCell f n l := by
      intro z hz
      apply Set.mem_iInter₂.mpr
      intro l hl
      have hxmN : x ∈ taggedCell f n l :=
        (splitCell_subset_taggedCell_of_mem hn
          (LISPowerLaw.Proofs.BalancedCells.mem_splitCell_self f hn) hl) hxn
      have hxmM : x ∈ taggedCell f m l :=
        (splitCell_subset_taggedCell_of_mem hm
          (LISPowerLaw.Proofs.BalancedCells.mem_splitCell_self f hm)
          (lt_trans hl hnmval)) hxm
      have heqN := LISPowerLaw.Proofs.FragmentCells.taggedCell_eq_of_mem hxmN
      have heqM := LISPowerLaw.Proofs.FragmentCells.taggedCell_eq_of_mem hxmM
      have heq : taggedCell f n l = taggedCell f m l := heqN.symm.trans heqM
      have hzM := (splitCell_subset_taggedCell_of_mem hm
        (LISPowerLaw.Proofs.BalancedCells.mem_splitCell_self f hm)
        (lt_trans hl hnmval)) hz
      exact heq.symm ▸ hzM
    have hopenM : IsOpen (splitCell f m hm) := by simp [splitCell]
    have hmInN : m ∈ splitCell f n hn := by
      change m ∈ interior (⋂ l ∈ Set.Iio (f n), taggedCell f n l)
      apply mem_interior_iff_mem_nhds.mpr
      exact Filter.mem_of_superset (hopenM.mem_nhds
        (LISPowerLaw.Proofs.BalancedCells.mem_splitCell_self f hm)) hsubset
    have hsetEq := balancedNegHeights_inter_Iic_eq_of_mem_splitCell w r hsgn hn
      hbaln (LISPowerLaw.Proofs.BalancedCells.mem_splitCell_self f hn) hmInN
    have hcardm' : (balancedNegHeights f w r m ∩ Set.Iic (f n)).encard = k := by
      rw [hsetEq]
      exact hcardn
    have hle : nthBalancedNegHeight f w r m k ≤ (f n : EReal) := by
      unfold nthBalancedNegHeight
      have hq : (k : ℕ∞) ≤ (balancedNegHeights f w r m ∩ Set.Iic (f n)).encard := by
        rw [hcardm']
      exact iInf_le_of_le (f n) (iInf_le_of_le hq le_rfl)
    rw [hrankm] at hle
    exact (not_le_of_gt (EReal.coe_lt_coe_iff.mpr hnmval)) hle

theorem nthBalancedNegHeight_eq_at_splitCell_minimum (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) {m t : I} {k : ℕ}
    (hsg : MinSign f w m Sign.minus)
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x)
    (hbal : max (volume (splitCell f m hm ∩ Set.Iio m)).toReal
      (volume (splitCell f m hm ∩ Set.Ioi m)).toReal ≤
      (r : ℝ) * ((volume (splitCell f m hm ∩ Set.Iio m)).toReal +
        (volume (splitCell f m hm ∩ Set.Ioi m)).toReal))
    (ht : t ∈ splitCell f m hm)
    (hrank : nthBalancedNegHeight f w r t k = (f m : EReal))
    (htFrag : t ∈ excursionFragment f (f m)) :
    nthBalancedNegHeight f w r m k = (f m : EReal) ∧
      (balancedNegHeights f w r m ∩ Set.Iic (f m)).encard = k := by
  have hstat := nthBalancedNegHeight_eq_coe f hf w r hrank htFrag
  have hsetEq := balancedNegHeights_inter_Iic_eq_of_mem_splitCell w r hsg hm hbal
    ht (LISPowerLaw.Proofs.BalancedCells.mem_splitCell_self f hm)
  have hcardm : (balancedNegHeights f w r m ∩ Set.Iic (f m)).encard = k := by
    rw [hsetEq]
    exact hstat.2
  have hupper : nthBalancedNegHeight f w r m k ≤ (f m : EReal) := by
    unfold nthBalancedNegHeight
    have hq : (k : ℕ∞) ≤ (balancedNegHeights f w r m ∩ Set.Iic (f m)).encard := by
      rw [hcardm]
    exact iInf_le_of_le (f m) (iInf_le_of_le hq le_rfl)
  have hlower : (f m : EReal) ≤ nthBalancedNegHeight f w r m k := by
    unfold nthBalancedNegHeight
    apply le_iInf
    intro c
    apply le_iInf
    intro hc
    by_contra hcm
    have hlt : c < f m := EReal.coe_lt_coe_iff.mp (lt_of_not_ge hcm)
    have htCell : t ∈ taggedCell f m c :=
      (splitCell_subset_taggedCell_of_mem hm
        (LISPowerLaw.Proofs.BalancedCells.mem_splitCell_self f hm) hlt) ht
    have hmCell : m ∈ taggedCell f m c :=
      (splitCell_subset_taggedCell_of_mem hm
        (LISPowerLaw.Proofs.BalancedCells.mem_splitCell_self f hm) hlt)
        (LISPowerLaw.Proofs.BalancedCells.mem_splitCell_self f hm)
    have htagEq : taggedCell f t c = taggedCell f m c :=
      LISPowerLaw.Proofs.FragmentCells.taggedCell_eq_of_mem htCell
    have hmTag : m ∈ taggedCell f t c := htagEq.symm ▸ hmCell
    have hsetEqC := balancedNegHeights_inter_Iic_eq_of_mem f w r hmTag
    have hqT : (k : ℕ∞) ≤ (balancedNegHeights f w r t ∩ Set.Iic c).encard := by
      rw [← hsetEqC]
      exact hc
    have hleT : nthBalancedNegHeight f w r t k ≤ (c : EReal) := by
      unfold nthBalancedNegHeight
      exact iInf_le_of_le c (iInf_le_of_le hqT le_rfl)
    rw [hrank] at hleT
    exact (not_le_of_gt (EReal.coe_lt_coe_iff.mpr hlt)) hleT
  exact ⟨le_antisymm hupper hlower, hcardm⟩

theorem splitCell_disjoint_of_witnessed_balanced_rank (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) {k : ℕ} {m n t u : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x)
    (hn : n ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : I, |(x : ℝ) - (n : ℝ)| < ε → f n ≤ f x)
    (hsgm : MinSign f w m Sign.minus) (hsgn : MinSign f w n Sign.minus)
    (hbalm : max (volume (splitCell f m hm ∩ Set.Iio m)).toReal
      (volume (splitCell f m hm ∩ Set.Ioi m)).toReal ≤
      (r : ℝ) * ((volume (splitCell f m hm ∩ Set.Iio m)).toReal +
        (volume (splitCell f m hm ∩ Set.Ioi m)).toReal))
    (hbaln : max (volume (splitCell f n hn ∩ Set.Iio n)).toReal
      (volume (splitCell f n hn ∩ Set.Ioi n)).toReal ≤
      (r : ℝ) * ((volume (splitCell f n hn ∩ Set.Iio n)).toReal +
        (volume (splitCell f n hn ∩ Set.Ioi n)).toReal))
    (ht : t ∈ splitCell f m hm) (hu : u ∈ splitCell f n hn)
    (hrankt : nthBalancedNegHeight f w r t k = (f m : EReal))
    (hranku : nthBalancedNegHeight f w r u k = (f n : EReal))
    (htFrag : t ∈ excursionFragment f (f m))
    (huFrag : u ∈ excursionFragment f (f n)) (hmn : m ≠ n) :
    Disjoint (splitCell f m hm) (splitCell f n hn) := by
  have hstatm := nthBalancedNegHeight_eq_at_splitCell_minimum f hf w r hsgm hm hbalm
    ht hrankt htFrag
  have hstatn := nthBalancedNegHeight_eq_at_splitCell_minimum f hf w r hsgn hn hbaln
    hu hranku huFrag
  exact splitCell_disjoint_of_distinct_balanced_rank_minima f hf w r hm hn hsgm hsgn
    hbalm hbaln hstatm.2 hstatn.2 hstatm.1 hstatn.1 hmn

theorem nthBalancedNegHeight_eq_of_mem_splitCell_rank (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) {m t v : I} {k : ℕ}
    (hk : 0 < k) (hsg : MinSign f w m Sign.minus)
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x)
    (hbal : max (volume (splitCell f m hm ∩ Set.Iio m)).toReal
      (volume (splitCell f m hm ∩ Set.Ioi m)).toReal ≤
      (r : ℝ) * ((volume (splitCell f m hm ∩ Set.Iio m)).toReal +
        (volume (splitCell f m hm ∩ Set.Ioi m)).toReal))
    (ht : t ∈ splitCell f m hm) (hv : v ∈ splitCell f m hm)
    (htRank : nthBalancedNegHeight f w r t k = (f m : EReal))
    (htFrag : t ∈ excursionFragment f (f m))
    (hvNotMin : ¬ IsLocalMin (fun x : I => f x) v) :
    nthBalancedNegHeight f w r v k = (f m : EReal) := by
  have hstat := nthBalancedNegHeight_eq_coe f hf w r htRank htFrag
  have hsetEq := balancedNegHeights_inter_Iic_eq_of_mem_splitCell w r hsg hm hbal ht hv
  have hcardV : (balancedNegHeights f w r v ∩ Set.Iic (f m)).encard = k := by
    rw [hsetEq]
    exact hstat.2
  have hmemV : f m ∈ balancedNegHeights f w r v := by
    have hmemT : f m ∈ balancedNegHeights f w r t ∩ Set.Iic (f m) :=
      ⟨hstat.1, le_rfl⟩
    have hmemV' : f m ∈ balancedNegHeights f w r v ∩ Set.Iic (f m) := by
      rw [← hsetEq] at hmemT
      exact hmemT
    exact hmemV'.1
  have hvInterior : v ∈ Set.Ioo (0 : I) 1 := by
    have hvS : v ∈ ⋂ l ∈ Set.Iio (f m), taggedCell f m l := interior_subset hv
    let l : ℝ := f m - 1
    have hl : l ∈ Set.Iio (f m) := by
      change l < f m
      dsimp [l]
      linarith
    have hvCell : v ∈ taggedCell f m l := Set.mem_iInter₂.1 hvS l hl
    exact (connectedComponentIn_subset _ _ hvCell).1
  have hmLocal : IsLocalMin (fun x : I => f x) m := by
    change ∀ᶠ x : I in 𝓝 m, f m ≤ f x
    obtain ⟨ε, hε, hmin⟩ := hm.2
    filter_upwards [Metric.ball_mem_nhds m hε] with x hx
    apply hmin x
    exact_mod_cast (Metric.mem_ball.mp hx)
  have hvm : v ≠ m := by
    intro heq
    subst v
    exact hvNotMin hmLocal
  have hvAbove := LISPowerLaw.Proofs.FragmentCells.splitCell_value_strict hm hf hv hvm
  have hvFrag : v ∈ excursionFragment f (f m) := ⟨hvInterior, hvAbove⟩
  have hfiniteV : (balancedNegHeights f w r v ∩ Set.Iic (f m)).Finite :=
    finite_balancedNegHeights_inter_Iic f hf w r hvFrag
  have hlower : (f m : EReal) ≤ nthBalancedNegHeight f w r v k := by
    unfold nthBalancedNegHeight
    apply le_iInf
    intro c
    apply le_iInf
    intro hc
    by_contra hcm
    have hcmR : c < f m := EReal.coe_lt_coe_iff.mp (lt_of_not_ge hcm)
    have hsub : balancedNegHeights f w r v ∩ Set.Iic c ⊆
        (balancedNegHeights f w r v ∩ Set.Iic (f m)) \ {f m} := by
      intro x hx
      refine ⟨⟨hx.1, le_trans hx.2 hcmR.le⟩, ?_⟩
      simp only [Set.mem_singleton_iff]
      exact ne_of_lt (lt_of_le_of_lt hx.2 hcmR)
    have hcard := Set.encard_mono hsub
    have hmemVT : f m ∈ balancedNegHeights f w r v ∩ Set.Iic (f m) :=
      ⟨hmemV, le_rfl⟩
    rw [Set.encard_sdiff_singleton_of_mem hmemVT, hcardV] at hcard
    have hklt : (k : ℕ∞) - 1 < k := by
      exact_mod_cast (Nat.sub_lt hk (by omega : 0 < 1))
    exact (not_le_of_gt hklt) (le_trans hc hcard)
  have hupper : nthBalancedNegHeight f w r v k ≤ (f m : EReal) := by
    unfold nthBalancedNegHeight
    have hQ : (k : ℕ∞) ≤
        (balancedNegHeights f w r v ∩ Set.Iic (f m)).encard := by rw [hcardV]
    exact iInf_le_of_le (f m) (iInf_le_of_le hQ le_rfl)
  exact le_antisymm hupper hlower



end LISPowerLaw.Proofs.BalancedCells

end
