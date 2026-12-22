module

public import Mathlib
public import LISPowerLaw.Proofs.BalancedCells.SurvivalInduction
public import LISPowerLaw.Proofs.BalancedCells.SurvivalInduction.NonlocalSurvivors
public import LISPowerLaw.Proofs.BalancedCells.DiscardTransfer

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal
def IsSurvivingBalancedRankSplitMinimum (f : C(I, ℝ)) (w : ℕ → Sign)
    (η : I → Set I) (r : Set.Ioo (1 / 2 : ℝ) 1) (k : ℕ) (m : I) : Prop :=
  ∃ hm : m ∈ Set.Ioo (0 : I) 1,
    ∃ hsg : MinSign f w m Sign.minus,
    (max (volume (splitCell f m
        (minSign_splitCellWitness f w m Sign.minus hm hsg) ∩ Set.Iio m)).toReal
      (volume (splitCell f m
        (minSign_splitCellWitness f w m Sign.minus hm hsg) ∩ Set.Ioi m)).toReal ≤
      (r : ℝ) * ((volume (splitCell f m
        (minSign_splitCellWitness f w m Sign.minus hm hsg) ∩ Set.Iio m)).toReal +
        (volume (splitCell f m
        (minSign_splitCellWitness f w m Sign.minus hm hsg) ∩ Set.Ioi m)).toReal)) ∧
    ∃ t : I,
      t ∈ splitCell f m (minSign_splitCellWitness f w m Sign.minus hm hsg) ∧
      nthBalancedNegHeight f w r t k = (f m : EReal) ∧
      t ∈ excursionFragment f (f m) ∧
      ¬ IsLocalMin (fun x : I => f x) t ∧
      NotDiscardedUpTo f w η r t k
theorem countable_survivingBalancedRankSplitMinima (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (η : I → Set I) (r : Set.Ioo (1 / 2 : ℝ) 1) (k : ℕ) :
    {m : I | IsSurvivingBalancedRankSplitMinimum f w η r k m}.Countable := by
  have hsub : {m : I | IsSurvivingBalancedRankSplitMinimum f w η r k m} ⊆
      {m : I | m ∈ Set.Ioo (0 : I) 1 ∧ IsLocalMin (fun x : I => f x) m} := by
    intro m hm
    rcases hm with ⟨hm, hsg, _hbal, _t, _ht, _hrank, _hfrag, _hnonmin, _hsurvives⟩
    refine ⟨hm, ?_⟩
    change ∀ᶠ x : I in 𝓝 m, f m ≤ f x
    obtain ⟨ε, hε, hmin⟩ :=
      (minSign_splitCellWitness f w m Sign.minus hm hsg).2
    filter_upwards [Metric.ball_mem_nhds m hε] with x hx
    apply hmin x
    exact_mod_cast (Metric.mem_ball.mp hx)
  exact Set.Countable.mono hsub (countable_interior_localMinima f hf)
noncomputable def survivingBalancedRankSplitCell (f : C(I, ℝ)) (w : ℕ → Sign)
    (η : I → Set I) (r : Set.Ioo (1 / 2 : ℝ) 1) (k : ℕ)
    (m : {m : I // IsSurvivingBalancedRankSplitMinimum f w η r k m}) : Set I :=
  splitCell f m.val (minSign_splitCellWitness f w m.val Sign.minus
    (Classical.choose m.property) (Classical.choose (Classical.choose_spec m.property)))
theorem pairwise_disjoint_survivingBalancedRankSplitCells (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (η : I → Set I) (r : Set.Ioo (1 / 2 : ℝ) 1) (k : ℕ) :
    Pairwise (fun i j : {m : I // IsSurvivingBalancedRankSplitMinimum f w η r k m} =>
      Disjoint (survivingBalancedRankSplitCell f w η r k i)
        (survivingBalancedRankSplitCell f w η r k j)) := by
  classical
  intro i j hij
  rcases i.property with ⟨hmi, hsgi, hbali, ti, hti, hranki, hfragi, _hnmi, _hsurvi⟩
  rcases j.property with ⟨hmj, hsgj, hbalj, tj, htj, hrankj, hfragj, _hnmj, _hsurvj⟩
  let hmiS := minSign_splitCellWitness f w i.val Sign.minus hmi hsgi
  let hmjS := minSign_splitCellWitness f w j.val Sign.minus hmj hsgj
  have hmiCell : survivingBalancedRankSplitCell f w η r k i = splitCell f i.val hmiS := by
    simp [survivingBalancedRankSplitCell]
  have hmjCell : survivingBalancedRankSplitCell f w η r k j = splitCell f j.val hmjS := by
    simp [survivingBalancedRankSplitCell]
  have hval : i.val ≠ j.val := by
    intro heq
    exact hij (Subtype.ext heq)
  rw [hmiCell, hmjCell]
  exact splitCell_disjoint_of_witnessed_balanced_rank f hf w r hmiS hmjS hsgi hsgj
    hbali hbalj hti htj hranki hrankj hfragi hfragj hval
theorem subset_iUnion_survivingBalancedRankSplitCells_of_finite_nth (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (η : I → Set I) (r : Set.Ioo (1 / 2 : ℝ) 1)
    {k : ℕ} (hk : 0 < k) (E : Set I)
    (hfinite : ∀ t ∈ E, nthBalancedNegHeight f w r t k < ⊤)
    (hnotmin : ∀ t ∈ E, ¬ IsLocalMin (fun x : I => f x) t)
    (hnotdiscarded : ∀ t ∈ E, NotDiscardedUpTo f w η r t k) :
    E ⊆ ⋃ m : {m : I // IsSurvivingBalancedRankSplitMinimum f w η r k m},
      survivingBalancedRankSplitCell f w η r k m := by
  classical
  intro t ht
  have htfinite : nthBalancedNegHeight f w r t k ≠ ⊤ := ne_of_lt (hfinite t ht)
  have htfrag := nth_mem_excursionFragment_of_not_localMin f hf w r hk
    (hnotmin t ht) htfinite
  have hbot := nthBalancedNegHeight_ne_bot_of_pos f w r t hk
  have hcoe : nthBalancedNegHeight f w r t k =
      ((nthBalancedNegHeight f w r t k).toReal : EReal) :=
    (EReal.coe_toReal htfinite hbot).symm
  have hstat := nthBalancedNegHeight_eq_coe f hf w r hcoe htfrag
  rcases hstat.1 with ⟨m, hm, hsg, hmb, htSplit, hbal⟩
  have hrank : nthBalancedNegHeight f w r t k = (f m : EReal) := by
    rw [hmb]
    exact hcoe
  have hprop : IsSurvivingBalancedRankSplitMinimum f w η r k m := by
    refine ⟨hm, hsg, hbal, t, htSplit, hrank, ?_, hnotmin t ht, hnotdiscarded t ht⟩
    simpa [hmb] using htfrag
  let i : {m : I // IsSurvivingBalancedRankSplitMinimum f w η r k m} := ⟨m, hprop⟩
  have hmem : t ∈ survivingBalancedRankSplitCell f w η r k i := by
    simp [survivingBalancedRankSplitCell, i]
    exact htSplit
  exact Set.mem_iUnion.mpr ⟨i, hmem⟩

theorem survivingBalancedRankSplitCell_subset_previousSurvivors (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (η : I → Set I) (hη : IsDiscardingRule f w η)
    (r : Set.Ioo (1 / 2 : ℝ) 1) {k : ℕ} (hk : 0 < k)
    (i : {m : I // IsSurvivingBalancedRankSplitMinimum f w η r (k + 1) m}) :
    survivingBalancedRankSplitCell f w η r (k + 1) i ⊆
      {v : I | NotDiscardedUpTo f w η r v k ∧
        nthBalancedNegHeight f w r v k < ⊤} := by
  classical
  rcases i.property with
    ⟨hm, hsg, hbal, t, htSplit, hrank, htFrag, htNotMin, htSurvives⟩
  let hmS := minSign_splitCellWitness f w i.val Sign.minus hm hsg
  have hfinite : nthBalancedNegHeight f w r t (k + 1) ≠ ⊤ := by
    intro heq
    rw [hrank] at heq
    exact EReal.coe_ne_top (f i.val) heq
  obtain ⟨m', hm', hsg', hmb', htSplit', hparent, _hbal'⟩ :=
    exists_split_parent_of_nth_balancedCell f hf w r (t := t) (k := k + 1)
      (by omega) htNotMin hfinite
  let hm'S := minSign_splitCellWitness f w m' Sign.minus hm' hsg'
  have hval : f m' = f i.val := by
    rw [hmb', hrank]
    simp
  have hlocal : IsLocalMin (fun x : I => f x) i.val := by
    change ∀ᶠ x : I in 𝓝 i.val, f i.val ≤ f x
    obtain ⟨ε, hε, hmin⟩ := hmS.2
    filter_upwards [Metric.ball_mem_nhds i.val hε] with x hx
    apply hmin x
    exact_mod_cast (Metric.mem_ball.mp hx)
  have hlocal' : IsLocalMin (fun x : I => f x) m' := by
    change ∀ᶠ x : I in 𝓝 m', f m' ≤ f x
    obtain ⟨ε, hε, hmin⟩ := hm'S.2
    filter_upwards [Metric.ball_mem_nhds m' hε] with x hx
    apply hmin x
    exact_mod_cast (Metric.mem_ball.mp hx)
  have hmEq : m' = i.val := by
    by_contra hne
    have hneq := hf.2 i.val m' (by exact_mod_cast hm.1) (by exact_mod_cast hm.2)
      (by exact_mod_cast hm'.1) (by exact_mod_cast hm'.2) hlocal hlocal'
      (by intro heq; exact hne heq.symm)
    exact hneq hval.symm
  have hcellEq : splitCell f i.val hmS = splitCell f m' hm'S := by
    subst m'
    rfl
  have hparent' : survivingBalancedRankSplitCell f w η r (k + 1) i ⊆
      balancedCell f w r t k := by
    have hiCell : survivingBalancedRankSplitCell f w η r (k + 1) i = splitCell f i.val hmS := by
      simp [survivingBalancedRankSplitCell]
    rw [hiCell, hcellEq]
    exact hparent
  intro v hv
  have hvParent : v ∈ balancedCell f w r t k := hparent' hv
  have hndt : NotDiscardedUpTo f w η r t k :=
    notDiscardedUpTo_mono_index f w η r (by omega) htSurvives
  have hndv := notDiscardedUpTo_of_mem_balancedCell f hf w η hη r hvParent hndt
  have hrankv := nthBalancedNegHeight_eq_of_mem_balancedCell f hf w r hvParent
  have htop : nthBalancedNegHeight f w r v k < ⊤ := by
    rw [hrankv]
    have hprev : nthBalancedNegHeight f w r t k ≤ nthBalancedNegHeight f w r t (k + 1) :=
      nthBalancedNegHeight_mono_index f w r t (by omega)
    rw [hrank] at hprev
    exact lt_of_le_of_lt hprev (EReal.coe_lt_top (f i.val))
  exact ⟨hndv, htop⟩

theorem volume_survivors_succ_le_of_pos (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (η : I → Set I) (hη : IsDiscardingRule f w η)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (k : ℕ) :
    volume {t : I | NotDiscardedUpTo f w η r t (k + 1) ∧
      nthBalancedNegHeight f w r t (k + 1) < ⊤} ≤
      ENNReal.ofReal (r : ℝ) *
        volume {t : I | NotDiscardedUpTo f w η r t k ∧
          nthBalancedNegHeight f w r t k < ⊤} := by
  classical
  let E : ℕ → Set I := fun j => {t : I | NotDiscardedUpTo f w η r t j ∧
    nthBalancedNegHeight f w r t j < ⊤}
  let M : Set I := {t : I | t ∈ Set.Ioo (0 : I) 1 ∧
    IsLocalMin (fun x : I => f x) t}
  let Z : Set I := M ∪ ({(0 : I)} ∪ {(1 : I)})
  have hMzero : volume M = 0 := by
    simpa [M] using volume_interior_localMinima_eq_zero f hf
  have hendzero : volume ({(0 : I)} ∪ {(1 : I)}) = 0 := by
    apply le_antisymm
    · calc
      volume ({(0 : I)} ∪ {(1 : I)}) ≤ volume {(0 : I)} + volume {(1 : I)} :=
        measure_union_le _ _
      _ = 0 := by simp [measure_singleton]
    · exact bot_le
  have hZzero : volume Z = 0 := by
    apply le_antisymm
    · calc
      volume Z ≤ volume M + volume ({(0 : I)} ∪ {(1 : I)}) := by
        exact measure_union_le _ _
      _ = 0 := by rw [hMzero, hendzero]; simp
    · exact bot_le
  have hlocalSub : {t : I | IsLocalMin (fun x : I => f x) t} ⊆ Z := by
    intro t ht
    by_cases ht0 : (0 : I) < t
    · by_cases ht1 : t < (1 : I)
      · exact Or.inl ⟨⟨ht0, ht1⟩, ht⟩
      · have htEq : t = 1 := le_antisymm le_top (le_of_not_gt ht1)
        exact Or.inr (Or.inr (Set.mem_singleton_iff.mpr htEq))
    · have htEq : t = 0 := le_antisymm (le_of_not_gt ht0) bot_le
      exact Or.inr (Or.inl (Set.mem_singleton_iff.mpr htEq))
  let E' : Set I := E (k + 1) \ Z
  have hcover : E' ⊆ ⋃ i :
      {m : I // IsSurvivingBalancedRankSplitMinimum f w η r (k + 1) m},
      survivingBalancedRankSplitCell f w η r (k + 1) i := by
    apply subset_iUnion_survivingBalancedRankSplitCells_of_finite_nth f hf w η r
      (Nat.succ_pos k) E'
    · intro t ht
      exact (ht.1.2)
    · intro t ht hmin
      have htZ : t ∈ Z := hlocalSub hmin
      exact ht.2 htZ
    · intro t ht
      exact ht.1.1
  let ι := {m : I // IsSurvivingBalancedRankSplitMinimum f w η r (k + 1) m}
  let C : ι → Set I := fun i => survivingBalancedRankSplitCell f w η r (k + 1) i
  have hcount : Countable ι :=
    (countable_survivingBalancedRankSplitMinima f hf w η r (k + 1)).to_subtype
  have hdisj : Pairwise (fun i j : ι => Disjoint (C i) (C j)) := by
    intro i j hij
    exact pairwise_disjoint_survivingBalancedRankSplitCells f hf w η r (k + 1) hij
  have hmeas : ∀ i : ι, MeasurableSet (C i) := by
    intro i
    simp only [C, survivingBalancedRankSplitCell, splitCell]
    exact isOpen_interior.measurableSet
  have hslice : ∀ i : ι, volume (E' ∩ C i) ≤ ENNReal.ofReal (r : ℝ) * volume (C i) := by
    intro i
    rcases i.property with
      ⟨hm, hsg, hbal, t, htSplit, hrank, htFrag, htNotMin, htSurvives⟩
    let hmS := minSign_splitCellWitness f w i.val Sign.minus hm hsg
    have hsubset : E' ∩ C i ⊆
        {v : I | NotDiscardedUpTo f w η r v (k + 1) ∧ v ∈ splitCell f i.val hmS ∧
          ¬ IsLocalMin (fun x : I => f x) v} := by
      intro v hv
      have hvE : v ∈ E (k + 1) := hv.1.1
      have hvnotZ : v ∉ Z := hv.1.2
      have hvnotmin : ¬ IsLocalMin (fun x : I => f x) v := fun hlocal =>
        hvnotZ (hlocalSub hlocal)
      have hvcell : v ∈ splitCell f i.val hmS := by
        simpa [C, survivingBalancedRankSplitCell, hmS] using hv.2
      exact ⟨hvE.1, hvcell, hvnotmin⟩
    have hlocalBound := volume_nonlocal_survivors_in_balancedSplit_le f hf w η hη r
      (Nat.succ_pos k) hm hsg hbal htSplit hrank htFrag
    have hconvert : ENNReal.ofReal ((r : ℝ) * (volume (splitCell f i.val hmS)).toReal) =
        ENNReal.ofReal (r : ℝ) * volume (splitCell f i.val hmS) := by
      rw [ENNReal.ofReal_mul (le_of_lt (lt_trans (by norm_num : 0 < (1 / 2 : ℝ)) r.2.1))]
      rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    calc
      volume (E' ∩ C i) ≤
          volume {v : I | NotDiscardedUpTo f w η r v (k + 1) ∧
            v ∈ splitCell f i.val hmS ∧ ¬ IsLocalMin (fun x : I => f x) v} :=
        measure_mono hsubset
      _ ≤ ENNReal.ofReal ((r : ℝ) * (volume (splitCell f i.val hmS)).toReal) := hlocalBound
      _ = ENNReal.ofReal (r : ℝ) * volume (splitCell f i.val hmS) := hconvert
      _ = ENNReal.ofReal (r : ℝ) * volume (C i) := by simp [C, survivingBalancedRankSplitCell]
  have hparent : ⋃ i : ι, C i ⊆ E k := by
    intro v hv
    obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp hv
    by_cases hk0 : k = 0
    · have hzero := survivorEvent_zero_eq_univ f w η r
      have hvzero : v ∈ {t : I | NotDiscardedUpTo f w η r t 0 ∧
          nthBalancedNegHeight f w r t 0 < ⊤} := by
        rw [hzero]
        exact Set.mem_univ v
      simpa [E, hk0] using hvzero
    · exact survivingBalancedRankSplitCell_subset_previousSurvivors f hf w η hη r
        (Nat.pos_of_ne_zero hk0) i hvi
  have hsum := volume_le_mul_of_disjoint_cell_cover (ENNReal.ofReal (r : ℝ)) E' (E k) C
    hcover hdisj hmeas hslice hparent
  have hEsub : E (k + 1) ⊆ E' ∪ Z := by
    intro t ht
    by_cases htZ : t ∈ Z
    · exact Or.inr htZ
    · exact Or.inl ⟨ht, htZ⟩
  calc
    volume (E (k + 1)) ≤ volume (E' ∪ Z) := measure_mono hEsub
    _ ≤ volume E' + volume Z := measure_union_le _ _
    _ = volume E' := by rw [hZzero, add_zero]
    _ ≤ ENNReal.ofReal (r : ℝ) * volume (E k) := hsum

theorem volume_notDiscardedUpTo_le (f : C(I, ℝ)) (w : ℕ → Sign) (η : I → Set I)
    (hη : IsDiscardingRule f w η)
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (k : ℕ) :
    volume {t : I | NotDiscardedUpTo f w η r t k ∧
      nthBalancedNegHeight f w r t k < ⊤} ≤ ENNReal.ofReal ((r : ℝ) ^ k) := by
  induction k with
  | zero =>
      exact volume_notDiscardedUpTo_le_zero f w η r
  | succ k ih =>
      calc
        volume {t : I | NotDiscardedUpTo f w η r t (k + 1) ∧
            nthBalancedNegHeight f w r t (k + 1) < ⊤} ≤
            ENNReal.ofReal (r : ℝ) *
              volume {t : I | NotDiscardedUpTo f w η r t k ∧
                nthBalancedNegHeight f w r t k < ⊤} :=
          volume_survivors_succ_le_of_pos f hf w η hη r k
        _ ≤ ENNReal.ofReal (r : ℝ) * ENNReal.ofReal ((r : ℝ) ^ k) := by gcongr
        _ = ENNReal.ofReal ((r : ℝ) ^ (k + 1)) := by
          calc
            ENNReal.ofReal (r : ℝ) * ENNReal.ofReal ((r : ℝ) ^ k) =
                ENNReal.ofReal ((r : ℝ) ^ k) * ENNReal.ofReal (r : ℝ) := by ring
            _ = ENNReal.ofReal ((r : ℝ) ^ k * (r : ℝ)) :=
              (ENNReal.ofReal_mul
                (pow_nonneg (le_trans (by norm_num : 0 ≤ (1 / 2 : ℝ))
                  (le_of_lt r.2.1)) k)).symm
            _ = ENNReal.ofReal ((r : ℝ) ^ (k + 1)) := by rw [pow_succ]

end LISPowerLaw.Proofs.BalancedCells

end
