module

public import LISPowerLaw.Proofs.BalancedPoisson.PoissonBand

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem taggedFragmentLength_pos_mem_excursionFragment (f : C(I, ℝ)) (t : I) (b : ℝ)
    (hpos : 0 < taggedFragmentLength f t b) : t ∈ excursionFragment f b := by
  have hreal : 0 < (volume (taggedCell f t b)).toReal := by
    simpa [taggedFragmentLength] using hpos
  have hmeasure : 0 < volume (taggedCell f t b) := ENNReal.toReal_pos_iff.mp hreal |>.1
  have hnonempty : (taggedCell f t b).Nonempty := by
    by_contra h
    have hempty : taggedCell f t b = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    simp [hempty] at hmeasure
  obtain ⟨v, hv⟩ := hnonempty
  exact (LISPowerLaw.Proofs.FragmentCells.mem_taggedCell_iff f t v b).mp hv
    Set.left_mem_uIcc

theorem taggedFragmentLength_jump_mem_splitCell (f : C(I, ℝ))
    (w : ℕ → Sign)
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    {m : I} (hmI : m ∈ Set.Ioo (0 : I) 1) (hsg : MinSign f w m Sign.minus)
    {t : I} (hpos : 0 < taggedFragmentLength f t (f m))
    (hjump : taggedFragmentLength f t (f m) <
      taggedFragmentLengthLeft f t (f m)) :
    t ∈ splitCell f m (minSign_splitCellWitness f w m Sign.minus hmI hsg) := by
  let hm := minSign_splitCellWitness f w m Sign.minus hmI hsg
  have ht := taggedFragmentLength_pos_mem_excursionFragment f t (f m) hpos
  let S : Set I := ⋂ l ∈ Set.Iio (f m), taggedCell f t l
  let C : Set I := taggedCell f t (f m)
  let D : Set I := S \ C
  have htC : t ∈ C := by
    change t ∈ connectedComponentIn (excursionFragment f (f m)) t
    exact mem_connectedComponentIn ht
  have hCsubset : C ⊆ S := by
    intro z hz
    apply Set.mem_iInter₂.2
    intro l hl
    exact (LISPowerLaw.Proofs.FragmentCells.taggedCell_antitone f t) hl.le hz
  have hreal : (volume C).toReal < (volume S).toReal := by
    have h := hjump
    rw [LISPowerLaw.Proofs.FragmentCells.taggedFragmentLengthLeft_eq] at h
    simpa [S, C, taggedFragmentLength] using h
  have hvol : volume C < volume S :=
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  have hCmeas : MeasurableSet C :=
    (LISPowerLaw.Proofs.FragmentCells.isOpen_taggedCell f t (f m)).measurableSet
  have hadd : volume D + volume C = volume S := by
    have h := measure_sdiff_add_inter (μ := (volume : Measure I)) S hCmeas
    rw [show S ∩ C = C from Set.inter_eq_right.mpr hCsubset] at h
    exact h
  have hDpos : 0 < volume D := by
    by_contra hnot
    have hzero : volume D = 0 := le_antisymm (le_of_not_gt hnot) bot_le
    rw [hzero, zero_add] at hadd
    exact (ne_of_lt hvol) hadd
  have hSnonempty : S.Nonempty := ⟨t, by
    apply Set.mem_iInter₂.2
    intro l hl
    change t ∈ connectedComponentIn (excursionFragment f l) t
    exact mem_connectedComponentIn ⟨ht.1, lt_trans hl ht.2⟩⟩
  have hSord : S.OrdConnected :=
    Set.ordConnected_biInter (fun l hl =>
      LISPowerLaw.Proofs.FragmentCells.ordConnected_taggedCell f t l)
  have hxchoice : ∃ x ∈ D, x ≠ sInf S ∧ x ≠ sSup S := by
    by_contra h
    have hsub : D ⊆ ({sInf S, sSup S} : Set I) := by
      intro x hx
      have hmem : x = sInf S ∨ x = sSup S := by
        by_contra hmem
        have h₁ : x ≠ sInf S := by
          intro heq
          exact hmem (Or.inl heq)
        have h₂ : x ≠ sSup S := by
          intro heq
          exact hmem (Or.inr heq)
        exact h ⟨x, hx, h₁, h₂⟩
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
    have hmeasure := measure_mono (μ := (volume : Measure I)) hsub
    have hpair : ({sInf S, sSup S} : Set I) = {sInf S} ∪ {sSup S} := by
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    have hsing_le : volume ({sInf S, sSup S} : Set I) ≤ 0 := by
      calc
        volume ({sInf S, sSup S} : Set I) = volume ({sInf S} ∪ {sSup S}) := by rw [hpair]
        _ ≤ volume ({sInf S} : Set I) + volume ({sSup S} : Set I) := measure_union_le _ _
        _ = 0 := by simp
    have hsing : volume ({sInf S, sSup S} : Set I) = 0 :=
      le_antisymm hsing_le bot_le
    have hDle : volume D ≤ 0 := hmeasure.trans_eq hsing
    exact (not_lt_of_ge hDle) hDpos
  obtain ⟨x, hxD, hxInf, hxSup⟩ := hxchoice
  have hxS : x ∈ S := hxD.1
  have hinfle : sInf S ≤ x := csInf_le (OrderBot.bddBelow S) hxS
  have hinflt : sInf S < x :=
    lt_of_le_of_ne hinfle (fun heq => hxInf heq.symm)
  have hsuple : x ≤ sSup S := le_csSup (OrderTop.bddAbove S) hxS
  have hxsup : x < sSup S := lt_of_le_of_ne hsuple hxSup
  obtain ⟨a, haS, hax⟩ := exists_lt_of_csInf_lt hSnonempty hinflt
  obtain ⟨b, hbS, hxb⟩ := exists_lt_of_lt_csSup hSnonempty hxsup
  have hab : a < b := hax.trans hxb
  have hIooS : Set.Ioo a b ⊆ S := by
    intro z hz
    apply hSord.uIcc_subset haS hbS
    exact Set.mem_uIcc_of_le hz.1.le hz.2.le
  have hxInterior : x ∈ interior S :=
    mem_interior_iff_mem_nhds.mpr <|
      Filter.mem_of_superset (Ioo_mem_nhds hax hxb) hIooS
  have hlevel {z : I} (hz : z ∈ S) : f m ≤ f z := by
    by_contra hnot
    have hlt : f z < f m := lt_of_not_ge hnot
    let l : ℝ := (f z + f m) / 2
    have hl : l < f m := by dsimp [l]; linarith
    have hzcell : z ∈ taggedCell f t l := Set.mem_iInter₂.1 hz l hl
    have hzfrag := connectedComponentIn_subset _ _ hzcell
    have hzlevel : l < f z := hzfrag.2
    dsimp [l] at hzlevel
    linarith
  have hnotSubset : ¬ Set.uIcc t x ⊆ excursionFragment f (f m) := by
    intro hsub
    exact hxD.2 ((LISPowerLaw.Proofs.FragmentCells.mem_taggedCell_iff f t x (f m)).2 hsub)
  obtain ⟨y, hy, hyNot⟩ := Set.not_subset.mp hnotSubset
  have hyS : y ∈ S := hSord.uIcc_subset (by
    apply Set.mem_iInter₂.2
    intro l hl
    exact (LISPowerLaw.Proofs.FragmentCells.taggedCell_antitone f t) hl.le htC) hxS hy
  have hysign : y ∈ Set.Ioo (0 : I) 1 := by
    have hycell : y ∈ taggedCell f t (f m - 1) :=
      Set.mem_iInter₂.1 hyS (f m - 1) (sub_lt_self _ (by norm_num))
    exact (connectedComponentIn_subset _ _ hycell).1
  have hyge : f m ≤ f y := hlevel hyS
  have hyle : f y ≤ f m := by
    by_contra h
    exact hyNot ⟨hysign, lt_of_not_ge h⟩
  have hyval : f y = f m := le_antisymm hyle hyge
  have hyLocal : IsLocalMin (fun z : I => f z) y := by
    by_cases hyx : y = x
    · subst y
      change ∀ᶠ z : I in 𝓝 x, f x ≤ f z
      filter_upwards [mem_interior_iff_mem_nhds.mp hxInterior] with z hz
      rw [hyval]
      exact hlevel hz
    · by_cases hyt : y = t
      · subst y
        exact False.elim (hyNot ht)
      · rcases le_total t x with htx | hxt
        · have hycc : t ≤ y ∧ y ≤ x := by
            simpa [Set.uIcc_of_le htx] using hy
          have hty : t < y := lt_of_le_of_ne hycc.1 (Ne.symm hyt)
          have hyx' : y < x := lt_of_le_of_ne hycc.2 hyx
          obtain ⟨a', ha'⟩ := exists_between hty
          obtain ⟨b', hb'⟩ := exists_between hyx'
          have hIoo : Set.Ioo a' b' ∈ 𝓝 y := Ioo_mem_nhds ha'.2 hb'.1
          have hsub : Set.Ioo a' b' ⊆ {z : I | f y ≤ f z} := by
            intro z hz
            have hzIcc : z ∈ Set.Icc t x :=
              ⟨(ha'.1.trans hz.1).le, (hz.2.trans hb'.2).le⟩
            have hzS := hSord.uIcc_subset
              (show t ∈ S from Set.mem_iInter₂.2 (fun l hl =>
                (LISPowerLaw.Proofs.FragmentCells.taggedCell_antitone f t) hl.le htC))
              hxS (by simpa [Set.uIcc_of_le htx] using hzIcc)
            exact (by rw [hyval]; exact hlevel hzS)
          change ∀ᶠ z : I in 𝓝 y, f y ≤ f z
          exact Filter.mem_of_superset hIoo hsub
        · have hycc : x ≤ y ∧ y ≤ t := by
            have hy' : y ∈ Set.uIcc x t := by simpa [Set.uIcc_comm] using hy
            simpa [Set.uIcc_of_le hxt] using hy'
          have hxy : x < y := lt_of_le_of_ne hycc.1 (Ne.symm hyx)
          have hyt' : y < t := lt_of_le_of_ne hycc.2 hyt
          obtain ⟨a', ha'⟩ := exists_between hxy
          obtain ⟨b', hb'⟩ := exists_between hyt'
          have hIoo : Set.Ioo a' b' ∈ 𝓝 y := Ioo_mem_nhds ha'.2 hb'.1
          have hsub : Set.Ioo a' b' ⊆ {z : I | f y ≤ f z} := by
            intro z hz
            have hzIcc : z ∈ Set.Icc x t :=
              ⟨(ha'.1.trans hz.1).le, (hz.2.trans hb'.2).le⟩
            have hzU' : z ∈ Set.uIcc x t := by
              simpa [Set.uIcc_of_le hxt] using hzIcc
            have hzU : z ∈ Set.uIcc t x := by
              simpa [Set.uIcc_comm] using hzU'
            have hzS := hSord.uIcc_subset
              (show t ∈ S from Set.mem_iInter₂.2 (fun l hl =>
                (LISPowerLaw.Proofs.FragmentCells.taggedCell_antitone f t) hl.le htC))
              hxS hzU
            exact (by rw [hyval]; exact hlevel hzS)
          change ∀ᶠ z : I in 𝓝 y, f y ≤ f z
          exact Filter.mem_of_superset hIoo hsub
  have hmLocalMin : IsLocalMin (fun z : I => f z) m := by
    change ∀ᶠ z : I in 𝓝 m, f m ≤ f z
    obtain ⟨ε, hε, hweak⟩ := hm.2
    filter_upwards [Metric.ball_mem_nhds m hε] with z hz
    have hz' : |(z : ℝ) - (m : ℝ)| < ε := by
      have hdist : dist (z : I) m = dist (z : ℝ) (m : ℝ) := rfl
      change dist (z : I) m < ε at hz
      rw [hdist, Real.dist_eq] at hz
      exact hz
    exact hweak z hz'
  have hyEqM : y = m := by
    by_contra hneq
    have hneqHeight := hf.2 m y (by exact_mod_cast hm.1.1) (by exact_mod_cast hm.1.2)
      (by exact_mod_cast hysign.1) (by exact_mod_cast hysign.2) hmLocalMin hyLocal
      (Ne.symm hneq)
    exact hneqHeight hyval.symm
  subst y
  have hmbetween : m ∈ Set.uIcc t x := hy
  have hparentCells : C ⊆ ⋂ l ∈ Set.Iio (f m), taggedCell f m l := by
    intro z hz
    apply Set.mem_iInter₂.2
    intro l hl
    have hzLow : z ∈ taggedCell f t l :=
      (LISPowerLaw.Proofs.FragmentCells.taggedCell_antitone f t) hl.le hz
    have htmLow : t ∈ taggedCell f m l := by
      apply (LISPowerLaw.Proofs.FragmentCells.mem_taggedCell_iff f m t l).2
      intro q hq
      have hqParent : q ∈ S :=
        hSord.uIcc_subset
          (show t ∈ S from Set.mem_iInter₂.2 (fun l' hl' =>
            (LISPowerLaw.Proofs.FragmentCells.taggedCell_antitone f t) hl'.le htC))
          hxS ((Set.uIcc_subset_uIcc hmbetween Set.left_mem_uIcc) hq)
      have hqInterior : q ∈ Set.Ioo (0 : I) 1 := by
        have hqCell : q ∈ taggedCell f t (f m - 1) :=
          Set.mem_iInter₂.1 hqParent (f m - 1) (sub_lt_self _ (by norm_num))
        exact (connectedComponentIn_subset _ _ hqCell).1
      exact ⟨hqInterior, lt_of_lt_of_le hl (hlevel hqParent)⟩
    have hEq := LISPowerLaw.Proofs.FragmentCells.taggedCell_eq_of_mem htmLow
    rw [← hEq]
    exact hzLow
  have hopenC : IsOpen C :=
    LISPowerLaw.Proofs.FragmentCells.isOpen_taggedCell f t (f m)
  change t ∈ interior (⋂ l ∈ Set.Iio (f m), taggedCell f m l)
  apply mem_interior_iff_mem_nhds.mpr
  exact Filter.mem_of_superset (hopenC.mem_nhds htC) hparentCells

theorem taggedFragmentLength_jump_mem_balancedNegHeights (f : C(I, ℝ))
    (w : ℕ → Sign)
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (t : I) {b : ℝ}
    (hb : b ∈ branchingHeights f w Sign.minus)
    (hb0 : 0 < taggedFragmentLength f t b)
    (hjump : taggedFragmentLength f t b < taggedFragmentLengthLeft f t b)
    (hlo : -Real.log (r : ℝ) ≤
      Real.log (taggedFragmentLengthLeft f t b) - Real.log (taggedFragmentLength f t b))
    (hhi : Real.log (taggedFragmentLengthLeft f t b) -
      Real.log (taggedFragmentLength f t b) ≤ -Real.log (1 - (r : ℝ))) :
    b ∈ balancedNegHeights f w r t := by
  have hb' : ∃ m : I, m ∈ Set.Ioo (0 : I) 1 ∧
      MinSign f w m Sign.minus ∧ f m = b := by
    simpa [branchingHeights] using hb
  obtain ⟨m, hm, hsg, hmb⟩ := hb'
  subst b
  have htsplit := taggedFragmentLength_jump_mem_splitCell f w hf hm hsg hb0 hjump
  have htm : t ≠ m := by
    intro heq
    have hlt := taggedFragmentLength_pos_height_lt_value f t (f m) hb0
    rw [heq] at hlt
    exact (lt_irrefl (f m)) hlt
  exact balancedNegHeights_of_splitCell_logBand f w hf r hm hsg htsplit htm hb0 hlo hhi

theorem taggedMarkedJumpWindowSource_data (f : C(I, ℝ)) (w : ℕ → Sign)
    (t : I) (r : Set.Ioo (1 / 2 : ℝ) 1) (u : ℝ≥0)
    (x : {x : ℝ × Sign // 0 < x.1 ∧ x.1 ∈ branchingHeights f w x.2 ∧
      0 < taggedFragmentLength f t x.1 ∧
      taggedFragmentLength f t x.1 < taggedFragmentLengthLeft f t x.1})
    (hx : x ∈ taggedMarkedJumpWindowSource f w t r u) :
    x.1.2 = Sign.minus ∧
      -Real.log (r : ℝ) ≤
        Real.log (taggedFragmentLengthLeft f t x.1.1) -
          Real.log (taggedFragmentLength f t x.1.1) ∧
      Real.log (taggedFragmentLengthLeft f t x.1.1) -
        Real.log (taggedFragmentLength f t x.1.1) ≤ -Real.log (1 - (r : ℝ)) := by
  have hx' := hx
  simp only [taggedMarkedJumpWindowSource, Set.mem_preimage, Set.mem_prod,
    Set.mem_Iic, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hx'
  exact ⟨hx'.2.2, hx'.2.1.1, hx'.2.1.2⟩

end LISPowerLaw.Proofs.BalancedPoisson

end
