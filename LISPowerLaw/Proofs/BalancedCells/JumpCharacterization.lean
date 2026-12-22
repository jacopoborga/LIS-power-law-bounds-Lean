module

public import Mathlib
public import LISPowerLaw.Proofs.FragmentCells.Core
public import LISPowerLaw.Proofs.BalancedCells.SurvivalGeometry
public import LISPowerLaw.Proofs.BalancedCells.GridCover

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem mem_splitCell_of_taggedFragment_jump (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    {t m : I} {b : ℝ} (hm : m ∈ Set.Ioo (0 : I) 1)
    (w : ℕ → Sign) (hsg : MinSign f w m Sign.minus) (hmb : f m = b)
    (hF : 0 < taggedFragmentLength f t b)
    (hjump : taggedFragmentLength f t b < taggedFragmentLengthLeft f t b) :
    t ∈ splitCell f m (minSign_splitCellWitness f w m
      Sign.minus hm hsg) := by
  classical
  let S : Set I := ⋂ l ∈ Set.Iio b, taggedCell f t l
  have htFrag : t ∈ excursionFragment f b := by
    have hne : (taggedCell f t b).Nonempty := by
      by_contra hne
      have hempty : taggedCell f t b = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hzero : taggedFragmentLength f t b = 0 := by
        unfold taggedFragmentLength
        rw [hempty]
        simp
      rw [hzero] at hF
      exact (lt_irrefl 0) hF
    change (connectedComponentIn (excursionFragment f b) t).Nonempty at hne
    exact connectedComponentIn_nonempty_iff.mp hne
  have htCell : t ∈ taggedCell f t b := by
    change t ∈ connectedComponentIn (excursionFragment f b) t
    exact mem_connectedComponentIn htFrag
  have htS : t ∈ S := by
    apply Set.mem_iInter₂.mpr
    intro l hl
    exact (LISPowerLaw.Proofs.FragmentCells.taggedCell_antitone f t) hl.le htCell
  have hSord : S.OrdConnected := by
    dsimp [S]
    exact Set.ordConnected_biInter fun l _ =>
      LISPowerLaw.Proofs.FragmentCells.ordConnected_taggedCell f t l
  have hL : taggedFragmentLengthLeft f t b = (volume S).toReal := by
    rw [LISPowerLaw.Proofs.FragmentCells.taggedFragmentLengthLeft_eq]
  have hFvol : taggedFragmentLength f t b = (volume (taggedCell f t b)).toReal := rfl
  have hvolInterior : volume (interior S) = volume S := by
    let a : I := sInf S
    let c : I := sSup S
    have hinner : Set.Ioo a c ⊆ S := by
      intro z hz
      obtain ⟨u, hu, huz⟩ := (sInf_lt_iff (s := S)).1 hz.1
      obtain ⟨v, hv, hzv⟩ := (lt_sSup_iff (s := S)).1 hz.2
      exact hSord.out hu hv (Set.mem_Icc.mpr ⟨le_of_lt huz, le_of_lt hzv⟩)
    have hinnerInt : Set.Ioo a c ⊆ interior S := by
      intro z hz
      exact (interior_maximal hinner isOpen_Ioo) hz
    have hvolS : volume S = ENNReal.ofReal ((c : ℝ) - (a : ℝ)) :=
      volume_ordConnected_eq_interval ⟨t, htS⟩ hSord
    have hvolIoo : volume (Set.Ioo a c) = ENNReal.ofReal ((c : ℝ) - (a : ℝ)) :=
      unitInterval.volume_Ioo a c
    apply le_antisymm (measure_mono interior_subset)
    calc
      volume S = volume (Set.Ioo a c) := hvolS.trans hvolIoo.symm
      _ ≤ volume (interior S) := measure_mono hinnerInt
  have hnotSub : ¬ interior S \ taggedCell f t b ⊆ ({m} : Set I) := by
    intro hsub
    have hSsub : interior S ⊆ taggedCell f t b ∪ {m} := by
      intro z hz
      by_cases hzc : z ∈ taggedCell f t b
      · exact Or.inl hzc
      · exact Or.inr (hsub ⟨hz, hzc⟩)
    have hvolLe : volume (interior S) ≤ volume (taggedCell f t b) := by
      calc
        volume (interior S) ≤ volume (taggedCell f t b ∪ {m}) := measure_mono hSsub
        _ ≤ volume (taggedCell f t b) + volume ({m} : Set I) := measure_union_le _ _
        _ = volume (taggedCell f t b) := by simp [measure_singleton]
    have hrealLe : (volume S).toReal ≤ (volume (taggedCell f t b)).toReal := by
      rw [← hvolInterior]
      exact ENNReal.toReal_mono (measure_ne_top _ _) hvolLe
    have : taggedFragmentLengthLeft f t b ≤ taggedFragmentLength f t b := by
      rw [hL, hFvol]
      exact hrealLe
    exact (not_lt_of_ge this) hjump
  obtain ⟨x, hxS, hxCell, hxm⟩ :
      ∃ x : I, x ∈ interior S ∧ x ∉ taggedCell f t b ∧ x ≠ m := by
    by_contra hnone
    apply hnotSub
    intro z hz
    by_contra hzm
    apply hnone
    exact ⟨z, hz.1, hz.2, by simpa [Set.mem_singleton_iff] using hzm⟩
  have hxS' : x ∈ S := interior_subset hxS
  have hxI : x ∈ Set.Ioo (0 : I) 1 := by
    have htag : x ∈ taggedCell f t (b - 1) :=
      Set.mem_iInter₂.1 hxS' (b - 1) (by exact sub_lt_self _ (by norm_num))
    exact (connectedComponentIn_subset _ _ htag).1
  have hxge : b ≤ f x := by
    by_contra hn
    let l : ℝ := (f x + b) / 2
    have hl : l < b := by dsimp [l]; linarith
    have htag : x ∈ taggedCell f t l := Set.mem_iInter₂.1 hxS' l hl
    have hxFrag := connectedComponentIn_subset _ _ htag
    exact (not_lt_of_ge (le_of_lt hxFrag.2)) (by dsimp [l]; linarith)
  have hxgt : b < f x := by
    by_contra hn
    have hxeq : f x = b := le_antisymm (le_of_not_gt hn) hxge
    have hxLocal : IsLocalMin (fun z : I => f z) x := by
      change ∀ᶠ z : I in 𝓝 x, f x ≤ f z
      filter_upwards [(isOpen_interior.mem_nhds hxS)] with z hz
      have hzS : z ∈ S := interior_subset hz
      have hzge : b ≤ f z := by
        by_contra hznot
        let l : ℝ := (f z + b) / 2
        have hl : l < b := by dsimp [l]; linarith
        have htag : z ∈ taggedCell f t l := Set.mem_iInter₂.1 hzS l hl
        have hzFrag := connectedComponentIn_subset _ _ htag
        exact (not_lt_of_ge (le_of_lt hzFrag.2)) (by dsimp [l]; linarith)
      rw [hxeq]
      exact hzge
    have hmLocal : IsLocalMin (fun z : I => f z) m := by
      change ∀ᶠ z : I in 𝓝 m, f m ≤ f z
      obtain ⟨ε, hε, hmin⟩ :=
        (minSign_splitCellWitness f w m Sign.minus hm hsg).2
      filter_upwards [Metric.ball_mem_nhds m hε] with z hz
      exact hmin z (by exact_mod_cast (Metric.mem_ball.mp hz))
    have huniq := hf.2 m x (by exact_mod_cast hm.1) (by exact_mod_cast hm.2)
      (by exact_mod_cast hxI.1) (by exact_mod_cast hxI.2) hmLocal hxLocal (Ne.symm hxm)
    exact huniq (hmb.trans hxeq.symm)
  have hseg : Set.uIcc t x ⊆ S := hSord.uIcc_subset htS hxS'
  have hnotSeg : ¬ Set.uIcc t x ⊆ excursionFragment f b := by
    intro hsub
    exact hxCell ((LISPowerLaw.Proofs.FragmentCells.mem_taggedCell_iff f t x b).mpr hsub)
  obtain ⟨y, hySeg, hyNotFrag⟩ := Set.not_subset.mp hnotSeg
  have hyS : y ∈ S := hseg hySeg
  have hyI : y ∈ Set.Ioo (0 : I) 1 := by
    rcases le_total t x with htx | hxt
    · rw [Set.uIcc_of_le htx] at hySeg
      rcases hySeg with ⟨hty, hyx⟩
      have hty' : t < y := by
        by_contra hnot
        have : y = t := (le_antisymm hty (le_of_not_gt hnot)).symm
        exact hyNotFrag (this ▸ htFrag)
      have hyx' : y < x := by
        by_contra hnot
        have : y = x := le_antisymm hyx (le_of_not_gt hnot)
        exact hyNotFrag ⟨by simpa [this] using hxI, by simpa [this] using hxgt⟩
      exact ⟨lt_trans htFrag.1.1 hty', lt_trans hyx' hxI.2⟩
    · rw [Set.uIcc_of_ge hxt] at hySeg
      rcases hySeg with ⟨hxy, hyt⟩
      have hxy' : x < y := by
        by_contra hnot
        have : y = x := (le_antisymm hxy (le_of_not_gt hnot)).symm
        exact hyNotFrag ⟨by simpa [this] using hxI, by simpa [this] using hxgt⟩
      have hyt' : y < t := by
        by_contra hnot
        have : y = t := le_antisymm hyt (le_of_not_gt hnot)
        exact hyNotFrag (this ▸ htFrag)
      exact ⟨lt_trans hxI.1 hxy', lt_trans hyt' htFrag.1.2⟩
  have hyge : b ≤ f y := by
    by_contra hn
    let l : ℝ := (f y + b) / 2
    have hl : l < b := by dsimp [l]; linarith
    have htag : y ∈ taggedCell f t l := Set.mem_iInter₂.1 hyS l hl
    have hyFrag := connectedComponentIn_subset _ _ htag
    exact (not_lt_of_ge (le_of_lt hyFrag.2)) (by dsimp [l]; linarith)
  have hyEq : f y = b := by
    apply le_antisymm
    · by_contra hn
      exact hyNotFrag ⟨hyI, lt_of_not_ge hn⟩
    · exact hyge
  have hyStrict : (t : ℝ) < (y : ℝ) ∧ (y : ℝ) < (x : ℝ) ∨
      (x : ℝ) < (y : ℝ) ∧ (y : ℝ) < (t : ℝ) := by
    rcases le_total t x with htx | hxt
    · rw [Set.uIcc_of_le htx] at hySeg
      rcases hySeg with ⟨hty, hyx⟩
      have hty' : t < y := by
        by_contra hn
        have : y = t := (le_antisymm hty (le_of_not_gt hn)).symm
        exact hyNotFrag (this ▸ htFrag)
      have hyx' : y < x := by
        by_contra hn
        have : y = x := le_antisymm hyx (le_of_not_gt hn)
        exact hyNotFrag ⟨by simpa [this] using hxI, by simpa [this] using hxgt⟩
      exact Or.inl ⟨by exact_mod_cast hty', by exact_mod_cast hyx'⟩
    · rw [Set.uIcc_of_ge hxt] at hySeg
      rcases hySeg with ⟨hxy, hyt⟩
      have hxy' : x < y := by
        by_contra hn
        have : y = x := (le_antisymm hxy (le_of_not_gt hn)).symm
        exact hyNotFrag ⟨by simpa [this] using hxI, by simpa [this] using hxgt⟩
      have hyt' : y < t := by
        by_contra hn
        have : y = t := le_antisymm hyt (le_of_not_gt hn)
        exact hyNotFrag (this ▸ htFrag)
      exact Or.inr ⟨by exact_mod_cast hxy', by exact_mod_cast hyt'⟩
  have hyLocal : IsLocalMin (fun z : I => f z) y := by
    change ∀ᶠ z : I in 𝓝 y, f y ≤ f z
    rcases hyStrict with ⟨hty, hyx⟩ | ⟨hxy, hyt⟩
    · have htyI : t < y := by exact_mod_cast hty
      have hyxI : y < x := by exact_mod_cast hyx
      filter_upwards [Ioo_mem_nhds htyI hyxI] with z hz
      have hzS : z ∈ S := hseg (Set.mem_uIcc_of_le hz.1.le hz.2.le)
      have hzge : b ≤ f z := by
        by_contra hn
        let l : ℝ := (f z + b) / 2
        have hl : l < b := by dsimp [l]; linarith
        have htag : z ∈ taggedCell f t l := Set.mem_iInter₂.1 hzS l hl
        have hzFrag := connectedComponentIn_subset _ _ htag
        exact (not_lt_of_ge (le_of_lt hzFrag.2)) (by dsimp [l]; linarith)
      rw [hyEq]
      exact hzge
    · have hxyI : x < y := by exact_mod_cast hxy
      have hytI : y < t := by exact_mod_cast hyt
      filter_upwards [Ioo_mem_nhds hxyI hytI] with z hz
      have hzSeg : z ∈ Set.uIcc x t := Set.mem_uIcc_of_le hz.1.le hz.2.le
      have hzS : z ∈ S := hseg (by simpa only [Set.uIcc_comm] using hzSeg)
      have hzge : b ≤ f z := by
        by_contra hn
        let l : ℝ := (f z + b) / 2
        have hl : l < b := by dsimp [l]; linarith
        have htag : z ∈ taggedCell f t l := Set.mem_iInter₂.1 hzS l hl
        have hzFrag := connectedComponentIn_subset _ _ htag
        exact (not_lt_of_ge (le_of_lt hzFrag.2)) (by dsimp [l]; linarith)
      rw [hyEq]
      exact hzge
  have hmLocal : IsLocalMin (fun z : I => f z) m := by
    change ∀ᶠ z : I in 𝓝 m, f m ≤ f z
    obtain ⟨ε, hε, hmin⟩ :=
      (minSign_splitCellWitness f w m Sign.minus hm hsg).2
    filter_upwards [Metric.ball_mem_nhds m hε] with z hz
    exact hmin z (by exact_mod_cast (Metric.mem_ball.mp hz))
  have hym : y = m := by
    by_contra hne
    have huniq := hf.2 m y (by exact_mod_cast hm.1) (by exact_mod_cast hm.2)
      (by exact_mod_cast hyI.1) (by exact_mod_cast hyI.2) hmLocal hyLocal (Ne.symm hne)
    exact huniq (hmb.trans hyEq.symm)
  have hmS : m ∈ S := hym ▸ hyS
  have hS_eq : S = ⋂ l ∈ Set.Iio (f m), taggedCell f m l := by
    rw [hmb]
    dsimp [S]
    apply Set.iInter₂_congr
    intro l hl
    exact (LISPowerLaw.Proofs.FragmentCells.taggedCell_eq_of_mem
      (Set.mem_iInter₂.1 hmS l hl)).symm
  have htInterior : t ∈ interior S := by
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset
      ((LISPowerLaw.Proofs.FragmentCells.isOpen_taggedCell f t b).mem_nhds htCell)
      (by
        intro z hz
        apply Set.mem_iInter₂.mpr
        intro l hl
        exact (LISPowerLaw.Proofs.FragmentCells.taggedCell_antitone f t) hl.le hz)
  rw [hS_eq] at htInterior
  simpa [splitCell, hmb] using htInterior
end LISPowerLaw.Proofs.BalancedCells

end
