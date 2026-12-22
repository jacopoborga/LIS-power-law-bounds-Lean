module

public import Mathlib
public import LISPowerLaw.Frozen.S102_minSign_splitCellWitness
public import LISPowerLaw.Proofs.FragmentCells.Core

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem mem_splitCell_self (f : C(I, ℝ)) {m : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x) :
    m ∈ splitCell f m hm := by
  rcases hm.2 with ⟨ε, hε, hmin⟩
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm.1.1
  have hm1 : (m : ℝ) < 1 := by exact_mod_cast hm.1.2
  let δ := min ε (min (m : ℝ) (1 - (m : ℝ))) / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    have hm1pos : 0 < 1 - (m : ℝ) := by linarith
    exact div_pos (lt_min hε (lt_min hm0 hm1pos)) (by norm_num)
  have hδε : δ ≤ ε := by
    dsimp [δ]
    have := min_le_left ε (min (m : ℝ) (1 - (m : ℝ)))
    linarith
  have hδm : δ ≤ (m : ℝ) := by
    dsimp [δ]
    have := min_le_right ε (min (m : ℝ) (1 - (m : ℝ)))
    have := min_le_left (m : ℝ) (1 - (m : ℝ))
    linarith
  have hδ1 : δ ≤ 1 - (m : ℝ) := by
    dsimp [δ]
    have := min_le_right ε (min (m : ℝ) (1 - (m : ℝ)))
    have := min_le_right (m : ℝ) (1 - (m : ℝ))
    linarith
  let S : Set I := ⋂ l ∈ Set.Iio (f m), taggedCell f m l
  have hball : Metric.ball m δ ⊆ S := by
    intro x hx
    apply Set.mem_iInter₂.mpr
    intro l hl
    apply (LISPowerLaw.Proofs.FragmentCells.mem_taggedCell_iff f m x l).mpr
    intro y hy
    have hyR : (y : ℝ) ∈ Set.uIcc (m : ℝ) (x : ℝ) := by exact_mod_cast hy
    have hdistY : dist (y : ℝ) (m : ℝ) ≤ dist (x : ℝ) (m : ℝ) := by
      have hdist := Real.dist_left_le_of_mem_uIcc hyR
      simpa only [dist_comm] using hdist
    have hxball : dist (x : ℝ) (m : ℝ) < δ := by
      have hxabs : |(x : ℝ) - (m : ℝ)| < δ := by
        simpa only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
          abs_sub_comm] using hx
      rw [Real.dist_eq]
      exact hxabs
    have hycloseδ : |(y : ℝ) - (m : ℝ)| < δ := by
      have hyδ : dist (y : ℝ) (m : ℝ) < δ := hdistY.trans_lt hxball
      simpa only [Real.dist_eq] using hyδ
    have hycloseε : |(y : ℝ) - (m : ℝ)| < ε := lt_of_lt_of_le hycloseδ hδε
    have hyI : y ∈ Set.Ioo (0 : I) 1 := by
      constructor
      · have hygt : (m : ℝ) - δ < (y : ℝ) := by
          have := (abs_lt.mp hycloseδ).1
          linarith
        have hy0 : (0 : ℝ) < (y : ℝ) := by
          have hmlower : 0 ≤ (m : ℝ) - δ := by linarith
          exact lt_of_le_of_lt hmlower hygt
        exact_mod_cast hy0
      · have hylt : (y : ℝ) < (m : ℝ) + δ := by
          have := (abs_lt.mp hycloseδ).2
          linarith
        have hy1 : (y : ℝ) < 1 := by
          have hmupper : (m : ℝ) + δ ≤ 1 := by linarith
          exact lt_of_lt_of_le hylt hmupper
        exact_mod_cast hy1
    exact ⟨hyI, lt_of_lt_of_le hl (hmin y hycloseε)⟩
  have hmS : m ∈ S := by
    apply Set.mem_iInter₂.mpr
    intro l hl
    apply (LISPowerLaw.Proofs.FragmentCells.mem_taggedCell_iff f m m l).mpr
    intro y hy
    have hy' : y = m := by simpa only [Set.uIcc_self, Set.mem_singleton_iff] using hy
    subst y
    exact ⟨hm.1, hl⟩
  apply mem_interior_iff_mem_nhds.mpr
  exact Filter.mem_of_superset (Metric.ball_mem_nhds m hδ) hball

theorem interior_ordConnected_of_ordConnected {S : Set I} (hS : S.OrdConnected) :
    (interior S).OrdConnected := by
  apply Set.ordConnected_iff_uIcc_subset.mpr
  intro a ha b hb y hy
  have hyS := hS.uIcc_subset (interior_subset ha) (interior_subset hb) hy
  by_cases hay : a = y
  · subst y
    exact ha
  by_cases hby : b = y
  · subst y
    exact hb
  rcases le_total a b with hab | hba
  · have hycc : y ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hy
    have hay' : a < y := lt_of_le_of_ne hycc.1 hay
    have hyb' : y < b := lt_of_le_of_ne hycc.2 (Ne.symm hby)
    obtain ⟨p, hp⟩ := exists_between hay'
    obtain ⟨q, hq⟩ := exists_between hyb'
    have hsubset : Set.Ioo p q ⊆ S := by
      intro z hz
      have haz : a < z := hp.1.trans hz.1
      have hzb : z < b := hz.2.trans hq.2
      exact hS.uIcc_subset (interior_subset ha) (interior_subset hb)
        (by simpa only [Set.uIcc_of_le hab] using show z ∈ Set.Icc a b from ⟨haz.le, hzb.le⟩)
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (Ioo_mem_nhds hp.2 hq.1) hsubset)
  · have hycc : y ∈ Set.Icc b a := by
      have hy' : y ∈ Set.uIcc b a := by simpa only [Set.uIcc_comm] using hy
      simpa only [Set.uIcc_of_le hba] using hy'
    have hby' : b < y := lt_of_le_of_ne hycc.1 hby
    have hya' : y < a := lt_of_le_of_ne hycc.2 (Ne.symm hay)
    obtain ⟨p, hp⟩ := exists_between hby'
    obtain ⟨q, hq⟩ := exists_between hya'
    have hsubset : Set.Ioo p q ⊆ S := by
      intro z hz
      have hbz : b < z := hp.1.trans hz.1
      have hza : z < a := hz.2.trans hq.2
      exact hS.uIcc_subset (interior_subset hb) (interior_subset ha)
        (by simpa only [Set.uIcc_of_le hba] using show z ∈ Set.Icc b a from ⟨hbz.le, hza.le⟩)
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (Ioo_mem_nhds hp.2 hq.1) hsubset)

theorem splitCell_points_same_side_of_level (f : C(I, ℝ)) {m m' : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x)
    (hlevel : f m' < f m) {x : I} (hx : x ∈ splitCell f m hm) :
    ((m : ℝ) < (m' : ℝ) → (x : ℝ) < (m' : ℝ)) ∧
      ((m' : ℝ) < (m : ℝ) → (m' : ℝ) < (x : ℝ)) := by
  have hSord : (splitCell f m hm).OrdConnected := by
    apply interior_ordConnected_of_ordConnected
    exact Set.ordConnected_biInter fun l hl =>
      LISPowerLaw.Proofs.FragmentCells.ordConnected_taggedCell f m l
  have hmSelf : m ∈ splitCell f m hm := mem_splitCell_self f hm
  have hmid : f m' < (f m' + f m) / 2 ∧ (f m' + f m) / 2 < f m := by
    constructor <;> linarith
  have hnot : m' ∉ splitCell f m hm := by
    intro hmcell
    have hmi := interior_subset hmcell
    have hl : (f m' + f m) / 2 ∈ Set.Iio (f m) := by change _ < f m; exact hmid.2
    have htag : m' ∈ taggedCell f m ((f m' + f m) / 2) :=
      Set.mem_iInter₂.mp hmi _ hl
    change m' ∈ connectedComponentIn (excursionFragment f ((f m' + f m) / 2)) m at htag
    have hfrag := connectedComponentIn_subset _ _ htag
    exact (not_lt_of_ge (le_of_lt hmid.1)) hfrag.2
  constructor
  · intro hmm'
    by_contra hnotx
    have hm'm : m ≤ m' := by exact_mod_cast hmm'.le
    have hm'x : m' ≤ x := by exact_mod_cast le_of_not_gt hnotx
    have hm'seg : m' ∈ Set.uIcc m x := Set.mem_uIcc_of_le hm'm hm'x
    exact (hnot (hSord.uIcc_subset hmSelf hx hm'seg)).elim
  · intro hm'm
    by_contra hnotx
    have hxm' : x ≤ m' := by exact_mod_cast le_of_not_gt hnotx
    have hm'm' : m' ≤ m := by exact_mod_cast hm'm.le
    have hm'seg : m' ∈ Set.uIcc x m := Set.mem_uIcc_of_le hxm' hm'm'
    exact (hnot (hSord.uIcc_subset hx hmSelf hm'seg)).elim

theorem splitCell_subset_side_of_member (f : C(I, ℝ)) {m m' : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x)
    (hm' : m' ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : I, |(x : ℝ) - (m' : ℝ)| < ε → f m' ≤ f x)
    (hlevel : f m' < f m) {ηm' : Set I}
    (hηm' : ηm' = splitCell f m' hm' ∩ Set.Iio m' ∨
      ηm' = splitCell f m' hm' ∩ Set.Ioi m')
    (hmη : m ∈ ηm') : splitCell f m hm ⊆ ηm' := by
  have hmid : f m' < (f m' + f m) / 2 ∧ (f m' + f m) / 2 < f m := by
    constructor <;> linarith
  have hSord : (splitCell f m hm).OrdConnected := by
    apply interior_ordConnected_of_ordConnected
    exact Set.ordConnected_biInter fun l hl =>
      LISPowerLaw.Proofs.FragmentCells.ordConnected_taggedCell f m l
  have hmSelf : m ∈ splitCell f m hm := mem_splitCell_self f hm
  have hSfrag {y : I} (hy : y ∈ splitCell f m hm) :
      y ∈ excursionFragment f ((f m' + f m) / 2) := by
    have hyI := interior_subset hy
    have hl : (f m' + f m) / 2 ∈ Set.Iio (f m) := by change _ < f m; exact hmid.2
    have htag : y ∈ taggedCell f m ((f m' + f m) / 2) := Set.mem_iInter₂.mp hyI _ hl
    exact connectedComponentIn_subset _ _ htag
  have hSsub : splitCell f m hm ⊆ splitCell f m' hm' := by
    have hmIn : m ∈ splitCell f m' hm' := by
      rcases hηm' with hleft | hright
      · rw [hleft] at hmη
        exact hmη.1
      · rw [hright] at hmη
        exact hmη.1
    have hm'Lower : m' ∉ splitCell f m hm := by
      intro hx
      have hmf := hSfrag hx
      exact (not_lt_of_ge (le_of_lt hmid.1)) hmf.2
    have htagAtLower {l : ℝ} (hl : l < f m') : m ∈ taggedCell f m' l := by
      have hmI := interior_subset hmIn
      exact Set.mem_iInter₂.mp hmI l hl
    have hlevelSeg : splitCell f m hm ⊆ ⋂ l ∈ Set.Iio (f m'), taggedCell f m' l := by
      intro x hx
      apply Set.mem_iInter₂.mpr
      intro l hl
      apply (LISPowerLaw.Proofs.FragmentCells.mem_taggedCell_iff f m' x l).mpr
      intro y hy
      have hsplitSeg : Set.uIcc m' x ⊆ Set.uIcc m' m ∪ Set.uIcc m x :=
        Set.uIcc_subset_uIcc_union_uIcc
      rcases hsplitSeg hy with hym | hyx
      · exact (LISPowerLaw.Proofs.FragmentCells.mem_taggedCell_iff f m' m l).mp
          (htagAtLower hl) hym
      · have hyS : y ∈ splitCell f m hm := hSord.uIcc_subset hmSelf hx hyx
        have hyF := hSfrag hyS
        exact ⟨hyF.1, lt_trans hl (lt_trans hmid.1 hyF.2)⟩
    intro x hx
    have hopen : IsOpen (splitCell f m hm) := isOpen_interior
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset (hopen.mem_nhds hx) hlevelSeg
  rcases hηm' with hleft | hright
  · have hmηside : m ∈ splitCell f m' hm' ∩ Set.Iio m' := by
      rw [← hleft]
      exact hmη
    have hmLeft : (m : ℝ) < (m' : ℝ) := by exact_mod_cast hmηside.2
    intro x hx
    have hxS' := hSsub hx
    have hxleft : (x : ℝ) < (m' : ℝ) :=
      (splitCell_points_same_side_of_level f hm hlevel hx).1 hmLeft
    rw [hleft]
    exact ⟨hxS', by exact_mod_cast hxleft⟩
  · have hmηside : m ∈ splitCell f m' hm' ∩ Set.Ioi m' := by
      rw [← hright]
      exact hmη
    have hmRight : (m' : ℝ) < (m : ℝ) := by exact_mod_cast hmηside.2
    intro x hx
    have hxS' := hSsub hx
    have hxright : (m' : ℝ) < (x : ℝ) :=
      (splitCell_points_same_side_of_level f hm hlevel hx).2 hmRight
    rw [hright]
    exact ⟨hxS', by exact_mod_cast hxright⟩

end LISPowerLaw.Proofs.BalancedCells

end
