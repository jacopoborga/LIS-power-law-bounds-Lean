module

public import Mathlib
public import LISPowerLaw.Frozen.D104_balancedNegHeights
public import LISPowerLaw.Frozen.S102_minSign_splitCellWitness
public import LISPowerLaw.Proofs.FragmentCells.Core

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem balancedNegHeights_inter_Iic_eq_of_mem (f : C(I, ℝ)) (w : ℕ → Sign)
    (r : Set.Ioo (1 / 2 : ℝ) 1) {t v : I} {h : ℝ} (hv : v ∈ taggedCell f t h) :
    balancedNegHeights f w r v ∩ Set.Iic h = balancedNegHeights f w r t ∩ Set.Iic h := by
  ext b
  constructor
  · rintro ⟨hb, hbh⟩
    rw [balancedNegHeights] at hb
    rcases hb with ⟨m, hm, hsg, hmb, hvS, hbal⟩
    have hmbh : f m ≤ h := by rw [hmb]; exact hbh
    have hS : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x :=
      minSign_splitCellWitness f w m Sign.minus hm hsg
    have hvI : v ∈ ⋂ l ∈ Set.Iio (f m), taggedCell f m l := by
      exact interior_subset hvS
    have htv : t ∈ taggedCell f v h := by
      have ht : t ∈ taggedCell f t h := by
        change t ∈ connectedComponentIn (excursionFragment f h) t
        exact mem_connectedComponentIn
          (connectedComponentIn_nonempty_iff.mp ⟨v, hv⟩)
      rw [LISPowerLaw.Proofs.FragmentCells.taggedCell_eq_of_mem hv]
      exact ht
    have htS : t ∈ splitCell f m hS :=
      LISPowerLaw.Proofs.FragmentCells.taggedCell_subset_splitCell hS hvI hmbh htv
    change b ∈ balancedNegHeights f w r t ∧ b ≤ h
    refine ⟨?_, hbh⟩
    simp only [balancedNegHeights, Set.mem_ofPred_eq]
    exact ⟨m, hm, hsg, hmb, htS, hbal⟩
  · rintro ⟨hb, hbh⟩
    rw [balancedNegHeights] at hb
    rcases hb with ⟨m, hm, hsg, hmb, htS, hbal⟩
    have hmbh : f m ≤ h := by rw [hmb]; exact hbh
    have hS : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x :=
      minSign_splitCellWitness f w m Sign.minus hm hsg
    have htI : t ∈ ⋂ l ∈ Set.Iio (f m), taggedCell f m l := by
      exact interior_subset htS
    have hvS' : v ∈ splitCell f m hS :=
      LISPowerLaw.Proofs.FragmentCells.taggedCell_subset_splitCell hS htI hmbh hv
    change b ∈ balancedNegHeights f w r v ∧ b ≤ h
    refine ⟨?_, hbh⟩
    simp only [balancedNegHeights, Set.mem_ofPred_eq]
    exact ⟨m, hm, hsg, hmb, hvS', hbal⟩

theorem volume_splitCell_eq_side_sum {f : C(I, ℝ)} {m : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x) :
    volume (splitCell f m hm) =
      volume (splitCell f m hm ∩ Set.Iio m) + volume (splitCell f m hm ∩ Set.Ioi m) := by
  let S := splitCell f m hm
  let L := S ∩ Set.Iio m
  let R := S ∩ Set.Ioi m
  have hdecomp : S = L ∪ R ∪ (S ∩ {m}) := by
    ext x
    simp only [L, R, Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      rcases lt_trichotomy x m with hxm | hxm | hmx
      · exact Or.inl (Or.inl ⟨hx, hxm⟩)
      · exact Or.inr ⟨hx, hxm⟩
      · exact Or.inl (Or.inr ⟨hx, hmx⟩)
    · intro hx
      rcases hx with hx | hx
      · rcases hx with hx | hx
        · exact hx.1
        · exact hx.1
      · exact hx.1
  have hdisjLR : Disjoint L R := by
    rw [Set.disjoint_left]
    intro x hxL hxR
    exact (not_lt_of_ge hxL.2.le) hxR.2
  have hdisjPoint : Disjoint (L ∪ R) (S ∩ {m}) := by
    rw [Set.disjoint_left]
    intro x hx hxP
    rcases hx with hxL | hxR
    · have hxm : x = m := hxP.2
      rw [hxm] at hxL
      exact (lt_irrefl m) hxL.2
    · have hxm : x = m := hxP.2
      rw [hxm] at hxR
      exact (lt_irrefl m) hxR.2
  have hmeasS : MeasurableSet S := by
    dsimp [S]
    exact isOpen_interior.measurableSet
  have hmeasR : MeasurableSet R := hmeasS.inter measurableSet_Ioi
  have hmeasPoint : MeasurableSet (S ∩ {m}) := hmeasS.inter (measurableSet_singleton m)
  have hsubset : S ∩ ({m} : Set I) ⊆ ({m} : Set I) := by
    intro x hx
    exact hx.2
  have hzero : volume (S ∩ {m}) = 0 :=
    (measure_mono_null hsubset (measure_singleton (μ := (volume : Measure I)) m))
  calc
    volume S = volume ((L ∪ R) ∪ (S ∩ {m})) := by rw [← hdecomp]
    _ = volume (L ∪ R) + volume (S ∩ {m}) := measure_union hdisjPoint hmeasPoint
    _ = volume L + volume R := by rw [measure_union hdisjLR hmeasR, hzero]; simp

theorem balancedNegHeight_length_drop (f : C(I, ℝ)) (w : ℕ → Sign)
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (r : Set.Ioo (1 / 2 : ℝ) 1) {t : I} {h b : ℝ}
    (ht : t ∈ excursionFragment f h) (hbh : b ≤ h)
    (hb : b ∈ balancedNegHeights f w r t) :
    taggedFragmentLength f t b ≤ (r : ℝ) * taggedFragmentLengthLeft f t b := by
  rw [balancedNegHeights] at hb
  rcases hb with ⟨m, hm, hsg, hmb, htS, hbal⟩
  have hS : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x :=
    minSign_splitCellWitness f w m Sign.minus hm hsg
  have htm : t ≠ m := by
    intro hEq
    subst t
    have hfm : f m ≤ h := by rw [hmb]; exact hbh
    exact (not_lt_of_ge hfm) ht.2
  rcases lt_or_gt_of_ne htm with htm | hmt
  · have hcell := LISPowerLaw.Proofs.FragmentCells.taggedCell_eq_splitCell_inter_Iio
      hS hf htS htm
    rw [show taggedFragmentLength f t b =
      (volume (taggedCell f t b)).toReal by rfl, ← hmb, hcell,
      LISPowerLaw.Proofs.FragmentCells.taggedFragmentLengthLeft_of_mem_splitCell hS htS]
    have hsum := volume_splitCell_eq_side_sum hS
    have hside : (volume (splitCell f m hS ∩ Set.Iio m)).toReal ≤
        (r : ℝ) * ((volume (splitCell f m hS ∩ Set.Iio m)).toReal +
          (volume (splitCell f m hS ∩ Set.Ioi m)).toReal) := by
      exact le_trans (le_max_left _ _) hbal
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← hsum] at hside
    exact hside
  · have hcell := LISPowerLaw.Proofs.FragmentCells.taggedCell_eq_splitCell_inter_Ioi
      hS hf htS hmt
    rw [show taggedFragmentLength f t b =
      (volume (taggedCell f t b)).toReal by rfl, ← hmb, hcell,
      LISPowerLaw.Proofs.FragmentCells.taggedFragmentLengthLeft_of_mem_splitCell hS htS]
    have hsum := volume_splitCell_eq_side_sum hS
    have hside : (volume (splitCell f m hS ∩ Set.Ioi m)).toReal ≤
        (r : ℝ) * ((volume (splitCell f m hS ∩ Set.Iio m)).toReal +
          (volume (splitCell f m hS ∩ Set.Ioi m)).toReal) := by
      exact le_trans (le_max_right _ _) hbal
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← hsum] at hside
    exact hside

theorem finite_of_uniform_geometric_drop (s : Set ℝ) (F : ℝ → ℝ) (q r : ℝ)
    (hq : 0 < q) (hr : 0 < r) (hr' : r < 1)
    (hlower : ∀ x ∈ s, q ≤ F x) (hupper : ∀ x ∈ s, F x ≤ 1)
    (hdrop : ∀ x ∈ s, ∀ y ∈ s, x < y → F y ≤ r * F x) : s.Finite := by
  classical
  by_cases hne : s.Nonempty
  · obtain ⟨_x₀, _hx₀⟩ := hne
    let c : ℝ := -Real.log r
    have hc : 0 < c := by
      dsimp [c]
      exact neg_pos.mpr (Real.log_neg hr hr')
    let g : ℝ → ℝ := fun x => -Real.log (F x) / c
    let φ : ℝ → ℕ := fun x => ⌊g x⌋₊
    let N : ℕ := ⌊(-Real.log q) / c⌋₊ + 1
    have hg_nonneg {x : ℝ} (hx : x ∈ s) : 0 ≤ g x := by
      have hFxpos : 0 < F x := lt_of_lt_of_le hq (hlower x hx)
      have hlog : Real.log (F x) ≤ 0 := by
        rw [← Real.log_one]
        exact Real.log_le_log hFxpos (hupper x hx)
      dsimp [g]
      exact div_nonneg (by linarith) hc.le
    have hg_upper {x : ℝ} (hx : x ∈ s) :
        g x ≤ (-Real.log q) / c := by
      have hFxpos : 0 < F x := lt_of_lt_of_le hq (hlower x hx)
      have hlog : Real.log q ≤ Real.log (F x) := Real.log_le_log hq (hlower x hx)
      dsimp [g]
      exact (div_le_div_iff_of_pos_right hc).2 (by linarith)
    have hmap : Set.MapsTo φ s (Set.Iic N) := by
      intro x hx
      change ⌊g x⌋₊ ≤ N
      have hN : (-Real.log q) / c < (N : ℝ) := by
        dsimp [N]
        push_cast
        exact Nat.lt_floor_add_one ((-Real.log q) / c)
      exact Nat.floor_le_of_le ((hg_upper hx).trans hN.le)
    have hinj : Set.InjOn φ s := by
      intro x hx y hy hxy
      have hstrict {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) : φ a < φ b := by
        have hFa : 0 < F a := lt_of_lt_of_le hq (hlower a ha)
        have hFb : 0 < F b := lt_of_lt_of_le hq (hlower b hb)
        have hratio : F b ≤ r * F a := hdrop a ha b hb hab
        have hlog := Real.log_le_log hFb hratio
        rw [Real.log_mul hr.ne' hFa.ne'] at hlog
        have hgap : g a + 1 ≤ g b := by
          have hgap' : -Real.log (F a) + c ≤ -Real.log (F b) := by
            dsimp [c]
            linarith
          have hdiv := (div_le_div_iff_of_pos_right hc).2 hgap'
          calc
            g a + 1 = (-Real.log (F a) + c) / c := by
              simp [g, add_div, hc.ne']
            _ ≤ -Real.log (F b) / c := hdiv
            _ = g b := rfl
        have hfloor := Nat.floor_mono hgap
        have hfloor' : φ a + 1 ≤ φ b := by
          calc
            φ a + 1 = ⌊g a + 1⌋₊ := by
              simpa only [φ] using (Nat.floor_add_one (hg_nonneg ha)).symm
            _ ≤ ⌊g b⌋₊ := hfloor
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hfloor'
      by_contra hnexy
      rcases lt_or_gt_of_ne hnexy with hxy' | hyx
      · exact (Nat.ne_of_lt (hstrict hx hy hxy')) hxy
      · exact (Nat.ne_of_lt (hstrict hy hx hyx)) hxy.symm
    exact Set.Finite.of_injOn hmap hinj (Set.finite_Iic N)
  · have hempty : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => hne ⟨x, hx⟩
    simp [hempty]

theorem finite_balancedNegHeights_inter_Iic (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) {t : I} {h : ℝ}
    (ht : t ∈ excursionFragment f h) :
    (balancedNegHeights f w r t ∩ Set.Iic h).Finite := by
  let s : Set ℝ := balancedNegHeights f w r t ∩ Set.Iic h
  let F : ℝ → ℝ := taggedFragmentLength f t
  have hq : 0 < F h := by
    dsimp [F]
    rw [show taggedFragmentLength f t h = (volume (taggedCell f t h)).toReal by rfl]
    exact ENNReal.toReal_pos
      (ne_of_gt (LISPowerLaw.Proofs.FragmentCells.volume_taggedCell_pos ht))
      (measure_ne_top _ _)
  have hrpos : 0 < (r : ℝ) := by linarith [r.2.1]
  apply finite_of_uniform_geometric_drop s F (F h) (r : ℝ) hq hrpos r.2.2
  · intro b hb
    dsimp [s, F] at hb ⊢
    exact (taggedFragmentLength_antitone f t) hb.2
  · intro b hb
    dsimp [s, F] at hb ⊢
    have hvol : volume (taggedCell f t b) ≤ volume Set.univ :=
      measure_mono (Set.subset_univ _)
    rw [show taggedFragmentLength f t b = (volume (taggedCell f t b)).toReal by rfl]
    have hle := ENNReal.toReal_mono (measure_ne_top _ _) hvol
    simpa using hle
  · intro b hb b' hb' hbb'
    dsimp [s] at hb hb'
    have hdrop := balancedNegHeight_length_drop f w hf r ht hb'.2 hb'.1
    have hleft : taggedFragmentLengthLeft f t b' ≤ taggedFragmentLength f t b := by
      have hbound : BddBelow (Set.range fun l : Set.Iio b' =>
          taggedFragmentLength f t (l : ℝ)) := by
        refine ⟨0, ?_⟩
        rintro x ⟨l, rfl⟩
        unfold taggedFragmentLength
        exact ENNReal.toReal_nonneg
      unfold taggedFragmentLengthLeft
      exact ciInf_le hbound ⟨b, hbb'⟩
    dsimp [F]
    exact hdrop.trans (mul_le_mul_of_nonneg_left hleft hrpos.le)

end LISPowerLaw.Proofs.BalancedCells

end
