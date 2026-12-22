module

public import Mathlib
public import LISPowerLaw.Frozen.S102_minSign_splitCellWitness
public import LISPowerLaw.Frozen.D107_balancedCell
public import LISPowerLaw.Frozen.D106_NotDiscardedUpTo
public import LISPowerLaw.Proofs.BalancedCells.Geometry
public import LISPowerLaw.Proofs.BalancedCells.CellGeometry

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem splitCell_subset_taggedCell_of_mem {f : C(I, ℝ)} {m t : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x)
    (ht : t ∈ splitCell f m hm) {h : ℝ} (hh : h < f m) :
    splitCell f m hm ⊆ taggedCell f t h := by
  have htS : t ∈ ⋂ l ∈ Set.Iio (f m), taggedCell f m l := interior_subset ht
  have htCell : t ∈ taggedCell f m h := Set.mem_iInter₂.1 htS h hh
  have hEq : taggedCell f t h = taggedCell f m h :=
    LISPowerLaw.Proofs.FragmentCells.taggedCell_eq_of_mem htCell
  intro x hx
  have hxS : x ∈ ⋂ l ∈ Set.Iio (f m), taggedCell f m l := interior_subset hx
  have hxCell : x ∈ taggedCell f m h := Set.mem_iInter₂.1 hxS h hh
  exact hEq.symm ▸ hxCell

theorem balancedNegHeights_inter_Iic_eq_of_mem_splitCell {f : C(I, ℝ)}
    (w : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) {m t v : I}
    (hsg : MinSign f w m Sign.minus)
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x)
    (hbal : max (volume (splitCell f m hm ∩ Set.Iio m)).toReal
      (volume (splitCell f m hm ∩ Set.Ioi m)).toReal ≤
      (r : ℝ) * ((volume (splitCell f m hm ∩ Set.Iio m)).toReal +
        (volume (splitCell f m hm ∩ Set.Ioi m)).toReal))
    (ht : t ∈ splitCell f m hm) (hv : v ∈ splitCell f m hm) :
    balancedNegHeights f w r v ∩ Set.Iic (f m) =
      balancedNegHeights f w r t ∩ Set.Iic (f m) := by
  ext b
  constructor
  · rintro ⟨hb, hbf⟩
    by_cases hlt : b < f m
    · have htS : t ∈ ⋂ l ∈ Set.Iio (f m), taggedCell f m l := interior_subset ht
      have hvS : v ∈ ⋂ l ∈ Set.Iio (f m), taggedCell f m l := interior_subset hv
      have htCell : t ∈ taggedCell f m b := Set.mem_iInter₂.1 htS b hlt
      have hvCell : v ∈ taggedCell f m b := Set.mem_iInter₂.1 hvS b hlt
      have hEq : taggedCell f t b = taggedCell f m b :=
        LISPowerLaw.Proofs.FragmentCells.taggedCell_eq_of_mem htCell
      have hvTag : v ∈ taggedCell f t b := hEq.symm ▸ hvCell
      have hset := balancedNegHeights_inter_Iic_eq_of_mem f w r hvTag
      have hmem : b ∈ balancedNegHeights f w r t ∩ Set.Iic b := by
        have hleft : b ∈ balancedNegHeights f w r v ∩ Set.Iic b := ⟨hb, le_rfl⟩
        rw [hset] at hleft
        exact hleft
      exact ⟨hmem.1, le_trans hmem.2 hbf⟩
    · have hEq : b = f m := le_antisymm hbf (le_of_not_gt hlt)
      subst b
      have hmemT : f m ∈ balancedNegHeights f w r t := by
        rw [balancedNegHeights]
        exact ⟨m, hm.1, hsg, rfl, ht, hbal⟩
      exact ⟨hmemT, le_rfl⟩
  · rintro ⟨hb, hbf⟩
    by_cases hlt : b < f m
    · have htS : t ∈ ⋂ l ∈ Set.Iio (f m), taggedCell f m l := interior_subset ht
      have hvS : v ∈ ⋂ l ∈ Set.Iio (f m), taggedCell f m l := interior_subset hv
      have htCell : t ∈ taggedCell f m b := Set.mem_iInter₂.1 htS b hlt
      have hvCell : v ∈ taggedCell f m b := Set.mem_iInter₂.1 hvS b hlt
      have hEq : taggedCell f t b = taggedCell f m b :=
        LISPowerLaw.Proofs.FragmentCells.taggedCell_eq_of_mem htCell
      have hvTag : v ∈ taggedCell f t b := hEq.symm ▸ hvCell
      have hset := balancedNegHeights_inter_Iic_eq_of_mem f w r hvTag
      have hmem : b ∈ balancedNegHeights f w r v ∩ Set.Iic b := by
        have hright : b ∈ balancedNegHeights f w r t ∩ Set.Iic b := ⟨hb, le_rfl⟩
        rw [← hset] at hright
        exact hright
      exact ⟨hmem.1, le_trans hmem.2 hbf⟩
    · have hEq : b = f m := le_antisymm hbf (le_of_not_gt hlt)
      subst b
      have hmem : f m ∈ balancedNegHeights f w r v := by
        rw [balancedNegHeights]
        exact ⟨m, hm.1, hsg, rfl, hv, hbal⟩
      exact ⟨hmem, le_rfl⟩

theorem balanced_splitCell_side_toReal_le (f : C(I, ℝ)) {m : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x)
    (r : Set.Ioo (1 / 2 : ℝ) 1)
    (hbal : max (volume (splitCell f m hm ∩ Set.Iio m)).toReal
        (volume (splitCell f m hm ∩ Set.Ioi m)).toReal ≤
      (r : ℝ) * ((volume (splitCell f m hm ∩ Set.Iio m)).toReal +
        (volume (splitCell f m hm ∩ Set.Ioi m)).toReal)) :
    (volume (splitCell f m hm ∩ Set.Iio m)).toReal ≤
        (r : ℝ) * (volume (splitCell f m hm)).toReal ∧
      (volume (splitCell f m hm ∩ Set.Ioi m)).toReal ≤
        (r : ℝ) * (volume (splitCell f m hm)).toReal := by
  have hsum := volume_splitCell_eq_side_sum hm
  have hleft := le_trans (le_max_left _ _) hbal
  have hright := le_trans (le_max_right _ _) hbal
  have hconvert :
      (volume (splitCell f m hm ∩ Set.Iio m)).toReal +
          (volume (splitCell f m hm ∩ Set.Ioi m)).toReal =
        (volume (splitCell f m hm)).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hsum]
  rw [hconvert] at hleft hright
  exact ⟨hleft, hright⟩

theorem volume_splitCell_diff_left_le_right (f : C(I, ℝ)) {m : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x) :
    volume (splitCell f m hm \ (splitCell f m hm ∩ Set.Iio m)) ≤
      volume (splitCell f m hm ∩ Set.Ioi m) := by
  let S := splitCell f m hm
  have hsubset : S \ (S ∩ Set.Iio m) ⊆ (S ∩ Set.Ioi m) ∪ {m} := by
    intro x hx
    have hxS : x ∈ S := hx.1
    have hxnot : x ∉ S ∩ Set.Iio m := hx.2
    by_cases hxm : x = m
    · exact Or.inr hxm
    · have hxnotlt : ¬ x < m := fun hlt => hxnot ⟨hxS, hlt⟩
      have hmx : (m : ℝ) ≤ (x : ℝ) := by
        exact_mod_cast (le_of_not_gt hxnotlt)
      have hne : (m : ℝ) ≠ (x : ℝ) := by
        intro heq
        apply hxm
        exact Subtype.ext heq.symm
      exact Or.inl ⟨hxS, by exact_mod_cast lt_of_le_of_ne hmx hne⟩
  calc
    volume (S \ (S ∩ Set.Iio m)) ≤ volume ((S ∩ Set.Ioi m) ∪ {m}) :=
      measure_mono hsubset
    _ ≤ volume (S ∩ Set.Ioi m) + volume ({m} : Set I) := measure_union_le _ _
    _ = volume (S ∩ Set.Ioi m) := by simp [measure_singleton]

theorem volume_splitCell_diff_right_le_left (f : C(I, ℝ)) {m : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x) :
    volume (splitCell f m hm \ (splitCell f m hm ∩ Set.Ioi m)) ≤
      volume (splitCell f m hm ∩ Set.Iio m) := by
  let S := splitCell f m hm
  have hsubset : S \ (S ∩ Set.Ioi m) ⊆ (S ∩ Set.Iio m) ∪ {m} := by
    intro x hx
    have hxS : x ∈ S := hx.1
    have hxnot : x ∉ S ∩ Set.Ioi m := hx.2
    by_cases hxm : x = m
    · exact Or.inr hxm
    · have hxnotgt : ¬ m < x := fun hlt => hxnot ⟨hxS, hlt⟩
      have hxm' : (x : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (le_of_not_gt hxnotgt)
      have hne : (x : ℝ) ≠ (m : ℝ) := by
        intro heq
        apply hxm
        exact Subtype.ext heq
      exact Or.inl ⟨hxS, by exact_mod_cast lt_of_le_of_ne hxm' hne⟩
  calc
    volume (S \ (S ∩ Set.Ioi m)) ≤ volume ((S ∩ Set.Iio m) ∪ {m}) :=
      measure_mono hsubset
    _ ≤ volume (S ∩ Set.Iio m) + volume ({m} : Set I) := measure_union_le _ _
    _ = volume (S ∩ Set.Iio m) := by simp [measure_singleton]
theorem balanced_splitCell_discard_complement_volume_le (f : C(I, ℝ)) {m : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x)
    (r : Set.Ioo (1 / 2 : ℝ) 1)
    (hbal : max (volume (splitCell f m hm ∩ Set.Iio m)).toReal
        (volume (splitCell f m hm ∩ Set.Ioi m)).toReal ≤
      (r : ℝ) * ((volume (splitCell f m hm ∩ Set.Iio m)).toReal +
        (volume (splitCell f m hm ∩ Set.Ioi m)).toReal))
    {ηm : Set I}
    (hηm : ηm = splitCell f m hm ∩ Set.Iio m ∨
      ηm = splitCell f m hm ∩ Set.Ioi m) :
    volume (splitCell f m hm \ ηm) ≤
      ENNReal.ofReal ((r : ℝ) * (volume (splitCell f m hm)).toReal) := by
  have hside := balanced_splitCell_side_toReal_le f hm r hbal
  rcases hηm with hleft | hright
  · rw [hleft]
    calc
      volume (splitCell f m hm \ (splitCell f m hm ∩ Set.Iio m)) ≤
          volume (splitCell f m hm ∩ Set.Ioi m) :=
        volume_splitCell_diff_left_le_right f hm
      _ = ENNReal.ofReal (volume (splitCell f m hm ∩ Set.Ioi m)).toReal := by
        rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal ((r : ℝ) * (volume (splitCell f m hm)).toReal) :=
        ENNReal.ofReal_le_ofReal hside.2
  · rw [hright]
    calc
      volume (splitCell f m hm \ (splitCell f m hm ∩ Set.Ioi m)) ≤
          volume (splitCell f m hm ∩ Set.Iio m) :=
        volume_splitCell_diff_right_le_left f hm
      _ = ENNReal.ofReal (volume (splitCell f m hm ∩ Set.Iio m)).toReal := by
        rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal ((r : ℝ) * (volume (splitCell f m hm)).toReal) :=
        ENNReal.ofReal_le_ofReal hside.1
end LISPowerLaw.Proofs.BalancedCells

end
