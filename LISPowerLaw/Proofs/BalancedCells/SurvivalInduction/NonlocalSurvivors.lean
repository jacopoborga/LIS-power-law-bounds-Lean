module

public import Mathlib
public import LISPowerLaw.Proofs.BalancedCells.SurvivalInduction

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem volume_nonlocal_survivors_in_balancedSplit_le (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (η : I → Set I) (hη : IsDiscardingRule f w η)
    (r : Set.Ioo (1 / 2 : ℝ) 1) {k : ℕ} (hk : 0 < k) {m t : I}
    (hm : m ∈ Set.Ioo (0 : I) 1) (hsg : MinSign f w m Sign.minus)
    (hbal : max (volume (splitCell f m
        (minSign_splitCellWitness f w m Sign.minus hm hsg) ∩ Set.Iio m)).toReal
      (volume (splitCell f m
        (minSign_splitCellWitness f w m Sign.minus hm hsg) ∩ Set.Ioi m)).toReal ≤
      (r : ℝ) * ((volume (splitCell f m
        (minSign_splitCellWitness f w m Sign.minus hm hsg) ∩ Set.Iio m)).toReal +
        (volume (splitCell f m
        (minSign_splitCellWitness f w m Sign.minus hm hsg) ∩ Set.Ioi m)).toReal))
    (ht : t ∈ splitCell f m
      (minSign_splitCellWitness f w m Sign.minus hm hsg))
    (hrank : nthBalancedNegHeight f w r t k = (f m : EReal))
    (htFrag : t ∈ excursionFragment f (f m)) :
    volume {v : I | NotDiscardedUpTo f w η r v k ∧
        v ∈ splitCell f m (minSign_splitCellWitness f w m Sign.minus hm hsg) ∧
        ¬ IsLocalMin (fun x : I => f x) v} ≤
      ENNReal.ofReal ((r : ℝ) * (volume (splitCell f m
        (minSign_splitCellWitness f w m Sign.minus hm hsg))).toReal) := by
  let hmS := minSign_splitCellWitness f w m Sign.minus hm hsg
  have hsubset : {v : I | NotDiscardedUpTo f w η r v k ∧ v ∈ splitCell f m hmS ∧
      ¬ IsLocalMin (fun x : I => f x) v} ⊆ splitCell f m hmS \ η m := by
    intro v hv
    have hrankv := nthBalancedNegHeight_eq_of_mem_splitCell_rank f hf w r
      hk hsg hmS hbal ht hv.2.1 hrank htFrag hv.2.2
    have hlevel : (f m : EReal) ≤ nthBalancedNegHeight f w r v k := by
      rw [hrankv]
    exact ⟨hv.2.1, hv.1 m hm hsg hv.2.1 hlevel⟩
  rcases hη m hm hsg with hleft | hright | hempty
  · calc
      volume {v : I | NotDiscardedUpTo f w η r v k ∧ v ∈ splitCell f m hmS ∧
          ¬ IsLocalMin (fun x : I => f x) v} ≤ volume (splitCell f m hmS \ η m) :=
        measure_mono hsubset
      _ ≤ ENNReal.ofReal ((r : ℝ) * (volume (splitCell f m hmS)).toReal) :=
        balanced_splitCell_discard_complement_volume_le f hmS r hbal (Or.inl hleft)
  · calc
      volume {v : I | NotDiscardedUpTo f w η r v k ∧ v ∈ splitCell f m hmS ∧
          ¬ IsLocalMin (fun x : I => f x) v} ≤ volume (splitCell f m hmS \ η m) :=
        measure_mono hsubset
      _ ≤ ENNReal.ofReal ((r : ℝ) * (volume (splitCell f m hmS)).toReal) :=
        balanced_splitCell_discard_complement_volume_le f hmS r hbal (Or.inr hright)
  · have hemptySet : {v : I | NotDiscardedUpTo f w η r v k ∧ v ∈ splitCell f m hmS ∧
        ¬ IsLocalMin (fun x : I => f x) v} = ∅ := by
      ext v
      constructor
      · intro hv
        have hrankv := nthBalancedNegHeight_eq_of_mem_splitCell_rank f hf w r
          hk hsg hmS hbal ht hv.2.1 hrank htFrag hv.2.2
        exact False.elim (no_survivor_in_empty_rule_splitCell f w η r k hη hm hsg
          hv.1 (by rw [hrankv]) hv.2.1 hempty.2)
      · simp
    rw [hemptySet]
    simp


end LISPowerLaw.Proofs.BalancedCells

end
