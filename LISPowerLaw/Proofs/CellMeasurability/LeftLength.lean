module

public import Mathlib
public import LISPowerLaw.Frozen.D75_taggedFragmentLengthLeft
public import LISPowerLaw.Frozen.S76_taggedFragmentLength_antitone
public import LISPowerLaw.Proofs.CellMeasurability.Lengths

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.CellMeasurability

private theorem taggedFragmentLength_nonneg (f : C(I, ℝ)) (t : I) (h : ℝ) :
    0 ≤ taggedFragmentLength f t h := by
  unfold taggedFragmentLength
  exact ENNReal.toReal_nonneg

private theorem taggedFragmentLength_le_one (f : C(I, ℝ)) (t : I) (h : ℝ) :
    taggedFragmentLength f t h ≤ 1 := by
  unfold taggedFragmentLength
  have hvol : volume (taggedCell f t h) ≤ (1 : ℝ≥0∞) := calc
    volume (taggedCell f t h) ≤ volume Set.univ := measure_mono (Set.subset_univ _)
    _ = 1 := by simp
  have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hvol
  simpa using hreal

private theorem taggedFragmentLengthLeft_eq_ratInf (f : C(I, ℝ)) (t : I) (h : ℝ) :
    taggedFragmentLengthLeft f t h =
      ⨅ q : ℚ, if (q : ℝ) < h then taggedFragmentLength f t q else 1 := by
  change (⨅ l : Set.Iio h, taggedFragmentLength f t l) = _
  let L : ℝ := ⨅ l : Set.Iio h, taggedFragmentLength f t l
  let R : ℝ := ⨅ q : ℚ, if (q : ℝ) < h then taggedFragmentLength f t q else 1
  have hLbound : BddBelow (Set.range fun l : Set.Iio h => taggedFragmentLength f t l) := by
    refine ⟨0, ?_⟩
    rintro x ⟨l, rfl⟩
    exact taggedFragmentLength_nonneg f t l
  have hRbound : BddBelow (Set.range fun q : ℚ =>
      if (q : ℝ) < h then taggedFragmentLength f t q else 1) := by
    refine ⟨0, ?_⟩
    rintro x ⟨q, rfl⟩
    by_cases hq : (q : ℝ) < h
    · simp [hq, taggedFragmentLength_nonneg]
    · simp [hq]
  have hLle_one : L ≤ 1 := by
    let l : Set.Iio h := ⟨h - 1, sub_lt_self h zero_lt_one⟩
    exact (ciInf_le hLbound l).trans (taggedFragmentLength_le_one f t l)
  apply le_antisymm
  · apply le_ciInf
    intro q
    by_cases hq : (q : ℝ) < h
    · simpa [hq] using (ciInf_le hLbound (⟨q, hq⟩ : Set.Iio h))
    · simpa [hq] using hLle_one
  · apply le_ciInf
    intro l
    obtain ⟨q, hlq, hqh⟩ := exists_rat_btwn l.2
    have hqterm : (if (q : ℝ) < h then taggedFragmentLength f t q else 1) =
        taggedFragmentLength f t q := by simp [hqh]
    calc
      R ≤ (if (q : ℝ) < h then taggedFragmentLength f t q else 1) := ciInf_le hRbound q
      _ = taggedFragmentLength f t q := hqterm
      _ ≤ taggedFragmentLength f t l :=
        taggedFragmentLength_antitone f t (le_of_lt hlq)

theorem measurable_taggedFragmentLengthLeft :
    Measurable fun z : C(I, ℝ) × I × ℝ => taggedFragmentLengthLeft z.1 z.2.1 z.2.2 := by
  let R : C(I, ℝ) × I × ℝ → ℝ := fun z =>
    ⨅ q : ℚ, if (q : ℝ) < z.2.2 then taggedFragmentLength z.1 z.2.1 q else 1
  have hR : Measurable R := by
    apply Measurable.iInf
    intro q
    have hF : Measurable fun z : C(I, ℝ) × I × ℝ =>
        taggedFragmentLength z.1 z.2.1 q := by
      exact measurable_taggedFragmentLength.comp
        (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk measurable_const))
    have hcond : MeasurableSet {z : C(I, ℝ) × I × ℝ | (q : ℝ) < z.2.2} :=
      measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)
    exact Measurable.ite hcond hF measurable_const
  have heq : (fun z : C(I, ℝ) × I × ℝ =>
      taggedFragmentLengthLeft z.1 z.2.1 z.2.2) = R := by
    funext z
    exact taggedFragmentLengthLeft_eq_ratInf z.1 z.2.1 z.2.2
  rw [heq]
  exact hR

end LISPowerLaw.Proofs.CellMeasurability

end
