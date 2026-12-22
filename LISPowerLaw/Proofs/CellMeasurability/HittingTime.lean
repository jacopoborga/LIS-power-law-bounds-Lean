module

public import Mathlib
public import LISPowerLaw.Frozen.D77_taggedHittingTime
public import LISPowerLaw.Frozen.S78_taggedHittingTime_set_nonempty
public import LISPowerLaw.Frozen.S76_taggedFragmentLength_antitone
public import LISPowerLaw.Proofs.CellMeasurability.Lengths

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.CellMeasurability

theorem measurable_taggedHittingTime (ε : Set.Ioi (0 : ℝ)) :
    Measurable fun z : C(I, ℝ) × I => taggedHittingTime z.1 z.2 ε := by
  let fallback : C(I, ℝ) × I → ℝ := fun z => max (z.1 z.2) 0 + 1
  have hfallback : Measurable fallback := by
    dsimp [fallback]
    exact ((continuous_eval.measurable.comp
      (measurable_fst.prodMk measurable_snd)).max measurable_const).add measurable_const
  let ratInf : C(I, ℝ) × I → ℝ := fun z =>
    ⨅ q : ℚ, if 0 < (q : ℝ) ∧ taggedFragmentLength z.1 z.2 q < ε then q else fallback z
  have hratInf : Measurable ratInf := by
    apply Measurable.iInf
    intro q
    have hF : Measurable fun z : C(I, ℝ) × I => taggedFragmentLength z.1 z.2 q := by
      exact measurable_taggedFragmentLength.comp
        (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    by_cases hq : 0 < (q : ℝ)
    · have hcond : MeasurableSet {z : C(I, ℝ) × I |
          taggedFragmentLength z.1 z.2 q < ε} := measurableSet_lt hF measurable_const
      simpa [ratInf, hq] using (Measurable.ite hcond measurable_const hfallback)
    · simpa [ratInf, hq] using hfallback
  have heq :
      (fun z : C(I, ℝ) × I => taggedHittingTime z.1 z.2 ε) = ratInf := by
    funext z
    dsimp [ratInf, fallback]
    let S : Set ℝ := {h | 0 < h ∧ taggedFragmentLength z.1 z.2 h < ε}
    let C : ℝ := max (z.1 z.2) 0 + 1
    have hC : C ∈ S := by
      dsimp [C, S]
      refine ⟨by have := le_max_right (z.1 z.2) 0; linarith, ?_⟩
      have hnot : (z.2 : I) ∉ excursionFragment z.1 (max (z.1 z.2) 0 + 1) := by
        rintro ⟨-, h⟩
        have := le_max_left (z.1 z.2) 0
        linarith
      simp only [taggedFragmentLength, taggedCell, connectedComponentIn_eq_empty hnot,
        measure_empty, ENNReal.toReal_zero]
      exact ε.2
    have hS := taggedHittingTime_set_nonempty z.1 z.2 ε
    have hbounded : BddBelow S := by
      simpa [S] using hS.2
    have hrat_mem (q : ℚ) (hq : 0 < (q : ℝ) ∧
        taggedFragmentLength z.1 z.2 q < ε) : (q : ℝ) ∈ S := hq
    have hQbound : BddBelow (Set.range fun q : ℚ =>
        if 0 < (q : ℝ) ∧ taggedFragmentLength z.1 z.2 q < ε then (q : ℝ) else C) := by
      refine ⟨0, ?_⟩
      rintro x ⟨q, rfl⟩
      by_cases hq : 0 < (q : ℝ) ∧ taggedFragmentLength z.1 z.2 q < ε
      · change 0 ≤ (if 0 < (q : ℝ) ∧ taggedFragmentLength z.1 z.2 q < ε then (q : ℝ) else C)
        rw [ite_eq_left hq]
        exact hq.1.le
      · change 0 ≤ (if 0 < (q : ℝ) ∧ taggedFragmentLength z.1 z.2 q < ε then (q : ℝ) else C)
        rw [ite_eq_right hq]
        dsimp [C]
        positivity
    have hQle (y : ℝ) (hy : y ∈ S) :
        (⨅ q : ℚ, if 0 < (q : ℝ) ∧ taggedFragmentLength z.1 z.2 q < ε then (q : ℝ) else C) ≤ y := by
      by_contra hnot
      have hyQ : y < ⨅ q : ℚ,
          if 0 < (q : ℝ) ∧ taggedFragmentLength z.1 z.2 q < ε then (q : ℝ) else C := lt_of_not_ge hnot
      obtain ⟨q, hyq, hqQ⟩ := exists_rat_btwn hyQ
      have hqpos : 0 < (q : ℝ) := lt_trans hy.1 hyq
      have hqF : taggedFragmentLength z.1 z.2 q < ε := by
        exact lt_of_le_of_lt
          (taggedFragmentLength_antitone z.1 z.2 (le_of_lt hyq)) hy.2
      have hqvalid : 0 < (q : ℝ) ∧ taggedFragmentLength z.1 z.2 q < ε := ⟨hqpos, hqF⟩
      have hQq := ciInf_le hQbound q
      have hQq' : (⨅ q : ℚ,
          if 0 < (q : ℝ) ∧ taggedFragmentLength z.1 z.2 q < ε then (q : ℝ) else C) ≤ (q : ℝ) := by
        simpa [hqvalid] using hQq
      linarith
    change sInf S = _
    apply le_antisymm
    · apply le_ciInf
      intro q
      by_cases hq : 0 < (q : ℝ) ∧ taggedFragmentLength z.1 z.2 q < ε
      · rw [ite_eq_left hq]
        exact csInf_le hbounded (hrat_mem q hq)
      · rw [ite_eq_right hq]
        exact csInf_le hbounded hC
    · apply le_csInf hS.1
      intro y hy
      exact hQle y hy
  rw [heq]
  exact hratInf

end LISPowerLaw.Proofs.CellMeasurability

end
