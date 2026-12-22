module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign
public import LISPowerLaw.Frozen.D64_levyMeasureTagged
public import LISPowerLaw.Frozen.D65_levyMeasureSelected
public import LISPowerLaw.Frozen.D68_levyMeasureTagged_sigmaFinite

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem map_restrict_selected (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ((levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)).restrict
        {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus}).map Prod.fst =
      levyMeasureSelected ⟨p, hp0, hp1⟩ := by
  let L : Set (Set.Ioi (0 : ℝ)) := {x | (x : ℝ) ≤ Real.log 2}
  let H : Set (Set.Ioi (0 : ℝ)) := {x | Real.log 2 < (x : ℝ)}
  let ν : Measure Sign := bernoulliMeasure Sign.plus Sign.minus p
  let S : Set (Set.Ioi (0 : ℝ) × Sign) :=
    {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus}
  have hL : MeasurableSet L := measurableSet_le measurable_subtypeVal measurable_const
  have hH : MeasurableSet H := measurableSet_lt measurable_const measurable_subtypeVal
  have hplus : MeasurableSet ({Sign.plus} : Set Sign) := measurableSet_singleton _
  have hsplit : S = L ×ˢ Set.univ ∪ H ×ˢ {Sign.plus} := by
    ext y
    rcases y with ⟨x, sg⟩
    by_cases hx : (x : ℝ) ≤ Real.log 2
    · simp [S, L, H, hx]
    · have hx' : Real.log 2 < (x : ℝ) := lt_of_not_ge hx
      cases sg <;> simp [S, L, H, hx, hx']
  have hdisj : Disjoint (L ×ˢ Set.univ) (H ×ˢ {Sign.plus}) := by
    rw [Set.disjoint_left]
    intro y hyL hyH
    exact (not_lt_of_ge (show (y.1 : ℝ) ≤ Real.log 2 from hyL.1)) hyH.1
  have hbernoulli : ν.restrict {Sign.plus} = Real.toNNReal p • Measure.dirac Sign.plus := by
    change (bernoulliMeasure Sign.plus Sign.minus p).restrict {Sign.plus} = _
    rw [bernoulliMeasure_def]
    simp
    congr 1
    change NNReal.mk (p : ℝ) hp0.le = (p : ℝ).toNNReal
    rw [Real.toNNReal_of_nonneg hp0.le]
  calc
    ((levyMeasureTagged.prod ν).restrict S).map Prod.fst =
        ((levyMeasureTagged.restrict L).prod ν +
          (levyMeasureTagged.restrict H).prod (ν.restrict {Sign.plus})).map Prod.fst := by
      rw [hsplit, Measure.restrict_union hdisj (hH.prod hplus),
        ← Measure.prod_restrict, ← Measure.prod_restrict]
      rw [Measure.restrict_univ]
    _ = levyMeasureTagged.restrict L +
        Real.toNNReal p • levyMeasureTagged.restrict H := by
      rw [Measure.map_add _ _ measurable_fst, Measure.map_fst_prod,
        Measure.map_fst_prod, hbernoulli]
      simp [ν]
    _ = levyMeasureSelected ⟨p, hp0, hp1⟩ := by
      simp [levyMeasureSelected, L, H]

end LISPowerLaw.Proofs.TaggedPRM

end
