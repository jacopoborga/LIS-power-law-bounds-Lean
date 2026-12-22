module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign
public import LISPowerLaw.Frozen.D64_levyMeasureTagged
public import LISPowerLaw.Frozen.D66_levyMeasureKilling
public import LISPowerLaw.Frozen.D68_levyMeasureTagged_sigmaFinite

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem map_restrict_killing (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ((levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)).restrict
        {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}).map Prod.fst =
      levyMeasureKilling ⟨p, hp0, hp1⟩ := by
  let H : Set (Set.Ioi (0 : ℝ)) := {x | Real.log 2 < (x : ℝ)}
  let ν : Measure Sign := bernoulliMeasure Sign.plus Sign.minus p
  let S : Set (Set.Ioi (0 : ℝ) × Sign) :=
    {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}
  have hH : MeasurableSet H := measurableSet_lt measurable_const measurable_subtypeVal
  have hminus : MeasurableSet ({Sign.minus} : Set Sign) := measurableSet_singleton _
  have hS : MeasurableSet S := hH.prod hminus
  have hbern : ν.restrict {Sign.minus} = Real.toNNReal (1 - (p : ℝ)) •
      Measure.dirac Sign.minus := by
    change (bernoulliMeasure Sign.plus Sign.minus p).restrict {Sign.minus} = _
    rw [bernoulliMeasure_def]
    simp
    congr 1
    change NNReal.mk (σ p : ℝ) (σ p).property.1 = (1 - (p : ℝ)).toNNReal
    apply NNReal.coe_injective
    change (σ p : ℝ) = ((1 - (p : ℝ)).toNNReal : ℝ)
    rw [unitInterval.coe_symm_eq, Real.coe_toNNReal',
      max_eq_left (by linarith : 0 ≤ 1 - (p : ℝ))]
  have hSet : S = H ×ˢ {Sign.minus} := by
    ext y
    rcases y with ⟨x, sg⟩
    simp [S, H]
  calc
    ((levyMeasureTagged.prod ν).restrict S).map Prod.fst =
        ((levyMeasureTagged.restrict H).prod (ν.restrict {Sign.minus})).map Prod.fst := by
      rw [hSet, ← Measure.prod_restrict]
    _ = Real.toNNReal (1 - (p : ℝ)) • levyMeasureTagged.restrict H := by
      rw [Measure.map_fst_prod, hbern]
      simp
    _ = levyMeasureKilling ⟨p, hp0, hp1⟩ := by
      simp [levyMeasureKilling, H]

end LISPowerLaw.Proofs.TaggedPRM

end
