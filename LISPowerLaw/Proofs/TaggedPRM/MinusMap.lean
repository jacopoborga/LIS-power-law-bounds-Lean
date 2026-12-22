module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign
public import LISPowerLaw.Frozen.D64_levyMeasureTagged
public import LISPowerLaw.Frozen.D67_levyMeasureMinus
public import LISPowerLaw.Frozen.D68_levyMeasureTagged_sigmaFinite

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem map_restrict_minus (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ((levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)).restrict
        {y | y.2 = Sign.minus}).map Prod.fst = levyMeasureMinus ⟨p, hp0, hp1⟩ := by
  let ν : Measure Sign := bernoulliMeasure Sign.plus Sign.minus p
  let S : Set (Set.Ioi (0 : ℝ) × Sign) := {y | y.2 = Sign.minus}
  have hminus : MeasurableSet ({Sign.minus} : Set Sign) := measurableSet_singleton _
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
  have hset : S = Set.univ ×ˢ {Sign.minus} := by
    ext y
    rcases y with ⟨x, sg⟩
    simp [S]
  calc
    ((levyMeasureTagged.prod ν).restrict S).map Prod.fst =
        (levyMeasureTagged.prod (ν.restrict {Sign.minus})).map Prod.fst := by
      rw [hset, ← Measure.prod_restrict]
      rw [Measure.restrict_univ]
    _ = Real.toNNReal (1 - (p : ℝ)) • levyMeasureTagged := by
      rw [Measure.map_fst_prod, hbern]
      simp
    _ = levyMeasureMinus ⟨p, hp0, hp1⟩ := by
      simp [levyMeasureMinus]

end LISPowerLaw.Proofs.TaggedPRM

end
