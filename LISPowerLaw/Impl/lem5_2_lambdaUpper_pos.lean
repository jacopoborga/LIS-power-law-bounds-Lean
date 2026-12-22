module

public import Mathlib
public import LISPowerLaw.Frozen.D113_positiveSplitSiblingPiece
public import LISPowerLaw.Frozen.D193_IsSubordinatorWithDriftAndLevyMeasure
public import LISPowerLaw.Frozen.D194_IsNonArithmeticLevyPair
public import LISPowerLaw.Frozen.D195_NotDiscardedAbove
public import LISPowerLaw.Proofs.Paper.Literal.Lem5_2

/-! Provider of `LISPowerLaw.Paper.lem5_2_lambdaUpper_pos` (frozen in `LISPowerLaw/Frozen/T202_lem5_2_lambdaUpper_pos.lean`). This module must never import the
frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Provider: the statement is proved in landed code as `LISPowerLaw.Proofs.Paper.Literal.lem5_2_lambdaUpper_pos`. -/
theorem lem5_2_lambdaUpper_pos (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    0 < lambdaUpper ⟨p, hp0, hp1⟩ :=

  by apply LISPowerLaw.Proofs.Paper.Literal.lem5_2_lambdaUpper_pos <;> assumption

end LISPowerLaw.Impl

end
