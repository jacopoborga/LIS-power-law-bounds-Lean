module

public import Mathlib
public import LISPowerLaw.Frozen.D113_positiveSplitSiblingPiece
public import LISPowerLaw.Frozen.D193_IsSubordinatorWithDriftAndLevyMeasure

/-! Frozen anchor `LISPowerLaw.IsNonArithmeticLevyPair`. Do not edit: hashed in the frozen manifest. -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Non-arithmeticity of the drift and jump measure, in the sense of Bertoin,
van Harn and Steutel, COSOR 97-15, §2, p. 2. We count the pair `(d = 0, ν = 0)` as
arithmetic. BvHS leave its jump law undefined and Lemma 2.5 excludes it by `hν`. -/
def IsNonArithmeticLevyPair (d : ℝ≥0) (ν : Measure (Set.Ioi (0 : ℝ))) : Prop :=
  0 < d ∨ ν Set.univ = ⊤ ∨ ∀ r : ℝ, 0 < r → ν {x | ∀ n : ℤ, (x : ℝ) ≠ n * r} ≠ 0

-- SANITY: unit jumps are arithmetic exactly when the drift vanishes.

end LISPowerLaw

end
