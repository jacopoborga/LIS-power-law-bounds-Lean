module

public import Mathlib
public import LISPowerLaw.Proofs.Exponents.Positive

/-! Literal export of Lemma 5.2. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Literal

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem lem5_2_lambdaUpper_pos (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    0 < lambdaUpper ⟨p, hp0, hp1⟩ := by
  exact LISPowerLaw.Proofs.Exponents.lambdaUpper_pos ⟨p, hp0, hp1⟩

end LISPowerLaw.Proofs.Paper.Literal

end
