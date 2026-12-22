module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace LISPowerLaw.Proofs.Assembly

open LISPowerLaw

def flipSign : Sign → Sign
  | .plus => .minus
  | .minus => .plus
theorem measurable_flipSign : Measurable flipSign := by
  fun_prop

def flipSigns (s : ℕ → Sign) : ℕ → Sign := fun j => flipSign (s j)

theorem measurable_flipSigns : Measurable flipSigns :=
  measurable_pi_iff.2 fun j => measurable_flipSign.comp (measurable_pi_apply j)

theorem bernoulli_flip (p q : I) (hq : q = unitInterval.symm p) :
    (bernoulliMeasure Sign.plus Sign.minus p).map flipSign =
      bernoulliMeasure Sign.plus Sign.minus q := by
  rw [hq, map_bernoulliMeasure]
  simp [bernoulliMeasure_def, flipSign, unitInterval.symm_symm, add_comm]

end LISPowerLaw.Proofs.Assembly

end
