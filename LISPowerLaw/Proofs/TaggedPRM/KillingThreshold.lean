module

public import Mathlib

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- A logarithmic jump is larger than `log 2` exactly when the left length exceeds twice the
current length. -/
theorem log_two_lt_log_ratio_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log 2 < Real.log y - Real.log x ↔ x < y - x := by
  have hlogmul : Real.log (2 * x) = Real.log 2 + Real.log x := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hx)]
  have hmul : Real.log 2 < Real.log y - Real.log x ↔ 2 * x < y := by
    rw [lt_sub_iff_add_lt, ← hlogmul]
    exact Real.log_lt_log_iff (mul_pos (by norm_num) hx) hy
  have harith : 2 * x < y ↔ x < y - x := by
    constructor <;> intro h <;> linarith
  exact hmul.trans harith

end LISPowerLaw.Proofs.TaggedPRM

end
