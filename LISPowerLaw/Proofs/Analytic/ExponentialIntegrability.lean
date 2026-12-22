module

public import Mathlib
public import LISPowerLaw.Frozen.D30_PhiS
public import LISPowerLaw.Proofs.Analytic.LevyIntegrability
public import LISPowerLaw.Proofs.LambdaLower.Integrability
public import LISPowerLaw.Proofs.LambdaLower.Bounds

/-! Exponential moments and first derivatives of the tagged Lévy measure. -/

@[expose] public section

noncomputable section

namespace LISPowerLaw.Proofs.Analytic

open MeasureTheory Set Real

/-- The exponential difference is integrable below the critical rate. -/
theorem integrableOn_exp_mul_levyDensity (a : ℝ) (ha : a < 1 / 2) :
    IntegrableOn (fun x => (Real.exp (a * x) - 1) *
      (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3))) (Set.Ioi 0) := by
  have hq : -(1 / 2 : ℝ) < -a := by linarith
  convert (integrableOn_levyIntegrand (-a) hq).neg using 1
  funext x
  simp only [Pi.neg_apply]
  rw [show -((-a) * x) = a * x by ring]
  ring
end LISPowerLaw.Proofs.Analytic

end
