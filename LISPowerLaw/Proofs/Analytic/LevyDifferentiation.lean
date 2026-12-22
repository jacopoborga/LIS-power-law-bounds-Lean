module

public import Mathlib
public import LISPowerLaw.Proofs.Analytic.ExponentialIntegrability

/-! Differentiation of the tagged Lévy exponent under the integral sign. -/

@[expose] public section

noncomputable section

namespace LISPowerLaw.Proofs.Analytic

open MeasureTheory Set Real Filter Topology

def levySWeight (p : Set.Ioo (0 : ℝ) 1) (x : ℝ) : ℝ :=
  (Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
    (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x

def levyDensity (x : ℝ) : ℝ :=
  2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)

def phiSIntegralExtension (p : Set.Ioo (0 : ℝ) 1) (q : ℝ) : ℝ :=
  ∫ x : ℝ, (1 - Real.exp (-(q * x))) * levySWeight p x * levyDensity x ∂(volume.restrict (Ioi 0))

/-- The real-parameter extension restricts to the frozen `PhiS` function on its domain. -/
theorem phiSIntegralExtension_eq_PhiS (p : Set.Ioo (0 : ℝ) 1)
    (q : Set.Ioi (-(1 / 2 : ℝ))) :
    phiSIntegralExtension p (q : ℝ) = LISPowerLaw.PhiS p q := by
  simp [phiSIntegralExtension, levySWeight, levyDensity, LISPowerLaw.PhiS]
end LISPowerLaw.Proofs.Analytic

end
