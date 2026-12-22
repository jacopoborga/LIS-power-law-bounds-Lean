module

public import Mathlib


@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp

/-- At exact first and second barrier values, the two endpoint densities multiply to the inverse
square-root of the remaining bridge interval. -/
theorem product_hit_endpoint_densities
    {s α y : ℝ} (hs1 : s < 1) (hα1 : α < 1) :
    ((1 - s) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-y ^ 2 / (2 * (1 - s)))) *
    ((1 - α) ^ (-(1 / 2 : ℝ)) *
      Real.exp (y ^ 2 / (2 * (1 - s)))) =
      ((1 - s) * (1 - α)) ^ (-(1 / 2 : ℝ)) := by
  have hspos : 0 < 1 - s := by linarith
  have hαpos : 0 < 1 - α := by linarith
  have hnorm : (1 - s) ^ (-(1 / 2 : ℝ)) * (1 - α) ^ (-(1 / 2 : ℝ)) =
      ((1 - s) * (1 - α)) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.mul_rpow (le_of_lt hspos) (le_of_lt hαpos)]
  have hexp : Real.exp (-y ^ 2 / (2 * (1 - s))) *
      Real.exp (y ^ 2 / (2 * (1 - s))) = 1 := by
    rw [← Real.exp_add]
    rw [show -y ^ 2 / (2 * (1 - s)) + y ^ 2 / (2 * (1 - s)) = 0 by ring,
      Real.exp_zero]
  calc
    ((1 - s) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-y ^ 2 / (2 * (1 - s)))) *
      ((1 - α) ^ (-(1 / 2 : ℝ)) *
        Real.exp (y ^ 2 / (2 * (1 - s)))) =
        ((1 - s) ^ (-(1 / 2 : ℝ)) * (1 - α) ^ (-(1 / 2 : ℝ))) *
          (Real.exp (-y ^ 2 / (2 * (1 - s))) *
            Real.exp (y ^ 2 / (2 * (1 - s)))) := by ring
    _ = ((1 - s) * (1 - α)) ^ (-(1 / 2 : ℝ)) := by rw [hexp, mul_one, hnorm]

/-- The same cancellation after interpreting the densities as extended nonnegative reals. -/
theorem ennreal_product_hit_endpoint_densities
    {s α y : ℝ} (hs1 : s < 1) (hα1 : α < 1) :
    ENNReal.ofReal ((1 - s) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-y ^ 2 / (2 * (1 - s)))) *
    ENNReal.ofReal ((1 - α) ^ (-(1 / 2 : ℝ)) *
      Real.exp (y ^ 2 / (2 * (1 - s)))) =
      ENNReal.ofReal (((1 - s) * (1 - α)) ^ (-(1 / 2 : ℝ))) := by
  rw [← ENNReal.ofReal_mul (by positivity :
    0 ≤ (1 - s) ^ (-(1 / 2 : ℝ)) * Real.exp (-y ^ 2 / (2 * (1 - s)))),
    product_hit_endpoint_densities hs1 hα1]
end LISPowerLaw.Proofs.BridgeDecomp

end
