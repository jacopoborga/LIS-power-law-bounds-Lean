module

public import LISPowerLaw.Proofs.UpperExponent.ScalarBounds

/-! Scalar rounding estimate used in Proposition 5.1. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Discarding

open LISPowerLaw

/-- The floor in the balanced-height cutoff costs at most the factor two
allowed in the survival estimate. -/
theorem balanced_survival_rounding_bound
    (p : Set.Ioo (0 : ℝ) 1)
    (β : Set.Ioo (0 : ℝ) (Real.log 2)) (δ : Set.Ioi (0 : ℝ))
    (hatt : lambdaUpper p = min ((β : ℝ) * δ)
      (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ + kappaStar p γ (expNeg β)))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (expNeg β : ℝ) ^ ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊ ≤
      2 * ε ^ (lambdaUpper p) := by
  have hround := LISPowerLaw.Proofs.UpperExponent.rounding_bounds β δ ε hε0 hε1
  have hlambda : lambdaUpper p ≤ (β : ℝ) * δ := by
    rw [hatt]
    exact min_le_left _ _
  have hpow : ε ^ ((β : ℝ) * δ) ≤ ε ^ (lambdaUpper p) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le hlambda
  have hrpos : 0 < (expNeg β : ℝ) :=
    lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (expNeg β).property.1
  calc
    (expNeg β : ℝ) ^ ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊
        ≤ (expNeg β : ℝ)⁻¹ * ε ^ ((β : ℝ) * δ) := hround.1
    _ ≤ (expNeg β : ℝ)⁻¹ * ε ^ (lambdaUpper p) :=
      mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hrpos.le)
    _ ≤ 2 * ε ^ (lambdaUpper p) := by
      exact mul_le_mul_of_nonneg_right hround.2.2.le (Real.rpow_nonneg hε0.le _)

end LISPowerLaw.Proofs.Paper.Discarding

end
