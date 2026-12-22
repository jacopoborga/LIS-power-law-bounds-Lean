module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.MGFAnalytic

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LISPowerLaw.Proofs.Brownian

private lemma deriv_step (v : ℝ) (p p' q : ℝ → ℝ) (hp : ∀ t, HasDerivAt p (p' t) t)
    (hq : ∀ t, p' t + p t * (v * t) = q t) :
    deriv (fun t : ℝ => p t * Real.exp (v * t ^ 2 / 2)) =
      fun t => q t * Real.exp (v * t ^ 2 / 2) := by
  ext t
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (v * t ^ 2 / 2))
      (Real.exp (v * t ^ 2 / 2) * (v * t)) t := by
    have := (((hasDerivAt_pow 2 t).const_mul v).div_const 2).exp
    convert this using 1
    simp
    ring
  have h := (hp t).mul h2
  have h' : deriv (fun t : ℝ => p t * Real.exp (v * t ^ 2 / 2)) t = _ := h.deriv
  rw [h', ← hq t]
  ring

/-- The fourth moment of a centered real Gaussian. -/
public theorem integral_pow_four_gaussianReal (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := fun t => hasDerivAt_const t _
  have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (v : ℝ) * t) (v : ℝ) t := fun t => by
    simpa using (hasDerivAt_id t).const_mul (v : ℝ)
  have h3 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (v : ℝ) + (v : ℝ) ^ 2 * t ^ 2)
      (2 * (v : ℝ) ^ 2 * t) t := fun t => by
    have := (hasDerivAt_const t (v : ℝ)).add ((hasDerivAt_pow 2 t).const_mul ((v : ℝ) ^ 2))
    convert this using 1
    simp
    ring
  have h4 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 3 * (v : ℝ) ^ 2 * t + (v : ℝ) ^ 3 * t ^ 3)
      (3 * (v : ℝ) ^ 2 + 3 * (v : ℝ) ^ 3 * t ^ 2) t := fun t => by
    have := ((hasDerivAt_id t).const_mul (3 * (v : ℝ) ^ 2)).add
      ((hasDerivAt_pow 3 t).const_mul ((v : ℝ) ^ 3))
    convert this using 1
    · ext y; simp
    · simp
      ring
  have s1 := deriv_step v (fun _ => 1) _ (fun t => (v : ℝ) * t) h1 (fun t => by ring)
  have s2 := deriv_step v (fun t => (v : ℝ) * t) _ (fun t => (v : ℝ) + (v : ℝ) ^ 2 * t ^ 2)
    h2 (fun t => by ring)
  have s3 := deriv_step v (fun t => (v : ℝ) + (v : ℝ) ^ 2 * t ^ 2) _
    (fun t => 3 * (v : ℝ) ^ 2 * t + (v : ℝ) ^ 3 * t ^ 3) h3 (fun t => by ring)
  have s4 := deriv_step v (fun t => 3 * (v : ℝ) ^ 2 * t + (v : ℝ) ^ 3 * t ^ 3) _
    (fun t => 3 * (v : ℝ) ^ 2 + 6 * (v : ℝ) ^ 3 * t ^ 2 + (v : ℝ) ^ 4 * t ^ 4) h4
    (fun t => by ring)
  calc ∫ x, x ^ 4 ∂gaussianReal 0 v
      = iteratedDeriv 4 (mgf (fun x ↦ x) (gaussianReal 0 v)) 0 := by
        rw [iteratedDeriv_mgf_zero] <;> simp
    _ = 3 * (v : ℝ) ^ 2 := by
        rw [mgf_fun_id_gaussianReal]
        have e0 : (fun t : ℝ => Real.exp (0 * t + (v : ℝ) * t ^ 2 / 2)) =
            fun t : ℝ => (fun _ : ℝ => (1 : ℝ)) t * Real.exp ((v : ℝ) * t ^ 2 / 2) := by
          ext t; simp
        rw [e0, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
          s1, s2, s3, s4]
        simp

end LISPowerLaw.Proofs.Brownian
