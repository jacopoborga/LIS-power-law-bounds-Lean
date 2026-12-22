module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

namespace LISPowerLaw.Proofs.Brownian

open scoped ENNReal NNReal

/-- A dyadic geometric decay is summable whenever its exponent is positive. -/
theorem summable_dyadic_decay {α : ℝ} (hα : 0 < α) :
    Summable fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ) * α) := by
  let r : ℝ := (2 : ℝ) ^ (-α)
  have hr0 : 0 ≤ r := by
    dsimp [r]
    positivity
  have hr1 : r < 1 := by
    dsimp [r]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have heq (n : ℕ) : (2 : ℝ) ^ (-(n : ℝ) * α) = r ^ n := by
    dsimp [r]
    rw [show -(n : ℝ) * α = (-α) * (n : ℝ) by ring]
    exact Real.rpow_mul_natCast (by norm_num) (-α) n
  simpa only [heq] using summable_geometric_of_lt_one hr0 hr1

/-- The corresponding extended-real dyadic series has finite total mass. -/
theorem ennreal_tsum_dyadic_decay_ne_top {C α : ℝ} (hα : 0 < α) :
    (∑' n : ℕ, ENNReal.ofReal (C * (2 : ℝ) ^ (-(n : ℝ) * α))) ≠ ⊤ := by
  exact (summable_dyadic_decay hα).mul_left C |>.tsum_ofReal_ne_top

/-- The Markov threshold ratio has the expected Kolmogorov decay exponent. -/
theorem real_dyadic_markov_rate (γ p q : ℝ) (n : ℕ) :
    ((2 : ℝ) ^ (-(n : ℝ))) ^ q / ((2 : ℝ) ^ (-(γ * n)) ) ^ p =
      (2 : ℝ) ^ (-(n : ℝ) * (q - γ * p)) := by
  rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
    ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
    ← Real.rpow_sub (by norm_num : 0 < (2 : ℝ))]
  congr 1
  ring

/-- The exponent remaining after the grid union bound is positive for an admissible choice of γ. -/
theorem kolmogorov_grid_decay_exponent_pos {γ p q : ℝ} (hp : 0 < p)
    (hγq : γ < (q - 1) / p) : 0 < q - 1 - γ * p := by
  have hmul := (lt_div_iff₀ hp).1 hγq
  linarith

/-- Reciprocal dyadic mesh widths are real powers of two. -/
theorem real_dyadic_mesh (n : ℕ) :
    (1 : ℝ) / (2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
  rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast]
  simp

/-- The dyadic mesh width has the same value in extended nonnegative reals. -/
theorem ennreal_dyadic_mesh (n : ℕ) :
    ENNReal.ofNNReal (1 / (2 ^ n : ℝ≥0)) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ))) := by
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  exact real_dyadic_mesh n

/-- Counting dyadic cells removes one power from the tail exponent. -/
theorem real_dyadic_grid_rate (γ p q : ℝ) (n : ℕ) :
    (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (q - γ * p)) =
      (2 : ℝ) ^ (-(n : ℝ) * (q - 1 - γ * p)) := by
  rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
  congr 1
  ring

/-- A polynomial tail with exponent greater than one has finite extended-real mass. -/
theorem ennreal_tsum_nat_add_rpow_ne_top {C q : ℝ} (hq : 1 < q) :
    (∑' n : ℕ, ENNReal.ofReal (C / (n + 1 : ℝ) ^ q)) ≠ ⊤ := by
  have hs : Summable (fun n : ℕ => C / (n + 1 : ℝ) ^ q) := by
    have hs' := (Real.summable_one_div_nat_add_rpow 1 q).2 hq
    have hs'' : Summable (fun n : ℕ => 1 / (n + 1 : ℝ) ^ q) := by
      have heq : (fun n : ℕ => 1 / |(n : ℝ) + 1| ^ q) =
          fun n : ℕ => 1 / ((n : ℝ) + 1) ^ q := by
        funext n
        rw [abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)]
      rw [heq] at hs'
      exact hs'
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hs''.mul_left C
  exact hs.tsum_ofReal_ne_top

end LISPowerLaw.Proofs.Brownian

end
