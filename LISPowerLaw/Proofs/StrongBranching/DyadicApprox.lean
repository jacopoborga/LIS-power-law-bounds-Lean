module

public import Mathlib

/-! Elementary bounds for the dyadic ceiling used to discretize a finite stopping height. -/

@[expose] public section

namespace LISPowerLaw.Proofs.StrongBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- The least dyadic level on the mesh `2⁻ⁿ` which is at least `x`. -/
noncomputable def dyadicCeiling (x : ℝ) (n : ℕ) : ℝ :=
  (Nat.ceil (x * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n

/-- A nonnegative height lies between its dyadic ceiling and that ceiling's mesh interval. -/
theorem dyadicCeiling_bounds (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    x ≤ dyadicCeiling x n ∧ dyadicCeiling x n < x + 1 / (2 : ℝ) ^ n := by
  have hp : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) _
  constructor
  · rw [dyadicCeiling, le_div_iff₀ hp]
    exact Nat.le_ceil (x * (2 : ℝ) ^ n)
  · rw [dyadicCeiling, div_lt_iff₀ hp]
    have hc := Nat.ceil_lt_add_one (mul_nonneg hx (le_of_lt hp))
    calc
      (Nat.ceil (x * (2 : ℝ) ^ n) : ℝ) < x * (2 : ℝ) ^ n + 1 := hc
      _ = (x + 1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n := by field_simp

/-- Dyadic ceilings converge to the height from above. -/
theorem tendsto_dyadicCeiling (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n => dyadicCeiling x n) atTop (𝓝 x) := by
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hmesh : Tendsto (fun n : ℕ => 1 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp hpow
    convert h using 1
    ext n
    change 1 / (2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹
    exact one_div _
  have hright : Tendsto (fun n : ℕ => x + 1 / (2 : ℝ) ^ n) atTop (𝓝 x) := by
    simpa only [add_zero] using tendsto_const_nhds.add hmesh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hright
  · exact Eventually.of_forall fun n => (dyadicCeiling_bounds x hx n).1
  · exact Eventually.of_forall fun n => (dyadicCeiling_bounds x hx n).2.le

/-- A dyadic ceiling equals the `(k+1)`-st grid point exactly on its half-open height band. -/
theorem dyadicCeiling_eq_succ_div_iff (x : ℝ) (n k : ℕ) :
    dyadicCeiling x n = ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ↔
      (k : ℝ) / (2 : ℝ) ^ n < x ∧
        x ≤ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
  have hp : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) _
  change ((Nat.ceil (x * (2 : ℝ) ^ n) : ℕ) : ℝ) / (2 : ℝ) ^ n = _ ↔ _
  constructor
  · intro h
    have hceil : Nat.ceil (x * (2 : ℝ) ^ n) = k + 1 := by
      exact_mod_cast (div_left_inj₀ hp.ne').mp h
    have hc := (Nat.ceil_eq_iff (by omega : k + 1 ≠ 0)).mp hceil
    constructor
    · apply (div_lt_iff₀ hp).2
      simpa using hc.1
    · apply (le_div_iff₀ hp).2
      exact hc.2
  · rintro ⟨hlo, hhi⟩
    apply (div_left_inj₀ hp.ne').mpr
    exact_mod_cast (Nat.ceil_eq_iff (by omega : k + 1 ≠ 0)).2
      (show ((k + 1 - 1 : ℕ) : ℝ) < x * (2 : ℝ) ^ n ∧
        x * (2 : ℝ) ^ n ≤ (k + 1 : ℕ) by
        constructor
        · simpa using (div_lt_iff₀ hp).1 hlo
        · exact (le_div_iff₀ hp).1 hhi)

/-- Refining the dyadic mesh can only lower the ceiling. -/
theorem dyadicCeiling_succ_le (x : ℝ) (n : ℕ) :
    dyadicCeiling x (n + 1) ≤ dyadicCeiling x n := by
  have hp : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) _
  have hceil : Nat.ceil (x * (2 : ℝ) ^ (n + 1)) ≤
      2 * Nat.ceil (x * (2 : ℝ) ^ n) := by
    apply Nat.ceil_le.mpr
    rw [pow_succ]
    push_cast
    nlinarith [Nat.le_ceil (x * (2 : ℝ) ^ n)]
  have hceil' : (Nat.ceil (x * (2 : ℝ) ^ (n + 1)) : ℝ) ≤
      2 * (Nat.ceil (x * (2 : ℝ) ^ n) : ℝ) := by
    exact_mod_cast hceil
  unfold dyadicCeiling
  rw [pow_succ]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    (Nat.ceil (x * (2 : ℝ) ^ (n + 1)) : ℝ) * (2 : ℝ) ^ n ≤
        (2 * (Nat.ceil (x * (2 : ℝ) ^ n) : ℝ)) * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right hceil' (le_of_lt hp)
    _ = (Nat.ceil (x * (2 : ℝ) ^ n) : ℝ) * ((2 : ℝ) ^ n * 2) := by ring
end LISPowerLaw.Proofs.StrongBranching

end
