module

public import Mathlib

/-! Elementary bounds for the density in the definition of `PhiS`. -/

@[expose] public section

namespace LISPowerLaw.Proofs.LambdaLower

open Real

/-- The weight in `PhiS` lies between zero and one on the integration domain. -/
theorem phiS_weight_bounds (p : Set.Ioo (0 : ℝ) 1) {x : ℝ} (hx : 0 < x) :
    0 ≤ (Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
          (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x ∧
      (Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
          (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
  by_cases hxl : x ≤ Real.log 2
  · have hxlog : ¬ Real.log 2 < x := not_lt_of_ge hxl
    simp [Set.indicator, hx, hxl, hxlog]
  · have hxlog : Real.log 2 < x := lt_of_not_ge hxl
    simp [Set.indicator, hx, hxl, hxlog]
    exact ⟨p.2.1.le, p.2.2.le⟩

/-- The `PhiS` weight is strictly positive at every positive integration point. -/
theorem phiS_weight_pos (p : Set.Ioo (0 : ℝ) 1) {x : ℝ} (hx : 0 < x) :
    0 < (Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
        (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x := by
  by_cases hxl : x ≤ Real.log 2
  · have hxlog : ¬ Real.log 2 < x := not_lt_of_ge hxl
    simp [Set.indicator, hx, hxl, hxlog]
  · have hxlog : Real.log 2 < x := lt_of_not_ge hxl
    simp [Set.indicator, hx, hxl, hxlog]
    exact p.2.1

/-- The `PhiS` weight is at least `p` at every positive integration point. -/
theorem phiS_weight_ge_p (p : Set.Ioo (0 : ℝ) 1) {x : ℝ} (hx : 0 < x) :
    (p : ℝ) ≤ (Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
        (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x := by
  by_cases hxl : x ≤ Real.log 2
  · have hxlog : ¬ Real.log 2 < x := not_lt_of_ge hxl
    simp [Set.indicator, hx, hxl, hxlog]
    exact p.2.2.le
  · have hxlog : Real.log 2 < x := lt_of_not_ge hxl
    simp [Set.indicator, hx, hxl, hxlog]

/-- A local linear bound for the exponential difference. -/
theorem abs_one_sub_exp_neg_mul_le {q x : ℝ} (hqx : |q * x| ≤ 1) :
    |1 - exp (-q * x)| ≤ 2 * |q * x| := by
  have h := Real.abs_exp_sub_one_le (x := -q * x) (by simpa [abs_neg] using hqx)
  simpa [abs_sub_comm, abs_neg] using h

/-- The density defining `PhiS` has a power bound near zero. -/
theorem phiS_density_le_near_zero {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    2 * exp x / sqrt (2 * Real.pi * (exp x - 1) ^ 3) ≤
      (2 * exp 1 / sqrt (2 * Real.pi)) / (x * sqrt x) := by
  have hex : x ≤ exp x - 1 := by linarith [Real.add_one_le_exp x]
  have hpow : x ^ 3 ≤ (exp x - 1) ^ 3 := by
    exact pow_le_pow_left₀ (by linarith) hex 3
  have hden : 2 * Real.pi * x ^ 3 ≤ 2 * Real.pi * (exp x - 1) ^ 3 := by
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hxroot : sqrt (x ^ 3) = x * sqrt x := by
    rw [show x ^ 3 = x ^ 2 * x by ring, Real.sqrt_mul (sq_nonneg x),
      Real.sqrt_sq_eq_abs, abs_of_pos hx]
  have hroot : sqrt (2 * Real.pi) * (x * sqrt x) ≤
      sqrt (2 * Real.pi * (exp x - 1) ^ 3) := by
    calc
      sqrt (2 * Real.pi) * (x * sqrt x) =
          sqrt (2 * Real.pi) * sqrt (x ^ 3) := by rw [hxroot]
      _ = sqrt (2 * Real.pi * x ^ 3) :=
        (Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) (x ^ 3)).symm
      _ ≤ sqrt (2 * Real.pi * (exp x - 1) ^ 3) := Real.sqrt_le_sqrt hden
  have hbase : 0 < exp x - 1 := lt_of_lt_of_le hx hex
  have hdenpos : 0 < sqrt (2 * Real.pi * (exp x - 1) ^ 3) := by positivity
  have hsmallpos : 0 < sqrt (2 * Real.pi) * (x * sqrt x) := by positivity
  have hnum : exp x ≤ exp 1 := Real.exp_le_exp.mpr hx1
  have hfrac : (2 * exp x) / sqrt (2 * Real.pi * (exp x - 1) ^ 3) ≤
      (2 * exp 1) / (sqrt (2 * Real.pi) * (x * sqrt x)) :=
    div_le_div₀ (by positivity) (by nlinarith) hsmallpos hroot
  calc
    2 * exp x / sqrt (2 * Real.pi * (exp x - 1) ^ 3) ≤
        (2 * exp 1) / (sqrt (2 * Real.pi) * (x * sqrt x)) := hfrac
    _ = (2 * exp 1 / sqrt (2 * Real.pi)) / (x * sqrt x) := by
      field_simp

/-- The same density has exponential decay after one. -/
theorem phiS_density_le_tail {x : ℝ} (hx : 1 ≤ x) :
    2 * exp x / sqrt (2 * Real.pi * (exp x - 1) ^ 3) ≤
      (2 / sqrt (2 * Real.pi * (1 - exp (-1)) ^ 3)) * exp (-x / 2) := by
  let c : ℝ := 1 - exp (-1)
  have hc : 0 < c := by
    dsimp [c]
    have h := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)
    linarith
  have hratio : exp (-x) ≤ exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hkernel : c * exp x ≤ exp x - 1 := by
    dsimp [c]
    have hmul := mul_le_mul_of_nonneg_right
      (sub_le_sub_left hratio 1) (le_of_lt (exp_pos x))
    have hexpid : exp (-x) * exp x = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    nlinarith [hmul, hexpid]
  have hpow : (c * exp x) ^ 3 ≤ (exp x - 1) ^ 3 := by
    exact pow_le_pow_left₀ (by positivity) hkernel 3
  have hden : 2 * Real.pi * (c * exp x) ^ 3 ≤
      2 * Real.pi * (exp x - 1) ^ 3 :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  have hsmall : sqrt (2 * Real.pi * c ^ 3) * exp (3 * x / 2) =
      sqrt (2 * Real.pi * (c * exp x) ^ 3) := by
    have harg : 2 * Real.pi * c ^ 3 * exp (3 * x) =
        2 * Real.pi * (c * exp x) ^ 3 := by
      rw [show exp (3 * x) = exp x * exp x * exp x by
        rw [← exp_add, ← exp_add]
        congr 1; ring]
      ring
    calc
      sqrt (2 * Real.pi * c ^ 3) * exp (3 * x / 2) =
          sqrt (2 * Real.pi * c ^ 3) * sqrt (exp (3 * x)) := by
        rw [Real.exp_half]
      _ = sqrt (2 * Real.pi * c ^ 3 * exp (3 * x)) :=
        (Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * c ^ 3) _).symm
      _ = sqrt (2 * Real.pi * (c * exp x) ^ 3) := by rw [harg]
  have hroot : sqrt (2 * Real.pi * c ^ 3) * exp (3 * x / 2) ≤
      sqrt (2 * Real.pi * (exp x - 1) ^ 3) := by
    rw [hsmall]
    exact Real.sqrt_le_sqrt hden
  have hdenpos : 0 < sqrt (2 * Real.pi * (exp x - 1) ^ 3) := by
    have : 0 < exp x - 1 := by
      have hxexp := Real.add_one_le_exp x
      linarith
    positivity
  have hsmallpos : 0 < sqrt (2 * Real.pi * c ^ 3) * exp (3 * x / 2) := by
    positivity
  have hfrac : (2 * exp x) / sqrt (2 * Real.pi * (exp x - 1) ^ 3) ≤
      (2 * exp x) / (sqrt (2 * Real.pi * c ^ 3) * exp (3 * x / 2)) :=
    div_le_div₀ (by positivity) le_rfl hsmallpos hroot
  calc
    2 * exp x / sqrt (2 * Real.pi * (exp x - 1) ^ 3) ≤
        (2 * exp x) / (sqrt (2 * Real.pi * c ^ 3) * exp (3 * x / 2)) := hfrac
    _ = (2 / sqrt (2 * Real.pi * c ^ 3)) * exp (-x / 2) := by
      field_simp
      rw [← Real.exp_add]
      congr 1; ring

/-- A lower tail estimate for the density, used to show divergence at the left endpoint. -/
theorem phiS_density_ge_tail {x : ℝ} (hx : 0 < x) :
    (2 / Real.sqrt (2 * Real.pi)) * Real.exp (-x / 2) ≤
      2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) := by
  have hbase : 0 < Real.exp x - 1 := by
    linarith [Real.add_one_le_exp x]
  have hle : Real.exp x - 1 ≤ Real.exp x := by linarith
  have hpow : (Real.exp x - 1) ^ 3 ≤ Real.exp (3 * x) := by
    calc
      (Real.exp x - 1) ^ 3 ≤ (Real.exp x) ^ 3 := by gcongr
      _ = Real.exp (3 * x) := by
        rw [show Real.exp (3 * x) = Real.exp x * Real.exp x * Real.exp x by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1; ring]
        ring
  have harg : 2 * Real.pi * (Real.exp x - 1) ^ 3 ≤
      2 * Real.pi * Real.exp (3 * x) := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hden : Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) ≤
      Real.sqrt (2 * Real.pi) * Real.exp (3 * x / 2) := by
    calc
      _ ≤ Real.sqrt (2 * Real.pi * Real.exp (3 * x)) := Real.sqrt_le_sqrt harg
      _ = Real.sqrt (2 * Real.pi) * Real.exp (3 * x / 2) := by
        rw [Real.exp_half]
        exact Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) (Real.exp (3 * x))
  have hdenpos : 0 < Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) := by positivity
  have hupperpos : 0 < Real.sqrt (2 * Real.pi) * Real.exp (3 * x / 2) := by positivity
  have hfrac :
      (2 * Real.exp x) / (Real.sqrt (2 * Real.pi) * Real.exp (3 * x / 2)) ≤
        (2 * Real.exp x) / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) :=
    div_le_div₀ (by positivity) le_rfl hdenpos hden
  calc
    (2 / Real.sqrt (2 * Real.pi)) * Real.exp (-x / 2) =
        (2 * Real.exp x) / (Real.sqrt (2 * Real.pi) * Real.exp (3 * x / 2)) := by
      field_simp
      rw [← Real.exp_add]
      congr 1; ring
    _ ≤ 2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) := hfrac

/-- The full `PhiS` integrand has an integrable power majorant near zero whenever the
exponential difference is in its local linear regime. -/
theorem phiS_integrand_norm_le_near_zero {p : Set.Ioo (0 : ℝ) 1} {q x : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hqx : |q * x| ≤ 1) :
    |(1 - exp (-q * x)) *
        ((Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
          (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x) *
        (2 * exp x / sqrt (2 * Real.pi * (exp x - 1) ^ 3))| ≤
      (2 * |q * x|) * ((2 * exp 1 / sqrt (2 * Real.pi)) / (x * sqrt x)) := by
  have hw := phiS_weight_bounds p hx
  have hd := abs_one_sub_exp_neg_mul_le hqx
  have hk := phiS_density_le_near_zero hx hx1
  have hkpos : 0 ≤ 2 * exp x / sqrt (2 * Real.pi * (exp x - 1) ^ 3) := by
    positivity
  rw [abs_mul, abs_mul, abs_of_nonneg hw.1, abs_of_nonneg hkpos]
  have hweight : |1 - exp (-q * x)| *
      ((Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
        (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x) ≤
      2 * |q * x| := by
    calc
      _ ≤ (2 * |q * x|) *
          ((Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
            (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x) :=
        mul_le_mul_of_nonneg_right hd hw.1
      _ ≤ (2 * |q * x|) * 1 :=
        mul_le_mul_of_nonneg_left hw.2 (by positivity)
      _ = 2 * |q * x| := by ring
  calc
    |1 - exp (-q * x)| *
        ((Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
          (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x) *
        (2 * exp x / sqrt (2 * Real.pi * (exp x - 1) ^ 3)) ≤
        (2 * |q * x|) *
          (2 * exp x / sqrt (2 * Real.pi * (exp x - 1) ^ 3)) :=
      mul_le_mul_of_nonneg_right hweight hkpos
    _ ≤ (2 * |q * x|) *
        ((2 * exp 1 / sqrt (2 * Real.pi)) / (x * sqrt x)) :=
      mul_le_mul_of_nonneg_left hk (by positivity)

/-- A pure inverse-square-root bound for the integrand near zero. -/
theorem phiS_integrand_norm_le_inv_sqrt {p : Set.Ioo (0 : ℝ) 1} {q x : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hqx : |q * x| ≤ 1) :
    |(1 - exp (-q * x)) *
        ((Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
          (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x) *
        (2 * exp x / sqrt (2 * Real.pi * (exp x - 1) ^ 3))| ≤
      (4 * |q| * exp 1 / sqrt (2 * Real.pi)) / sqrt x := by
  calc
    _ ≤ (2 * |q * x|) * ((2 * exp 1 / sqrt (2 * Real.pi)) / (x * sqrt x)) :=
      phiS_integrand_norm_le_near_zero hx hx1 hqx
    _ = (4 * |q| * exp 1 / sqrt (2 * Real.pi)) / sqrt x := by
      rw [abs_mul, abs_of_pos hx]
      field_simp [hx.ne', (Real.sqrt_pos.2 hx).ne']
      ring

end LISPowerLaw.Proofs.LambdaLower

end
