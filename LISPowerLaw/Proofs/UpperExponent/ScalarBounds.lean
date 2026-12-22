module

public import Mathlib
public import LISPowerLaw.Frozen.D42_expNeg
public import LISPowerLaw.Frozen.D43_lambdaUpper
public import LISPowerLaw.Frozen.S44_lambdaUpper_inner_bddAbove

@[expose] public section

namespace LISPowerLaw.Proofs.UpperExponent

open LISPowerLaw

/-- The exponent defined by the nested supremum is strictly below one. -/
theorem lambdaUpper_lt_one (p : Set.Ioo (0 : ℝ) 1) : lambdaUpper p < 1 := by
  have houter : lambdaUpper p ≤ 1 / 2 := by
    rw [lambdaUpper]
    have hβ : Nonempty (Set.Ioo (0 : ℝ) (Real.log 2)) := by
      refine ⟨⟨Real.log 2 / 2, ?_, ?_⟩⟩ <;> have := Real.log_pos (by norm_num : (1 : ℝ) < 2) <;> linarith
    apply ciSup_le
    intro β
    have hδ : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, by norm_num⟩⟩
    apply ciSup_le
    intro δ
    refine (min_le_right _ _).trans ?_
    have hγ : Nonempty (Set.Iio (0 : ℝ)) := ⟨⟨-1, by norm_num⟩⟩
    apply ciSup_le
    intro γ
    obtain ⟨⟨-, hk⟩, -⟩ := kappaStar_spec p γ (expNeg β)
    have hprod : (γ : ℝ) * δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg γ.2.le δ.2.le
    linarith
  linarith

/-- Floor rounding bounds for the parameters used in the upper exponent estimate. -/
theorem rounding_bounds (β₀ : Set.Ioo (0 : ℝ) (Real.log 2)) (δ : Set.Ioi (0 : ℝ)) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (expNeg β₀ : ℝ) ^ ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊ ≤
        (expNeg β₀ : ℝ)⁻¹ * ε ^ ((β₀ : ℝ) * δ) ∧
      (∀ γ : Set.Iio (0 : ℝ),
        Real.exp (-(γ : ℝ) * ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊) ≤ ε ^ ((γ : ℝ) * δ)) ∧
      (expNeg β₀ : ℝ)⁻¹ < 2 := by
  have hratio : 1 < 1 / ε := by
    rw [lt_div_iff₀ hε0]
    norm_num
    exact hε1
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos hratio
  let x := (δ : ℝ) * Real.log (1 / ε)
  let m := ⌊x⌋₊
  have hx : 0 < x := mul_pos δ.2 hlog
  have hm_le : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlog_inv : Real.log (1 / ε) = -Real.log ε := by
    rw [one_div, Real.log_inv]
  have hεlog : Real.log ε < 0 := Real.log_neg hε0 hε1
  have hbase : 0 < Real.exp (-(β₀ : ℝ)) := Real.exp_pos _
  have hpow : (Real.exp (-(β₀ : ℝ))) ^ m = Real.exp (-(β₀ : ℝ) * m) := by
    rw [← Real.rpow_natCast, ← Real.exp_mul]
  have hεpow : ε ^ ((β₀ : ℝ) * δ) =
      Real.exp (Real.log ε * ((β₀ : ℝ) * δ)) := Real.rpow_def_of_pos hε0 _
  have hfirst_exp : Real.exp (-(β₀ : ℝ) * m) ≤
      Real.exp ((β₀ : ℝ) + Real.log ε * ((β₀ : ℝ) * δ)) := by
    apply Real.exp_le_exp.mpr
    have hm_lower : x - 1 < (m : ℝ) := by linarith
    dsimp [x] at hm_lower
    rw [hlog_inv] at hm_lower
    nlinarith [mul_lt_mul_of_pos_left hm_lower β₀.2.1]
  have hfirst : (expNeg β₀ : ℝ) ^ m ≤
      (expNeg β₀ : ℝ)⁻¹ * ε ^ ((β₀ : ℝ) * δ) := by
    change (Real.exp (-(β₀ : ℝ))) ^ m ≤
      (Real.exp (-(β₀ : ℝ)))⁻¹ * ε ^ ((β₀ : ℝ) * δ)
    rw [hpow]
    rw [hεpow]
    have hright : (Real.exp (-(β₀ : ℝ)))⁻¹ = Real.exp (β₀ : ℝ) := by
      rw [Real.exp_neg, inv_inv]
    rw [hright, ← Real.exp_add]
    exact hfirst_exp
  have hsecond : ∀ γ : Set.Iio (0 : ℝ),
      Real.exp (-(γ : ℝ) * m) ≤ ε ^ ((γ : ℝ) * δ) := by
    intro γ
    rw [Real.rpow_def_of_pos hε0]
    apply Real.exp_le_exp.mpr
    have hm' := hm_le
    dsimp [x] at hm'
    rw [hlog_inv] at hm'
    have hmul := mul_le_mul_of_nonneg_left hm' (neg_nonneg.mpr γ.2.le)
    nlinarith
  have hthird : (expNeg β₀ : ℝ)⁻¹ < 2 := by
    change (Real.exp (-(β₀ : ℝ)))⁻¹ < 2
    rw [Real.exp_neg, inv_inv]
    calc
      Real.exp (β₀ : ℝ) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr β₀.2.2
      _ = 2 := Real.exp_log (by norm_num)
  exact ⟨hfirst, hsecond, hthird⟩

end LISPowerLaw.Proofs.UpperExponent

end
