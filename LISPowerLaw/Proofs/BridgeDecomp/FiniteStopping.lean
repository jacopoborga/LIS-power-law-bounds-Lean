module

public import LISPowerLaw.Proofs.BridgeDecomp.FiniteDimDensity

/-! Finite-valued stopping-time increment laws from deterministic Brownian independence. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp

/-- The least dyadic grid point at level `n` lying above a time in `[0,1]`. -/
noncomputable def dyadicUpperApprox (n : ℕ) (t : ℝ≥0) : ℝ :=
  (Nat.ceil ((t : ℝ) * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n

/-- The dyadic upper approximation is within one mesh interval of its input time. -/
theorem dyadicUpperApprox_bounds (n : ℕ) (t : ℝ≥0) :
    (t : ℝ) ≤ dyadicUpperApprox n t ∧
      dyadicUpperApprox n t < (t : ℝ) + ((2 : ℝ) ^ n)⁻¹ := by
  let q : ℝ := (2 : ℝ) ^ n
  have hq : 0 < q := by positivity
  have hlo : (t : ℝ) * q ≤ (Nat.ceil ((t : ℝ) * q) : ℝ) := Nat.le_ceil _
  have hhi : (Nat.ceil ((t : ℝ) * q) : ℝ) < (t : ℝ) * q + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (NNReal.coe_nonneg t) hq.le)
  constructor
  · change (t : ℝ) ≤ (Nat.ceil ((t : ℝ) * q) : ℝ) / q
    exact (le_div_iff₀ hq).2 (by nlinarith)
  · change (Nat.ceil ((t : ℝ) * q) : ℝ) / q <
      (t : ℝ) + ((2 : ℝ) ^ n)⁻¹
    rw [show ((2 : ℝ) ^ n)⁻¹ = q⁻¹ by simp [q]]
    exact (div_lt_iff₀ hq).2 (by
      have hqinv : q * q⁻¹ = 1 := mul_inv_cancel₀ hq.ne'
      nlinarith)
/-- The dyadic upper approximations converge to the time being approximated. -/
theorem tendsto_dyadicUpperApprox (t : ℝ≥0) :
    Tendsto (fun n => dyadicUpperApprox n t) atTop (nhds (t : ℝ)) := by
  have hmesh : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (nhds 0) := by
    convert tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1) using 1
    simp
  have herror : Tendsto (fun n => dyadicUpperApprox n t - (t : ℝ))
      atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmesh
      (fun n => sub_nonneg.mpr (dyadicUpperApprox_bounds n t).1)
      (fun n => le_of_lt (sub_lt_iff_lt_add.mpr
        (by simpa [add_comm] using (dyadicUpperApprox_bounds n t).2)))
  convert herror.add_const (t : ℝ) using 1 <;> simp [sub_add_cancel]
/-- Regard the dyadic upper approximation as a nonnegative time. -/
noncomputable def dyadicUpperApproxNN (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (dyadicUpperApprox n t)

theorem tendsto_dyadicUpperApproxNN (t : ℝ≥0) :
    Tendsto (fun n => dyadicUpperApproxNN n t) atTop (nhds t) := by
  have h := tendsto_real_toNNReal (tendsto_dyadicUpperApprox t)
  simpa [dyadicUpperApproxNN, Real.toNNReal_of_nonneg (by positivity : 0 ≤ (t : ℝ))] using h
/-- A finite dyadic index built from the first bridge hit, capped at the terminal grid point. -/
noncomputable def dyadicFwdHitIndexNat (n : ℕ) (y : ℝ) (f : C(I, ℝ)) : ℕ :=
  min (Nat.ceil ((fwdHit f y : ℝ) * (2 : ℝ) ^ n)) (2 ^ n)

/-- The dyadic first-hit index on unit-interval continuous paths is measurable. -/
theorem measurable_dyadicFwdHitIndexNat (n : ℕ) (y : ℝ) :
    Measurable (dyadicFwdHitIndexNat n y) := by
  have hτ : Measurable (fun f : C(I, ℝ) => fwdHit f y) := measurable_fwdHit y
  have hscaled : Measurable (fun f : C(I, ℝ) =>
      (fwdHit f y : ℝ) * (2 : ℝ) ^ n) := hτ.subtypeVal.mul_const _
  change Measurable (fun f : C(I, ℝ) =>
    min (Nat.ceil ((fwdHit f y : ℝ) * (2 : ℝ) ^ n)) (2 ^ n))
  exact (Nat.measurable_ceil.comp hscaled).min measurable_const
end LISPowerLaw.Proofs.BridgeDecomp

end
