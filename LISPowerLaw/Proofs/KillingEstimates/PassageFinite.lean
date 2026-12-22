module

public import Mathlib

/-! Exponential upper bounds force monotone first-passage times to be finite a.e. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LISPowerLaw.Proofs.KillingEstimates

/-- If passage times increase with the level and their exponential moments decay exponentially
in the level, then each fixed positive level is reached in finite time almost surely. -/
theorem ae_firstPassage_ne_top_of_exp_moment_upper
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℝ → Ω → ℝ≥0∞) (rate exponent : ℝ) (hexponent : 0 < exponent)
    (hmeas : ∀ x, AEMeasurable (τ x) P)
    (hmono : ∀ x y, x ≤ y → ∀ ω, τ x ω ≤ τ y ω)
    (hupper : ∀ x, 0 < x →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-rate * (τ x ω).toReal)) ∂P ≤
        ENNReal.ofReal (Real.exp (-exponent * x))) :
    ∀ x, 0 < x → P {ω | τ x ω = ⊤} = 0 := by
  intro x hx
  let E : Set Ω := {ω | τ x ω = ⊤}
  let μ : ℝ≥0∞ := P E
  have hExp : Tendsto (fun n : ℕ => Real.exp (-exponent * (n : ℝ))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun n : ℕ => exponent * (n : ℝ)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hexponent).2 tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, mul_comm] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have hμzero : μ = 0 := by
    apply le_antisymm
    · apply ENNReal.le_of_forall_pos_nnreal_lt
      intro r hr hrμ
      have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (hExp.eventually (Metric.ball_mem_nhds 0 hrR))
      have hsmall : Real.exp (-exponent * (N : ℝ)) < (r : ℝ) := by
        have := hN N le_rfl
        simpa [Real.dist_eq, abs_of_pos (Real.exp_pos _)] using this
      let y : ℝ := x + (N : ℝ)
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have hxy : x ≤ y := by dsimp [y]; exact le_add_of_nonneg_right (Nat.cast_nonneg N)
      have hbound : μ ≤ ENNReal.ofReal (Real.exp (-exponent * y)) := by
        calc
          μ = P E := rfl
          _ ≤ P {ω | τ y ω = ⊤} := by
            apply measure_mono
            intro ω hω
            have hle := hmono x y hxy ω
            rw [hω] at hle
            exact top_unique hle
          _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-rate * (τ y ω).toReal)) ∂P := by
            apply meas_le_lintegral₀ (by fun_prop)
            intro ω hω
            change τ y ω = ⊤ at hω
            simp [hω]
          _ ≤ ENNReal.ofReal (Real.exp (-exponent * y)) :=
            hupper y (lt_of_lt_of_le hx hxy)
      have hybound : Real.exp (-exponent * y) ≤ Real.exp (-exponent * (N : ℝ)) := by
        apply Real.exp_le_exp.mpr
        dsimp [y]
        nlinarith [hexponent, hN0]
      have hsmall' : ENNReal.ofReal (Real.exp (-exponent * y)) < (r : ℝ≥0∞) := by
        calc
          ENNReal.ofReal (Real.exp (-exponent * y)) ≤
              ENNReal.ofReal (Real.exp (-exponent * (N : ℝ))) :=
            ENNReal.ofReal_le_ofReal hybound
          _ < (r : ℝ≥0∞) :=
            (ENNReal.ofReal_lt_coe_iff (le_of_lt (Real.exp_pos _))).2 hsmall
      exact False.elim ((not_lt_of_ge (le_of_lt hrμ)) (lt_of_le_of_lt hbound hsmall'))
    · exact bot_le
  simpa [E, μ] using hμzero

end LISPowerLaw.Proofs.KillingEstimates

end
