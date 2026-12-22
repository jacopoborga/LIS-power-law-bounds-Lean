module

public import Mathlib

/-! Basic non-atomicity input for the Brownian bridge regularity arguments. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LISPowerLaw.Proofs.Regularity
/-- Gaussian increments beat any fixed linear threshold with uniformly positive probability at
sufficiently small times. This is the probability estimate used in the Brownian germ argument. -/
theorem gaussian_increment_small_time_tail_lower_bound (K : ℝ) (hK : 0 < K) :
    ∃ p : ℝ≥0∞, ∃ δ : ℝ, 0 < p ∧ 0 < δ ∧
      ∀ h : ℝ≥0, 0 < (h : ℝ) → (h : ℝ) < δ →
        p ≤ gaussianReal 0 h (Set.Iio (-K * (h : ℝ))) := by
  let μ₀ := gaussianReal 0 (1 : ℝ≥0)
  let p := μ₀ (Set.Ioo (-2) (-1))
  have hp : 0 < p := by
    have hv : (1 : ℝ≥0) ≠ 0 := by norm_num
    have hAC : volume ≪ μ₀ := gaussianReal_absolutelyContinuous' 0 hv
    have hvol : 0 < volume (Set.Ioo (-2 : ℝ) (-1)) := by
      rw [Real.volume_Ioo]
      norm_num
    have hpne : p ≠ 0 := by
      intro hpzero
      have hzero := hAC hpzero
      exact (ne_of_gt hvol) hzero
    exact pos_iff_ne_zero.mpr hpne
  let δ : ℝ := (K ^ 2)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (sq_pos_of_pos hK)
  refine ⟨p, δ, hp, hδ, ?_⟩
  intro h hh hsmall
  have hhR : (h : ℝ) < K⁻¹ ^ 2 := by
    calc
      (h : ℝ) < (K ^ 2)⁻¹ := by simpa [δ] using hsmall
      _ = K⁻¹ ^ 2 := by field_simp
  have hKsqrt : K * Real.sqrt (h : ℝ) < 1 := by
    have hmul : K ^ 2 * (h : ℝ) < 1 := by
      calc
        K ^ 2 * (h : ℝ) < K ^ 2 * (K⁻¹ ^ 2) :=
          mul_lt_mul_of_pos_left hhR (sq_pos_of_pos hK)
        _ = 1 := by field_simp
    have hsqrt_sq : Real.sqrt (h : ℝ) ^ 2 = (h : ℝ) := Real.sq_sqrt hh.le
    nlinarith [sq_nonneg (K * Real.sqrt (h : ℝ) - 1)]
  have hsqrt_pos : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.2 hh
  have hsqrt_sq : Real.sqrt (h : ℝ) ^ 2 = (h : ℝ) := Real.sq_sqrt hh.le
  have hvar : h / ⟨Real.sqrt (h : ℝ) ^ 2, sq_nonneg _⟩ = (1 : ℝ≥0) := by
    apply NNReal.eq
    change (h : ℝ) / Real.sqrt (h : ℝ) ^ 2 = 1
    rw [hsqrt_sq]
    exact (div_self (ne_of_gt hh))
  have hmap : (gaussianReal 0 h).map (fun x : ℝ => x / Real.sqrt (h : ℝ)) = μ₀ := by
    rw [gaussianReal_map_div_const]
    rw [zero_div]
    congr 1
  have hpre : (fun x : ℝ => x / Real.sqrt (h : ℝ)) ⁻¹'
      Set.Iio (-K * Real.sqrt (h : ℝ)) = Set.Iio (-K * (h : ℝ)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iio]
    rw [div_lt_iff₀ hsqrt_pos]
    rw [show (-K * Real.sqrt (h : ℝ)) * Real.sqrt (h : ℝ) = -K * (h : ℝ) by nlinarith]
  have hprob : gaussianReal 0 h (Set.Iio (-K * (h : ℝ))) =
      μ₀ (Set.Iio (-K * Real.sqrt (h : ℝ))) := by
    calc
      gaussianReal 0 h (Set.Iio (-K * (h : ℝ))) =
          gaussianReal 0 h ((fun x : ℝ => x / Real.sqrt (h : ℝ)) ⁻¹'
            Set.Iio (-K * Real.sqrt (h : ℝ))) := by rw [hpre]
      _ = (gaussianReal 0 h).map (fun x : ℝ => x / Real.sqrt (h : ℝ))
            (Set.Iio (-K * Real.sqrt (h : ℝ))) := by
          rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
      _ = μ₀ (Set.Iio (-K * Real.sqrt (h : ℝ))) := by rw [hmap]
  have hsubset : Set.Ioo (-2 : ℝ) (-1) ⊆ Set.Iio (-K * Real.sqrt (h : ℝ)) := by
    intro x hx
    exact lt_trans hx.2 (by linarith)
  calc
    p = μ₀ (Set.Ioo (-2) (-1)) := rfl
    _ ≤ μ₀ (Set.Iio (-K * Real.sqrt (h : ℝ))) := measure_mono hsubset
    _ = gaussianReal 0 h (Set.Iio (-K * (h : ℝ))) := hprob.symm

/-- At any fixed time, a Brownian increment has a uniformly positive chance of falling below a
fixed linear barrier when the increment length is sufficiently small. -/
theorem brownian_increment_small_time_tail_lower_bound {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (u : ℝ≥0) (K : ℝ) (hK : 0 < K) :
    ∃ p : ℝ≥0∞, ∃ δ : ℝ, 0 < p ∧ 0 < δ ∧
      ∀ h : ℝ≥0, 0 < (h : ℝ) → (h : ℝ) < δ →
        p ≤ P {ω | W (u + h) ω - W u ω < -K * (h : ℝ)} := by
  obtain ⟨p, δ, hp, hδ, hprob⟩ := gaussian_increment_small_time_tail_lower_bound K hK
  refine ⟨p, δ, hp, hδ, ?_⟩
  intro h hh hsmall
  have hshift := hW.toIsPreBrownianReal.shift u
  have heq := (hshift.hasLaw_eval h).measure_eq
    (p := fun x : ℝ => x ∈ Set.Iio (-K * (h : ℝ))) measurableSet_Iio
  have heq' : P {ω | W (u + h) ω - W u ω < -K * (h : ℝ)} =
      gaussianReal 0 h (Set.Iio (-K * (h : ℝ))) := by
    simpa [Set.Iio] using heq
  rw [heq']
  exact hprob h hh hsmall

/-- Increments of a Brownian motion over two ordered disjoint intervals are independent. -/
theorem brownian_disjoint_increments_independent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {a b c d : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    IndepFun (fun ω => W b ω - W a ω) (fun ω => W d ω - W c ω) P := by
  let τ : Fin 4 → ℝ≥0 := ![a, b, c, d]
  have hτ : Monotone τ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [τ] <;> linarith
  have hinc := hW.toIsPreBrownianReal.hasIndepIncrements 3 τ hτ
  have h := hinc.indepFun (i := (0 : Fin 3)) (j := (2 : Fin 3)) (by decide)
  simpa [τ] using h

end LISPowerLaw.Proofs.Regularity

end
