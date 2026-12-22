module

public import Mathlib
public import Mathlib.Probability.HasLaw

/-! The moments of the Rayleigh density that appears in the law of an excursion at a uniform time.

Route note: reduce moments to the Gamma integral by the substitution `u = 2 a^2`; this isolates
the analytic calculation from the bridge maximum and cyclic-shift probability arguments. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real

namespace LISPowerLaw.Proofs.BridgeLaw

/-- Integrals of natural powers agree for random variables with the same law. -/
theorem integral_pow_eq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} {X : Ω → ℝ} (k : ℕ)
    (hX : HasLaw X μ P) :
    ∫ ω, X ω ^ k ∂P = ∫ x, x ^ k ∂μ := by
  rw [← hX.map_eq]
  exact (integral_map hX.aemeasurable
    ((measurable_id.pow_const k).aestronglyMeasurable)).symm

/-- The `k`th moment integral of the density `4 a exp (-2 a^2)` on the positive half-line. -/
theorem integral_excursionDensity_moment (k : ℕ) :
    ∫ a in Ioi (0 : ℝ), 4 * a ^ ((k : ℝ) + 1) * Real.exp (-2 * a ^ 2) =
      2 ^ (-(k : ℝ) / 2) * Real.Gamma (1 + (k : ℝ) / 2) := by
  rw [show (fun a : ℝ => 4 * a ^ ((k : ℝ) + 1) * Real.exp (-2 * a ^ 2)) =
      fun a => 4 * (a ^ ((k : ℝ) + 1) * Real.exp (-2 * a ^ 2)) by funext a; ring,
    integral_const_mul]
  have hint := integral_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ))
    (q := (k : ℝ) + 1) (b := (2 : ℝ)) (by norm_num : (0 : ℝ) < 2)
    (by have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)
    (by norm_num : (0 : ℝ) < 2)
  have hsquare : ∫ a in Ioi (0 : ℝ), a ^ ((k : ℝ) + 1) *
        Real.exp (-2 * a ^ (2 : ℕ)) =
      ∫ a in Ioi (0 : ℝ), a ^ ((k : ℝ) + 1) *
        Real.exp (-2 * a ^ (2 : ℝ)) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a _ha
    have hp : a ^ (2 : ℕ) = a ^ (2 : ℝ) := (Real.rpow_natCast a 2).symm
    rw [hp]
  calc
    _ = 4 * ∫ a in Ioi (0 : ℝ), a ^ ((k : ℝ) + 1) *
        Real.exp (-2 * a ^ (2 : ℝ)) := congrArg (fun z : ℝ => 4 * z) hsquare
    _ = 4 * (2 ^ (-((k : ℝ) + 1 + 1) / 2) * (1 / 2) *
        Real.Gamma (((k : ℝ) + 1 + 1) / 2)) := congrArg (fun z : ℝ => 4 * z) hint
    _ = 2 ^ (-(k : ℝ) / 2) * Real.Gamma (1 + (k : ℝ) / 2) := by
      rw [show ((k : ℝ) + 1 + 1) / 2 = 1 + (k : ℝ) / 2 by ring]
      rw [show -((k : ℝ) + 1 + 1) / 2 = -(k : ℝ) / 2 - 1 by ring]
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      ring

/- The density in the target law integrates natural powers by the same Gamma formula. -/
theorem integral_pow_excursionDensityMeasure (k : ℕ) :
    ∫ a, a ^ k ∂((volume : Measure ℝ).withDensity fun a =>
      ENNReal.ofReal (Set.indicator (Set.Ici 0)
        (fun a => 4 * a * Real.exp (-2 * a ^ 2)) a)) =
      2 ^ (-(k : ℝ) / 2) * Real.Gamma (1 + (k : ℝ) / 2) := by
  let ρ : ℝ → ℝ := fun a => Set.indicator (Set.Ici 0)
    (fun a => 4 * a * Real.exp (-2 * a ^ 2)) a
  have hρ : Measurable fun a : ℝ => ENNReal.ofReal (ρ a) := by
    have hg : Measurable (fun a : ℝ => 4 * a * Real.exp (-2 * a ^ 2)) := by fun_prop
    exact ENNReal.measurable_ofReal.comp (by
      simpa [ρ] using hg.indicator (measurableSet_Ici : MeasurableSet (Set.Ici (0 : ℝ))))
  have htop : ∀ᵐ a ∂(volume : Measure ℝ), ENNReal.ofReal (ρ a) < ⊤ := by
    filter_upwards [] with a
    exact ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hρ htop (fun a => a ^ k)]
  have hfun : (fun a : ℝ => (ENNReal.ofReal (ρ a)).toReal * a ^ k) =
      (Set.Ioi (0 : ℝ)).indicator
        (fun a => 4 * a * Real.exp (-2 * a ^ 2) * a ^ k) := by
    funext a
    by_cases ha : 0 < a
    · have hρpos : 0 ≤ 4 * a * Real.exp (-2 * a ^ 2) := by positivity
      simp [ρ, Set.indicator, ha.le]
      rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.exp (-(2 * a ^ 2)))]
      simp [ha]
    · have hle : a ≤ 0 := le_of_not_gt ha
      have hρzero : ρ a = 0 := by
        by_cases hzero : a = 0
        · subst a
          simp [ρ, Set.indicator]
        · have hneg : a < 0 := lt_of_le_of_ne hle hzero
          simp [ρ, Set.indicator, not_le_of_gt hneg]
      simp [hρzero, Set.indicator, ha]
  have hfun' : (fun a : ℝ => (ENNReal.ofReal (ρ a)).toReal • a ^ k) =
    (Set.Ioi (0 : ℝ)).indicator
      (fun a => 4 * a * Real.exp (-2 * a ^ 2) * a ^ k) := by
    simpa only [smul_eq_mul] using hfun
  rw [show (fun a : ℝ => (ENNReal.ofReal (ρ a)).toReal • a ^ k) =
    (Set.Ioi (0 : ℝ)).indicator
      (fun a => 4 * a * Real.exp (-2 * a ^ 2) * a ^ k) from hfun']
  rw [integral_indicator measurableSet_Ioi]
  have hpow : ∀ᵐ a ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      4 * a * Real.exp (-2 * a ^ 2) * a ^ k =
        4 * a ^ ((k : ℝ) + 1) * Real.exp (-2 * a ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have hk : a ^ k = a ^ (k : ℝ) := (Real.rpow_natCast a k).symm
    rw [hk]
    calc
      4 * a * Real.exp (-2 * a ^ 2) * a ^ (k : ℝ) =
          4 * (a ^ (1 : ℝ) * a ^ (k : ℝ)) * Real.exp (-2 * a ^ 2) := by
            rw [Real.rpow_one]
            ring
      _ = 4 * a ^ (1 + (k : ℝ)) * Real.exp (-2 * a ^ 2) := by
            rw [← Real.rpow_add ha]
      _ = 4 * a ^ ((k : ℝ) + 1) * Real.exp (-2 * a ^ 2) := by
            congr 2
            ring_nf
  rw [integral_congr_ae hpow, integral_excursionDensity_moment]

/-- Once the excursion-at-uniform law is known, its moments follow from the density integral. -/
theorem moment_of_hasLaw_excursionDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (k : ℕ)
    (hX : HasLaw X ((volume : Measure ℝ).withDensity fun a =>
      ENNReal.ofReal (Set.indicator (Set.Ici 0)
        (fun a => 4 * a * Real.exp (-2 * a ^ 2)) a)) P) :
    ∫ ω, X ω ^ k ∂P =
      2 ^ (-(k : ℝ) / 2) * Real.Gamma (1 + (k : ℝ) / 2) := by
  rw [integral_pow_eq_of_hasLaw k hX, integral_pow_excursionDensityMeasure]

end LISPowerLaw.Proofs.BridgeLaw

end
