module

public import Mathlib
public import LISPowerLaw.Proofs.Analytic.LevyBetaReduction

/-! The positive half-line Beta kernel is transformed to the unit interval. -/

@[expose] public section

noncomputable section

namespace LISPowerLaw.Proofs.Analytic

open MeasureTheory Set Real

/-- The substitution `y = t / (1 + t)` sends the half-line Beta kernel to its unit-interval form. -/
theorem integral_levyBetaKernel_eq_unitInterval (q : ℝ) (_hq : -(1 / 2 : ℝ) < q) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * (t + 1) ^ (-q - 1) =
    ∫ y in Ioo (0 : ℝ) 1, y ^ (-(1 / 2 : ℝ)) * (1 - y) ^ (q - 1 / 2) := by
  let f : ℝ → ℝ := fun t => t / (1 + t)
  let g : ℝ → ℝ := fun y => y ^ (-(1 / 2 : ℝ)) * (1 - y) ^ (q - 1 / 2)
  have hfderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt f (1 / (1 + t) ^ 2) (Ioi 0) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hden : 1 + t ≠ 0 := ne_of_gt (by linarith)
    have h := (hasDerivAt_id t).div ((hasDerivAt_id t).const_add 1) hden
    have hf : HasDerivAt f (1 / (1 + t) ^ 2) t := by
      convert h using 1
      · funext x
        simp [f]
      · field_simp [hden]
        simp only [id_eq]
        ring_nf
    exact hf.hasDerivWithinAt
  have hfinj : InjOn f (Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    have hxden : 1 + x ≠ 0 := ne_of_gt (by linarith [hx0])
    have hyden : 1 + y ≠ 0 := ne_of_gt (by linarith [hy0])
    dsimp [f] at hxy
    field_simp at hxy
    nlinarith
  have himage : f '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht0 : 0 < t := ht
      constructor
      · exact div_pos ht0 (by linarith)
      · rw [div_lt_one (by linarith : 0 < 1 + t)]
        linarith
    · rintro ⟨hy0, hy1⟩
      refine ⟨y / (1 - y), div_pos hy0 (sub_pos.mpr hy1), ?_⟩
      dsimp [f]
      field_simp
      ring
  have hsub := integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hfderiv hfinj g
  rw [himage] at hsub
  calc
    ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * (t + 1) ^ (-q - 1) =
        ∫ t in Ioi (0 : ℝ), |1 / (1 + t) ^ 2| * g (f t) := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := ht
          have hden : 0 < 1 + t := by linarith
          have hcomp : 1 - f t = 1 / (1 + t) := by
            dsimp [f]
            field_simp
            ring
          have hpow1 : f t ^ (-(1 / 2 : ℝ)) =
              t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (1 / 2 : ℝ) := by
            dsimp [f]
            rw [Real.div_rpow ht0.le hden.le, Real.rpow_neg hden.le]
            rw [Real.rpow_neg ht0.le]
            field_simp
          have hpow2 : (1 - f t) ^ (q - 1 / 2 : ℝ) =
              (1 + t) ^ (-q + 1 / 2 : ℝ) := by
            rw [hcomp]
            calc
              (1 / (1 + t)) ^ (q - 1 / 2 : ℝ) =
                  (1 + t) ^ (-(q - 1 / 2 : ℝ)) := by
                rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) hden.le,
                  one_rpow, Real.rpow_neg hden.le]
                ring
              _ = (1 + t) ^ (-q + 1 / 2 : ℝ) := by
                congr 1
                ring
          have habs : |1 / (1 + t) ^ 2| = (1 + t) ^ (-2 : ℝ) := by
            rw [abs_of_pos (by positivity : 0 < 1 / (1 + t) ^ 2)]
            calc
              1 / (1 + t) ^ 2 = ((1 + t) ^ 2)⁻¹ := by ring
              _ = ((1 + t) ^ (2 : ℝ))⁻¹ :=
                congrArg Inv.inv (Real.rpow_natCast (1 + t) 2).symm
              _ = (1 + t) ^ (-2 : ℝ) :=
                (Real.rpow_neg (by positivity : 0 ≤ 1 + t) (2 : ℝ)).symm
          dsimp [g]
          rw [hpow1, hpow2, habs]
          rw [add_comm t 1]
          calc
            t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-q - 1) =
                t ^ (-(1 / 2 : ℝ)) *
                  (1 + t) ^ (-2 + 1 / 2 + (-q + 1 / 2) : ℝ) := by
                    congr 2
                    ring
            _ = (1 + t) ^ (-2 : ℝ) *
                (t ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (1 / 2 : ℝ) *
                  (1 + t) ^ (-q + 1 / 2 : ℝ)) := by
                  have hpowadd : (1 + t) ^ (-2 + 1 / 2 + (-q + 1 / 2) : ℝ) =
                      (1 + t) ^ (-2 : ℝ) * (1 + t) ^ (1 / 2 : ℝ) *
                        (1 + t) ^ (-q + 1 / 2 : ℝ) := by
                    rw [Real.rpow_add hden, Real.rpow_add hden]
                  rw [hpowadd]
                  ring
    _ = ∫ y in Ioo (0 : ℝ) 1, g y := hsub.symm
    _ = ∫ y in Ioo (0 : ℝ) 1, y ^ (-(1 / 2 : ℝ)) * (1 - y) ^ (q - 1 / 2) := rfl

/-- The unit-interval real Beta integral is the complex Beta integral at real parameters. -/
theorem integral_unitBeta_eq_complexBeta (q : ℝ) :
    ∫ y in Ioo (0 : ℝ) 1, y ^ (-(1 / 2 : ℝ)) * (1 - y) ^ (q - 1 / 2) =
      Complex.betaIntegral (1 / 2 : ℂ) ((q + 1 / 2 : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  have hy0 : 0 < y := hy.1
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hy0.le, Complex.ofReal_cpow hy1.le]
  congr 2 <;> push_cast <;> ring

/-- The unit-interval Beta integral evaluates to the real Gamma quotient. -/
theorem integral_unitBeta_eq_gammaRatio (q : ℝ) (hq : -(1 / 2 : ℝ) < q) :
    ∫ y in Ioo (0 : ℝ) 1, y ^ (-(1 / 2 : ℝ)) * (1 - y) ^ (q - 1 / 2) =
      Real.sqrt Real.pi * (Real.Gamma (q + 1 / 2) / Real.Gamma (q + 1)) := by
  apply Complex.ofReal_injective
  rw [integral_unitBeta_eq_complexBeta]
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div
    (1 / 2 : ℂ) ((q + 1 / 2 : ℝ) : ℂ) (by norm_num) (by simp; linarith [hq])
  have hsum : ((1 / 2 : ℝ) : ℂ) + ((q + 1 / 2 : ℝ) : ℂ) =
      ((q + 1 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hbeta, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, hsum]
  rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  push_cast
  rw [Real.Gamma_one_half_eq]
  ring

/-- The half-line Beta kernel has the expected Gamma quotient. -/
theorem integral_levyBetaKernel_eq_gammaRatio (q : ℝ) (hq : -(1 / 2 : ℝ) < q) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * (t + 1) ^ (-q - 1) =
      Real.sqrt Real.pi * (Real.Gamma (q + 1 / 2) / Real.Gamma (q + 1)) := by
  rw [integral_levyBetaKernel_eq_unitInterval q hq,
    integral_unitBeta_eq_gammaRatio q hq]

/-- For positive `q`, the Lévy exponent equals the Gamma formula `PhiGamma`. -/
theorem integral_levyIntegrand_eq_phiGamma_ne_zero (q : ℝ)
    (hq : -(1 / 2 : ℝ) < q) (hq0 : q ≠ 0) :
    ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-(q * x))) *
      (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) =
        PhiGamma ⟨q, hq⟩ := by
  rw [integral_levyIntegrand_eq_betaKernel q hq,
    integral_levyBetaKernel_eq_gammaRatio q hq]
  rw [PhiGamma, Real.Gamma_add_one hq0]
  have hroot : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
  have hgammaNext : Real.Gamma (q + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [hq])).ne'
  have hgamma : Real.Gamma q ≠ 0 := by
    intro hzero
    apply hgammaNext
    rw [Real.Gamma_add_one hq0, hzero]
    simp
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hqne : q ≠ 0 := hq0
  rw [hroot]
  field_simp [hqne, hgamma, hpi]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The Lévy exponent equals `PhiGamma` on its full domain. -/
theorem integral_levyIntegrand_eq_phiGamma (q : ℝ) (hq : -(1 / 2 : ℝ) < q) :
    ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-(q * x))) *
      (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) =
        PhiGamma ⟨q, hq⟩ := by
  by_cases hq0 : q = 0
  · subst q
    exact integral_levyIntegrand_eq_phiGamma_zero
  · exact integral_levyIntegrand_eq_phiGamma_ne_zero q hq hq0

end LISPowerLaw.Proofs.Analytic

end
