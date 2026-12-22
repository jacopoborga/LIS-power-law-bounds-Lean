module

public import Mathlib
public import LISPowerLaw.Frozen.D40_kappaStar
public import LISPowerLaw.Frozen.D42_expNeg
public import LISPowerLaw.Frozen.S41_kappaStar_spec
public import LISPowerLaw.Proofs.KappaStar.Gamma
public import LISPowerLaw.Proofs.UpperExponent.KappaStarBounds

@[expose] public section

namespace LISPowerLaw.Proofs.UpperExponent

open Filter LISPowerLaw Topology

/-- The absolute coefficient in the defining equation for `kappaStar` at `γ = -∞`. -/
noncomputable def betaLevelScale (p : Set.Ioo (0 : ℝ) 1) (β : ℝ) : ℝ :=
  2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi) *
    ((Real.exp (-β))⁻¹ - 2) / Real.sqrt ((Real.exp (-β))⁻¹ - 1)

/-- Uniformly over `γ < 0`, `kappaStar` vanishes as `β` approaches `log 2`. -/
theorem exists_uniform_kappa_bound_near_beta_top (p : Set.Ioo (0 : ℝ) 1)
    (η : Set.Ioo (0 : ℝ) (1 / 2 : ℝ)) :
    ∃ margin : ℝ, 0 < margin ∧
      ∀ β : Set.Ioo (0 : ℝ) (Real.log 2), Real.log 2 - margin < β →
        ∀ γ : Set.Iio (0 : ℝ), kappaStar p γ (expNeg β) < η := by
  have hηphi : PhiGamma ⟨-(η : ℝ), neg_lt_neg η.2.2⟩ < 0 := by
    exact phiGamma_neg ⟨-(η : ℝ), ⟨neg_lt_neg η.2.2, neg_neg_of_pos η.2.1⟩⟩
  have hexp : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hscale_cont : ContinuousAt (betaLevelScale p) (Real.log 2) := by
    change ContinuousAt (fun β =>
      (2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)) *
        ((Real.exp (-β))⁻¹ - 2) / Real.sqrt ((Real.exp (-β))⁻¹ - 1)) (Real.log 2)
    have hexp_cont : ContinuousAt (fun β : ℝ => Real.exp (-β)) (Real.log 2) := by fun_prop
    have hinv_cont := hexp_cont.inv₀ (Real.exp_ne_zero _)
    have htwo : ContinuousAt (fun _ : ℝ => (2 : ℝ)) (Real.log 2) := continuousAt_const
    have hone : ContinuousAt (fun _ : ℝ => (1 : ℝ)) (Real.log 2) := continuousAt_const
    have hnum_cont := hinv_cont.sub htwo
    have hden_arg_cont := hinv_cont.sub hone
    have hden_pos : 0 < (Real.exp (-Real.log 2))⁻¹ - 1 := by rw [hexp]; norm_num
    have hden_cont : ContinuousAt (fun β : ℝ => Real.sqrt ((Real.exp (-β))⁻¹ - 1))
        (Real.log 2) := Real.continuous_sqrt.continuousAt.comp hden_arg_cont
    exact (continuousAt_const.mul hnum_cont).div hden_cont (Real.sqrt_pos.2 hden_pos).ne'
  have hscale_zero : betaLevelScale p (Real.log 2) = 0 := by
    simp [betaLevelScale, hexp]
  have hnear : ∀ᶠ β : ℝ in 𝓝 (Real.log 2),
      PhiGamma ⟨-(η : ℝ), neg_lt_neg η.2.2⟩ < betaLevelScale p β :=
    hscale_cont.tendsto.eventually (Ioi_mem_nhds (by rw [hscale_zero]; exact hηphi))
  obtain ⟨radius, hradius, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  refine ⟨radius / 2, by positivity, ?_⟩
  intro β hβ γ
  have hβlog : (β : ℝ) < Real.log 2 := β.2.2
  have hdist : dist (β : ℝ) (Real.log 2) < radius := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hscale : PhiGamma ⟨-(η : ℝ), neg_lt_neg η.2.2⟩ < betaLevelScale p β :=
    hball hdist
  have hratio_neg :
      ((expNeg β : ℝ)⁻¹ - 2) / Real.sqrt ((expNeg β : ℝ)⁻¹ - 1) < 0 := by
    have hrpos : 0 < (expNeg β : ℝ) := lt_trans (by norm_num) (expNeg β).2.1
    have hinv_gt : 1 < (expNeg β : ℝ)⁻¹ := by
      have h := one_div_lt_one_div_of_lt hrpos (expNeg β).2.2
      simpa using h
    have hinv_lt : (expNeg β : ℝ)⁻¹ < 2 := by
      have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1 / 2)
        (expNeg β).2.1
      norm_num at h ⊢
      exact h
    have hden : 0 < Real.sqrt ((expNeg β : ℝ)⁻¹ - 1) := Real.sqrt_pos.2 (by linarith)
    exact div_neg_of_neg_of_pos (by linarith) hden
  have hcoeff :
      2 * (1 - (p : ℝ)) * (1 - Real.exp γ) * Real.sqrt (2 / Real.pi) *
        ((expNeg β : ℝ)⁻¹ - 2) / Real.sqrt ((expNeg β : ℝ)⁻¹ - 1) >
      betaLevelScale p β := by
    let A := 2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)
    let a := 1 - Real.exp γ
    let R := ((expNeg β : ℝ)⁻¹ - 2) / Real.sqrt ((expNeg β : ℝ)⁻¹ - 1)
    have hA : 0 < A := by
      dsimp [A]
      exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr p.2.2))
        (Real.sqrt_pos.2 (by positivity))
    have ha0 : 0 < a := by
      dsimp [a]
      rw [sub_pos, Real.exp_lt_one_iff]
      exact γ.2
    have ha1 : a < 1 := by dsimp [a]; linarith [Real.exp_pos (γ : ℝ)]
    have hmul : a * R > R := by
      simpa using mul_lt_mul_of_neg_right ha1 hratio_neg
    have hmul' : A * (a * R) > A * R :=
      mul_lt_mul_of_pos_left hmul hA
    calc
      2 * (1 - (p : ℝ)) * (1 - Real.exp γ) * Real.sqrt (2 / Real.pi) *
          ((expNeg β : ℝ)⁻¹ - 2) / Real.sqrt ((expNeg β : ℝ)⁻¹ - 1) =
          A * (a * R) := by dsimp [A, a, R]; ring
      _ > A * R := hmul'
      _ = betaLevelScale p β := by
        dsimp [betaLevelScale, A, R, expNeg]
        ring
  have hlevel : PhiGamma ⟨-(η : ℝ), neg_lt_neg η.2.2⟩ <
      2 * (1 - (p : ℝ)) * (1 - Real.exp γ) * Real.sqrt (2 / Real.pi) *
        ((expNeg β : ℝ)⁻¹ - 2) / Real.sqrt ((expNeg β : ℝ)⁻¹ - 1) := lt_trans hscale hcoeff
  exact kappaStar_lt_of_level_bound p γ (expNeg β) η hlevel

end LISPowerLaw.Proofs.UpperExponent

end
