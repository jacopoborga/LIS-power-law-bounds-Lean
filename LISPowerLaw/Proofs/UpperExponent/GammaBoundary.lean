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

/-- For β bounded below, the β-dependent factor in the root equation is uniformly bounded. -/
theorem beta_ratio_lower_bound (b : ℝ) (hb : 0 < b)
    (β : Set.Ioo (0 : ℝ) (Real.log 2)) (hbβ : b ≤ β) :
    -1 / Real.sqrt (Real.exp b - 1) ≤
      ((expNeg β : ℝ)⁻¹ - 2) / Real.sqrt ((expNeg β : ℝ)⁻¹ - 1) := by
  have hr : (expNeg β : ℝ)⁻¹ = Real.exp β := by
    change (Real.exp (-(β : ℝ)))⁻¹ = Real.exp (β : ℝ)
    rw [Real.exp_neg, inv_inv]
  have htlo : 1 < Real.exp b := (Real.one_lt_exp_iff).2 hb
  have ht : Real.exp b ≤ Real.exp (β : ℝ) := Real.exp_le_exp.mpr hbβ
  have hthi : Real.exp (β : ℝ) < 2 := by
    calc
      Real.exp (β : ℝ) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr β.2.2
      _ = 2 := Real.exp_log (by norm_num)
  have hs : 0 < Real.sqrt (Real.exp b - 1) := Real.sqrt_pos.2 (by linarith)
  have hd : 0 < Real.sqrt (Real.exp (β : ℝ) - 1) := Real.sqrt_pos.2 (by linarith)
  have hsd : Real.sqrt (Real.exp b - 1) ≤ Real.sqrt (Real.exp (β : ℝ) - 1) :=
    Real.sqrt_le_sqrt (by linarith)
  have hu0 : 0 ≤ 2 - Real.exp (β : ℝ) := by linarith
  have hu1 : 2 - Real.exp (β : ℝ) ≤ 1 := by linarith
  have hus : (2 - Real.exp (β : ℝ)) * Real.sqrt (Real.exp b - 1) ≤
      Real.sqrt (Real.exp (β : ℝ) - 1) := by
    calc
      (2 - Real.exp (β : ℝ)) * Real.sqrt (Real.exp b - 1) ≤
          1 * Real.sqrt (Real.exp b - 1) :=
        mul_le_mul_of_nonneg_right hu1 (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (Real.exp (β : ℝ) - 1) := by simpa using hsd
  have hdiv : (2 - Real.exp (β : ℝ)) / Real.sqrt (Real.exp (β : ℝ) - 1) ≤
      1 / Real.sqrt (Real.exp b - 1) := by
    rw [div_le_iff₀ hd]
    calc
      2 - Real.exp (β : ℝ) ≤ Real.sqrt (Real.exp (β : ℝ) - 1) /
          Real.sqrt (Real.exp b - 1) := (le_div_iff₀ hs).2 hus
      _ = 1 / Real.sqrt (Real.exp b - 1) * Real.sqrt (Real.exp (β : ℝ) - 1) := by ring
  rw [hr]
  calc
    -1 / Real.sqrt (Real.exp b - 1) = -(1 / Real.sqrt (Real.exp b - 1)) := by ring
    _ ≤
        -((2 - Real.exp (β : ℝ)) / Real.sqrt (Real.exp (β : ℝ) - 1)) :=
      neg_le_neg hdiv
    _ = (Real.exp (β : ℝ) - 2) / Real.sqrt (Real.exp (β : ℝ) - 1) := by ring

/-- Uniformly over β bounded away from zero, `kappaStar` vanishes as γ approaches zero. -/
theorem exists_uniform_kappa_bound_near_gamma_zero (p : Set.Ioo (0 : ℝ) 1)
    (b : ℝ) (hb : 0 < b) (η : Set.Ioo (0 : ℝ) (1 / 2 : ℝ)) :
    ∃ margin : ℝ, 0 < margin ∧
      ∀ β : Set.Ioo (0 : ℝ) (Real.log 2), b ≤ β →
        ∀ γ : Set.Iio (0 : ℝ), -margin < γ → kappaStar p γ (expNeg β) < η := by
  let A := 2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)
  let S := Real.sqrt (Real.exp b - 1)
  let M := A / S
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr p.2.2))
      (Real.sqrt_pos.2 (by positivity))
  have hS : 0 < S := by dsimp [S]; exact Real.sqrt_pos.2 (by linarith [(Real.one_lt_exp_iff).2 hb])
  have hM : 0 < M := div_pos hA hS
  have hηphi : PhiGamma ⟨-(η : ℝ), neg_lt_neg η.2.2⟩ < 0 :=
    phiGamma_neg ⟨-(η : ℝ), ⟨neg_lt_neg η.2.2, neg_neg_of_pos η.2.1⟩⟩
  have hc : 0 < -PhiGamma ⟨-(η : ℝ), neg_lt_neg η.2.2⟩ := by linarith
  have hcont : ContinuousAt (fun x : ℝ => M * (1 - Real.exp x)) 0 := by fun_prop
  have hsmall : ∀ᶠ x : ℝ in 𝓝 0,
      M * (1 - Real.exp x) < -PhiGamma ⟨-(η : ℝ), neg_lt_neg η.2.2⟩ := by
    have hzero : M * (1 - Real.exp (0 : ℝ)) = 0 := by simp
    exact hcont.tendsto.eventually (Iio_mem_nhds (by rw [hzero]; exact hc))
  obtain ⟨radius, hradius, hball⟩ := Metric.eventually_nhds_iff.1 hsmall
  refine ⟨radius / 2, by positivity, ?_⟩
  intro β hbβ γ hγ
  have hγ0 : (γ : ℝ) < 0 := γ.2
  have hdist : dist (γ : ℝ) 0 < radius := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hsmallγ : M * (1 - Real.exp γ) < -PhiGamma ⟨-(η : ℝ), neg_lt_neg η.2.2⟩ :=
    hball hdist
  have ha0 : 0 < 1 - Real.exp γ := by rw [sub_pos, Real.exp_lt_one_iff]; exact hγ0
  have hratio := beta_ratio_lower_bound b hb β hbβ
  have hcoeff :
      2 * (1 - (p : ℝ)) * (1 - Real.exp γ) * Real.sqrt (2 / Real.pi) *
        ((expNeg β : ℝ)⁻¹ - 2) / Real.sqrt ((expNeg β : ℝ)⁻¹ - 1) >
      PhiGamma ⟨-(η : ℝ), neg_lt_neg η.2.2⟩ := by
    have hratio' : -1 / S ≤
        ((expNeg β : ℝ)⁻¹ - 2) / Real.sqrt ((expNeg β : ℝ)⁻¹ - 1) := by
      simpa [S] using hratio
    let a := 1 - Real.exp γ
    have ha : a = 1 - Real.exp γ := rfl
    have hmul := mul_le_mul_of_nonneg_left hratio' (mul_nonneg hA.le ha0.le)
    have hbound : -M * (1 - Real.exp γ) ≤
        2 * (1 - (p : ℝ)) * (1 - Real.exp γ) * Real.sqrt (2 / Real.pi) *
          ((expNeg β : ℝ)⁻¹ - 2) / Real.sqrt ((expNeg β : ℝ)⁻¹ - 1) := by
      calc
        -M * (1 - Real.exp γ) = A * a * (-1 / S) := by dsimp [M, A, S, a]; ring
        _ ≤ A * a * (((expNeg β : ℝ)⁻¹ - 2) /
            Real.sqrt ((expNeg β : ℝ)⁻¹ - 1)) := by simpa [a] using hmul
        _ = 2 * (1 - (p : ℝ)) * (1 - Real.exp γ) * Real.sqrt (2 / Real.pi) *
            ((expNeg β : ℝ)⁻¹ - 2) / Real.sqrt ((expNeg β : ℝ)⁻¹ - 1) := by
          dsimp [A, a]
          ring
    change PhiGamma ⟨-(η : ℝ), neg_lt_neg η.2.2⟩ < _
    linarith [hbound, hsmallγ]
  exact kappaStar_lt_of_level_bound p γ (expNeg β) η hcoeff

end LISPowerLaw.Proofs.UpperExponent

end
