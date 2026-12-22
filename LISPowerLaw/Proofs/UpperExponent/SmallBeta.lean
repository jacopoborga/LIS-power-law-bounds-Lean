module

public import Mathlib
public import LISPowerLaw.Frozen.D40_kappaStar
public import LISPowerLaw.Frozen.D42_expNeg
public import LISPowerLaw.Frozen.S41_kappaStar_spec
public import LISPowerLaw.Proofs.Exponents.Positive
public import LISPowerLaw.Proofs.KappaStar.Gamma
public import LISPowerLaw.Proofs.UpperExponent.KappaStarBounds
public import LISPowerLaw.Proofs.UpperExponent.GammaBoundary

@[expose] public section

namespace LISPowerLaw.Proofs.UpperExponent

open LISPowerLaw

/-- For sufficiently small β, a positive value of βδ forces the inner supremum below λ*/2. -/
theorem exists_beta_cutoff_for_inner_bound (p : Set.Ioo (0 : ℝ) 1) :
    ∃ cutoff : ℝ, 0 < cutoff ∧
      ∀ β : Set.Ioo (0 : ℝ) (Real.log 2), (β : ℝ) < cutoff →
      ∀ δ : Set.Ioi (0 : ℝ), lambdaUpper p / 2 < (β : ℝ) * δ →
        (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ + kappaStar p γ (expNeg β)) ≤
          lambdaUpper p / 2 := by
  have hpos : 0 < lambdaUpper p := LISPowerLaw.Proofs.Exponents.lambdaUpper_pos p
  let η : Set.Ioo (0 : ℝ) (1 / 2 : ℝ) := ⟨min (lambdaUpper p / 4) (1 / 4), by
    constructor
    · exact lt_min (by positivity) (by norm_num)
    · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have heta : (η : ℝ) < lambdaUpper p / 2 := by
    dsimp [η]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hηphi : PhiGamma ⟨-(η : ℝ), neg_lt_neg η.2.2⟩ < 0 :=
    phiGamma_neg ⟨-(η : ℝ), ⟨neg_lt_neg η.2.2, neg_neg_of_pos η.2.1⟩⟩
  let A := 2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr p.2.2))
      (Real.sqrt_pos.2 (by positivity))
  let tau := -PhiGamma ⟨-(η : ℝ), neg_lt_neg η.2.2⟩ / (2 * A)
  have htau : 0 < tau := div_pos (by linarith) (mul_pos (by norm_num) hA)
  let cutoff := (tau * lambdaUpper p) ^ 2
  have hcutoff : 0 < cutoff := sq_pos_of_pos (mul_pos htau hpos)
  refine ⟨cutoff, hcutoff, ?_⟩
  intro β hβsmall δ hβδ
  have hroot : Real.sqrt (β : ℝ) < tau * lambdaUpper p := by
    have hsqrt := (Real.sqrt_lt_sqrt_iff β.2.1.le).2 hβsmall
    rw [show cutoff = (tau * lambdaUpper p) ^ 2 by rfl,
      Real.sqrt_sq (le_of_lt (mul_pos htau hpos))] at hsqrt
    exact hsqrt
  have hratio0 := beta_ratio_lower_bound (β : ℝ) β.2.1 β le_rfl
  have hexp : (β : ℝ) ≤ Real.exp β - 1 := by
    have h := Real.add_one_le_exp (β : ℝ)
    linarith
  have hrootle : Real.sqrt (β : ℝ) ≤ Real.sqrt (Real.exp β - 1) :=
    Real.sqrt_le_sqrt hexp
  have hrecip : 1 / Real.sqrt (Real.exp β - 1) ≤ 1 / Real.sqrt (β : ℝ) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.2 β.2.1) hrootle
  have hratio : -1 / Real.sqrt (β : ℝ) ≤
      ((expNeg β : ℝ)⁻¹ - 2) / Real.sqrt ((expNeg β : ℝ)⁻¹ - 1) := by
    calc
      -1 / Real.sqrt (β : ℝ) = -(1 / Real.sqrt (β : ℝ)) := by ring
      _ ≤ -(1 / Real.sqrt (Real.exp β - 1)) := neg_le_neg hrecip
      _ = -1 / Real.sqrt (Real.exp β - 1) := by ring
      _ ≤ ((expNeg β : ℝ)⁻¹ - 2) / Real.sqrt ((expNeg β : ℝ)⁻¹ - 1) := hratio0
  have hinner : (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ + kappaStar p γ (expNeg β)) ≤
      lambdaUpper p / 2 := by
    apply ciSup_le
    intro γ
    by_cases hnear : -tau * Real.sqrt (β : ℝ) < (γ : ℝ)
    · have hgammaneg : 1 - Real.exp γ ≤ -(γ : ℝ) := by
        have h := Real.add_one_le_exp (γ : ℝ)
        linarith
      have hgammaScale : (1 - Real.exp γ) / Real.sqrt (β : ℝ) < tau := by
        rw [div_lt_iff₀ (Real.sqrt_pos.2 β.2.1)]
        linarith
      have hfactor : 0 ≤ A * (1 - Real.exp γ) := by
        have hexp' : Real.exp γ < 1 := (Real.exp_lt_one_iff).2 γ.2
        exact mul_nonneg hA.le (sub_nonneg.mpr hexp'.le)
      have hratioTerm :
          -(A * (1 - Real.exp γ) / Real.sqrt (β : ℝ)) ≤
            2 * (1 - (p : ℝ)) * (1 - Real.exp γ) * Real.sqrt (2 / Real.pi) *
              ((expNeg β : ℝ)⁻¹ - 2) / Real.sqrt ((expNeg β : ℝ)⁻¹ - 1) := by
        have hmul := mul_le_mul_of_nonneg_left hratio hfactor
        calc
          -(A * (1 - Real.exp γ) / Real.sqrt (β : ℝ)) =
              A * (1 - Real.exp γ) * (-1 / Real.sqrt (β : ℝ)) := by ring
          _ ≤ A * (1 - Real.exp γ) *
              (((expNeg β : ℝ)⁻¹ - 2) / Real.sqrt ((expNeg β : ℝ)⁻¹ - 1)) := hmul
          _ = 2 * (1 - (p : ℝ)) * (1 - Real.exp γ) * Real.sqrt (2 / Real.pi) *
              ((expNeg β : ℝ)⁻¹ - 2) / Real.sqrt ((expNeg β : ℝ)⁻¹ - 1) := by
            dsimp [A]
            ring
      have hcoeff : PhiGamma ⟨-(η : ℝ), neg_lt_neg η.2.2⟩ <
          2 * (1 - (p : ℝ)) * (1 - Real.exp γ) * Real.sqrt (2 / Real.pi) *
            ((expNeg β : ℝ)⁻¹ - 2) / Real.sqrt ((expNeg β : ℝ)⁻¹ - 1) := by
        have hscale : -(A * (1 - Real.exp γ) / Real.sqrt (β : ℝ)) >
            PhiGamma ⟨-(η : ℝ), neg_lt_neg η.2.2⟩ := by
          have hgammaScale' := mul_lt_mul_of_pos_left hgammaScale hA
          dsimp [tau] at hgammaScale'
          have hrhs : A * (-PhiGamma ⟨-(η : ℝ), neg_lt_neg η.2.2⟩ / (2 * A)) =
              -PhiGamma ⟨-(η : ℝ), neg_lt_neg η.2.2⟩ / 2 := by field_simp
          rw [hrhs] at hgammaScale'
          have hscaled : A * (1 - Real.exp γ) / Real.sqrt (β : ℝ) <
              -PhiGamma ⟨-(η : ℝ), neg_lt_neg η.2.2⟩ / 2 := by
            convert hgammaScale' using 1; ring
          nlinarith [hscaled, hηphi]
        exact lt_of_lt_of_le hscale hratioTerm
      have hκ := kappaStar_lt_of_level_bound p γ (expNeg β) η hcoeff
      have hγδ : (γ : ℝ) * δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg γ.2.le δ.2.le
      have hκlt : kappaStar p γ (expNeg β) < lambdaUpper p / 2 := lt_trans hκ heta
      linarith
    · have hfar : (γ : ℝ) ≤ -tau * Real.sqrt (β : ℝ) := le_of_not_gt hnear
      have hfarProd : 1 / 2 < tau * lambdaUpper p / (2 * Real.sqrt (β : ℝ)) := by
        rw [lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.sqrt_pos.2 β.2.1))]
        nlinarith [hroot]
      have hscale : lambdaUpper p / (2 * Real.sqrt (β : ℝ)) ≤
          Real.sqrt (β : ℝ) * δ := by
        rw [div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.sqrt_pos.2 β.2.1))]
        have hsquare : Real.sqrt (β : ℝ) * Real.sqrt (β : ℝ) = β := by
          rw [← sq]
          exact Real.sq_sqrt β.2.1.le
        rw [← hsquare] at hβδ
        nlinarith [hβδ]
      have hlargeProd : 1 / 2 < tau * (Real.sqrt (β : ℝ) * δ) := by
        have hfarProd' : 1 / 2 < tau * (lambdaUpper p / (2 * Real.sqrt (β : ℝ))) := by
          convert hfarProd using 1; ring
        calc
          (1 / 2 : ℝ) < tau * (lambdaUpper p / (2 * Real.sqrt (β : ℝ))) := hfarProd'
          _ ≤ tau * (Real.sqrt (β : ℝ) * δ) := by
            exact mul_le_mul_of_nonneg_left hscale htau.le
      have hγδ : (γ : ℝ) * δ < -1 / 2 := by
        calc
          (γ : ℝ) * δ ≤ (-tau * Real.sqrt (β : ℝ)) * δ :=
            mul_le_mul_of_nonneg_right hfar δ.2.le
          _ = -(tau * (Real.sqrt (β : ℝ) * δ)) := by ring
          _ < -1 / 2 := by linarith
      obtain ⟨_, hκlt⟩ := kappaStar_spec p γ (expNeg β)
      have hterm : (γ : ℝ) * δ + kappaStar p γ (expNeg β) < 0 := by linarith
      exact hterm.le.trans (by linarith)
  exact hinner

end LISPowerLaw.Proofs.UpperExponent

end
