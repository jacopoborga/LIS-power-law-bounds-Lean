module

public import Mathlib
public import LISPowerLaw.Frozen.D40_kappaStar
public import LISPowerLaw.Frozen.D42_expNeg
public import LISPowerLaw.Proofs.Exponents.Positive
public import LISPowerLaw.Proofs.UpperExponent.BetaBoundary
public import LISPowerLaw.Proofs.UpperExponent.GammaBoundary
public import LISPowerLaw.Proofs.UpperExponent.SmallBeta

@[expose] public section

namespace LISPowerLaw.Proofs.UpperExponent

open Filter LISPowerLaw Topology

/-- A maximizing sequence cannot approach the upper endpoint of the β interval. -/
theorem eventually_beta_below_log2_margin (p : Set.Ioo (0 : ℝ) 1)
    (β : ℕ → Set.Ioo (0 : ℝ) (Real.log 2)) (δ : ℕ → Set.Ioi (0 : ℝ))
    (hlim : Tendsto (fun n => min ((β n : ℝ) * δ n)
      (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ n + kappaStar p γ (expNeg (β n))))
      atTop (𝓝 (lambdaUpper p))) :
    ∃ margin : ℝ, 0 < margin ∧
      ∀ᶠ n : ℕ in atTop, (β n : ℝ) ≤ Real.log 2 - margin := by
  have hpos : 0 < lambdaUpper p := LISPowerLaw.Proofs.Exponents.lambdaUpper_pos p
  let η : Set.Ioo (0 : ℝ) (1 / 2 : ℝ) := ⟨min (lambdaUpper p / 2) (1 / 4), by
    constructor
    · exact lt_min (by linarith) (by norm_num)
    · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have heta_below_value : (η : ℝ) < lambdaUpper p := by
    dsimp [η]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨margin, hmargin, huniform⟩ := exists_uniform_kappa_bound_near_beta_top p η
  have hnear : ∀ᶠ n : ℕ in atTop,
      (η : ℝ) < min ((β n : ℝ) * δ n)
        (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ n + kappaStar p γ (expNeg (β n))) :=
    (tendsto_order.1 hlim).1 (η : ℝ) heta_below_value
  refine ⟨margin, hmargin, ?_⟩
  by_contra hbad
  have hfreq : ∃ᶠ n : ℕ in atTop, Real.log 2 - margin < (β n : ℝ) := by
    rw [Filter.not_eventually] at hbad
    exact hbad.mono fun n hn => lt_of_not_ge hn
  obtain ⟨n, htop, hlarge⟩ := (hfreq.and_eventually hnear).exists
  have hinner : (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ n + kappaStar p γ (expNeg (β n))) ≤
      (η : ℝ) := by
    apply ciSup_le
    intro γ
    have hγδ : (γ : ℝ) * δ n ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg γ.2.le (δ n).2.le
    have hκ : kappaStar p γ (expNeg (β n)) < η := huniform (β n) htop γ
    linarith
  have hobj : min ((β n : ℝ) * δ n)
      (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ n + kappaStar p γ (expNeg (β n))) ≤ η :=
    (min_le_right _ _).trans hinner
  exact (not_lt_of_ge hobj) hlarge
/-- If β stays away from zero, a maximizing sequence also has bounded δ coordinates. -/
theorem eventually_delta_upper_bound_of_beta_lower (p : Set.Ioo (0 : ℝ) 1)
    (β : ℕ → Set.Ioo (0 : ℝ) (Real.log 2)) (δ : ℕ → Set.Ioi (0 : ℝ))
    (hlim : Tendsto (fun n => min ((β n : ℝ) * δ n)
      (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ n + kappaStar p γ (expNeg (β n))))
      atTop (𝓝 (lambdaUpper p)))
    (b : ℝ) (hb : 0 < b) (hβ : ∀ᶠ n : ℕ in atTop, b ≤ β n) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, (δ n : ℝ) ≤ D := by
  have hpos : 0 < lambdaUpper p := LISPowerLaw.Proofs.Exponents.lambdaUpper_pos p
  let η : Set.Ioo (0 : ℝ) (1 / 2 : ℝ) := ⟨min (lambdaUpper p / 4) (1 / 4), by
    constructor
    · exact lt_min (by linarith) (by norm_num)
    · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have heta : (η : ℝ) < lambdaUpper p / 2 := by
    dsimp [η]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨margin, hmargin, huniform⟩ :=
    exists_uniform_kappa_bound_near_gamma_zero p b hb η
  have hnear : ∀ᶠ n : ℕ in atTop,
      lambdaUpper p / 2 < min ((β n : ℝ) * δ n)
        (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ n + kappaStar p γ (expNeg (β n))) :=
    (tendsto_order.1 hlim).1 (lambdaUpper p / 2) (by linarith)
  refine ⟨1 / margin, by positivity, ?_⟩
  by_contra hbad
  have hfreq : ∃ᶠ n : ℕ in atTop, 1 / margin < (δ n : ℝ) := by
    rw [Filter.not_eventually] at hbad
    exact hbad.mono fun n hn => lt_of_not_ge hn
  obtain ⟨n, hlarge, hbeta, hvalue⟩ := (hfreq.and_eventually (hβ.and hnear)).exists
  have hinner : (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ n + kappaStar p γ (expNeg (β n))) ≤
      lambdaUpper p / 2 := by
    apply ciSup_le
    intro γ
    by_cases hγ : -margin < (γ : ℝ)
    · have hκ := huniform (β n) hbeta γ hγ
      have hγδ : (γ : ℝ) * δ n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg γ.2.le (δ n).2.le
      have hκhalf : kappaStar p γ (expNeg (β n)) < lambdaUpper p / 2 := lt_trans hκ heta
      linarith
    · have hγm : (γ : ℝ) ≤ -margin := le_of_not_gt hγ
      have hγδ : (γ : ℝ) * δ n ≤ -margin * δ n :=
        mul_le_mul_of_nonneg_right hγm (δ n).2.le
      have hmarginδ : 1 < margin * δ n := by
        rw [div_lt_iff₀ hmargin] at hlarge
        nlinarith
      obtain ⟨hκpos, hκlt⟩ := (kappaStar_spec p γ (expNeg (β n))).choose
      have hκhalf : kappaStar p γ (expNeg (β n)) < 1 / 2 := hκlt
      have hterm : (γ : ℝ) * δ n + kappaStar p γ (expNeg (β n)) < lambdaUpper p / 2 := by
        have hsum : (γ : ℝ) * δ n + kappaStar p γ (expNeg (β n)) < -1 / 2 := by
          linarith [hγδ, hmarginδ, hκhalf]
        linarith
      exact hterm.le
  have hobj : min ((β n : ℝ) * δ n)
      (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ n + kappaStar p γ (expNeg (β n))) ≤
      lambdaUpper p / 2 := (min_le_right _ _).trans hinner
  exact (not_lt_of_ge hobj) hvalue

/-- Positivity of `lambdaUpper` keeps the β coordinates of a maximizing sequence away from zero. -/
theorem eventually_beta_lower_bound_positive (p : Set.Ioo (0 : ℝ) 1)
    (β : ℕ → Set.Ioo (0 : ℝ) (Real.log 2)) (δ : ℕ → Set.Ioi (0 : ℝ))
    (hlim : Tendsto (fun n => min ((β n : ℝ) * δ n)
      (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ n + kappaStar p γ (expNeg (β n))))
      atTop (𝓝 (lambdaUpper p))) :
    ∃ cutoff : ℝ, 0 < cutoff ∧ ∀ᶠ n : ℕ in atTop, cutoff ≤ β n := by
  obtain ⟨cutoff, hcutoff, hsmall⟩ := exists_beta_cutoff_for_inner_bound p
  have hnear : ∀ᶠ n : ℕ in atTop,
      lambdaUpper p / 2 < min ((β n : ℝ) * δ n)
        (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ n + kappaStar p γ (expNeg (β n))) :=
    (tendsto_order.1 hlim).1 (lambdaUpper p / 2)
      (by have hpos := LISPowerLaw.Proofs.Exponents.lambdaUpper_pos p; linarith)
  refine ⟨cutoff, hcutoff, ?_⟩
  by_contra hbad
  have hfreq : ∃ᶠ n : ℕ in atTop, (β n : ℝ) < cutoff := by
    rw [Filter.not_eventually] at hbad
    exact hbad.mono fun n hn => lt_of_not_ge hn
  obtain ⟨n, hnsmall, hnlarge⟩ := (hfreq.and_eventually hnear).exists
  have hβδ : lambdaUpper p / 2 < (β n : ℝ) * δ n :=
    lt_of_lt_of_le hnlarge (min_le_left _ _)
  have hinner := hsmall (β n) hnsmall (δ n) hβδ
  have hobj : min ((β n : ℝ) * δ n)
      (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ n + kappaStar p γ (expNeg (β n))) ≤
      lambdaUpper p / 2 := (min_le_right _ _).trans hinner
  exact (not_lt_of_ge hobj) hnlarge

/-- Every maximizing sequence has δ coordinates bounded above. -/
theorem eventually_delta_upper_bound (p : Set.Ioo (0 : ℝ) 1)
    (β : ℕ → Set.Ioo (0 : ℝ) (Real.log 2)) (δ : ℕ → Set.Ioi (0 : ℝ))
    (hlim : Tendsto (fun n => min ((β n : ℝ) * δ n)
      (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ n + kappaStar p γ (expNeg (β n))))
      atTop (𝓝 (lambdaUpper p))) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, (δ n : ℝ) ≤ D := by
  obtain ⟨b, hb, hβ⟩ := eventually_beta_lower_bound_positive p β δ hlim
  exact eventually_delta_upper_bound_of_beta_lower p β δ hlim b hb hβ

end LISPowerLaw.Proofs.UpperExponent

end
