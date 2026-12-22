module

public import Mathlib
public import LISPowerLaw.Frozen.D43_lambdaUpper
public import LISPowerLaw.Frozen.S44_lambdaUpper_inner_bddAbove

@[expose] public section

namespace LISPowerLaw.Proofs.Exponents

open LISPowerLaw

/-- The nested supremum defining `lambdaUpper` has a positive value. -/
theorem lambdaUpper_pos (p : Set.Ioo (0 : ℝ) 1) : 0 < lambdaUpper p := by
  let beta : Set.Ioo (0 : ℝ) (Real.log 2) :=
    ⟨Real.log 2 / 2, by
      have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith,
      by
      have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith⟩
  let gamma : Set.Iio (0 : ℝ) := ⟨-1, by norm_num⟩
  have hκ := (kappaStar_spec p gamma (expNeg beta)).choose
  have hκpos : 0 < kappaStar p gamma (expNeg beta) := hκ.1
  let delta : Set.Ioi (0 : ℝ) :=
    ⟨kappaStar p gamma (expNeg beta) / 2, by
      exact div_pos hκpos (by norm_num)⟩
  have hbeta_delta : 0 < (beta : ℝ) * delta := by
    exact mul_pos beta.2.1 delta.2
  have hgamma_delta : 0 < (gamma : ℝ) * delta + kappaStar p gamma (expNeg beta) := by
    change 0 < (-1 : ℝ) * (kappaStar p gamma (expNeg beta) / 2) +
      kappaStar p gamma (expNeg beta)
    linarith
  have hinner : (gamma : ℝ) * delta + kappaStar p gamma (expNeg beta) ≤
      ⨆ g : Set.Iio (0 : ℝ), (g : ℝ) * delta + kappaStar p g (expNeg beta) :=
    le_ciSup (lambdaUpper_inner_bddAbove p beta delta) gamma
  have hvalue : 0 < min ((beta : ℝ) * delta)
      (⨆ g : Set.Iio (0 : ℝ), (g : ℝ) * delta + kappaStar p g (expNeg beta)) :=
    lt_min hbeta_delta (lt_of_lt_of_le hgamma_delta hinner)
  have hdelta : min ((beta : ℝ) * delta)
      (⨆ g : Set.Iio (0 : ℝ), (g : ℝ) * delta + kappaStar p g (expNeg beta)) ≤
      ⨆ d : Set.Ioi (0 : ℝ), min ((beta : ℝ) * d)
        (⨆ g : Set.Iio (0 : ℝ), (g : ℝ) * d + kappaStar p g (expNeg beta)) :=
    le_ciSup (lambdaUpper_outer_bddAbove p beta) delta
  have hbeta : (⨆ d : Set.Ioi (0 : ℝ), min ((beta : ℝ) * d)
      (⨆ g : Set.Iio (0 : ℝ), (g : ℝ) * d + kappaStar p g (expNeg beta))) ≤
      ⨆ b : Set.Ioo (0 : ℝ) (Real.log 2), ⨆ d : Set.Ioi (0 : ℝ),
        min ((b : ℝ) * d)
          (⨆ g : Set.Iio (0 : ℝ), (g : ℝ) * d + kappaStar p g (expNeg b)) :=
    le_ciSup (lambdaUpper_bddAbove p) beta
  change 0 < ⨆ b : Set.Ioo (0 : ℝ) (Real.log 2), ⨆ d : Set.Ioi (0 : ℝ),
    min ((b : ℝ) * d)
      (⨆ g : Set.Iio (0 : ℝ), (g : ℝ) * d + kappaStar p g (expNeg b))
  exact lt_of_lt_of_le hvalue (hdelta.trans hbeta)

end LISPowerLaw.Proofs.Exponents

end
