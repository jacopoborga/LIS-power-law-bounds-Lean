module

public import Mathlib
public import LISPowerLaw.Frozen.D40_kappaStar
public import LISPowerLaw.Frozen.S41_kappaStar_spec
public import LISPowerLaw.Proofs.KappaStar.Gamma
public import LISPowerLaw.Frozen.S44_lambdaUpper_inner_bddAbove

@[expose] public section

namespace LISPowerLaw.Proofs.Exponents

open LISPowerLaw

/-- The implicit positive solution `kappaStar` is antitone in its parameter `p`. -/
theorem kappaStar_antitone_p (p p' : Set.Ioo (0 : ℝ) 1) (hpp' : (p : ℝ) ≤ p')
    (gamma : Set.Iio (0 : ℝ)) (r : Set.Ioo (1 / 2 : ℝ) 1) :
    kappaStar p' gamma r ≤ kappaStar p gamma r := by
  obtain ⟨hk, hkeq⟩ := kappaStar_spec p gamma r
  obtain ⟨hk', hk'eq⟩ := kappaStar_spec p' gamma r
  let q : Set.Ioo (-(1 / 2 : ℝ)) 0 :=
    ⟨-kappaStar p gamma r, by constructor <;> linarith [hk.1, hk.2]⟩
  let q' : Set.Ioo (-(1 / 2 : ℝ)) 0 :=
    ⟨-kappaStar p' gamma r, by constructor <;> linarith [hk'.1, hk'.2]⟩
  have hr_inv_lt : (r : ℝ)⁻¹ < 2 := by
    rw [inv_eq_one_div]
    apply (div_lt_iff₀ (by linarith [r.2.1] : 0 < (r : ℝ))).2
    nlinarith [r.2.1]
  have hr_inv_gt : 1 < (r : ℝ)⁻¹ := by
    rw [inv_eq_one_div]
    apply (lt_div_iff₀ (by linarith [r.2.1] : 0 < (r : ℝ))).2
    nlinarith [r.2.2]
  have hg : 0 < 1 - Real.exp gamma := by
    have he : Real.exp (gamma : ℝ) < 1 := Real.exp_lt_one_iff.mpr gamma.property
    linarith
  have hfactor :
      2 * (1 - Real.exp gamma) * Real.sqrt (2 / Real.pi) *
          ((r : ℝ)⁻¹ - 2) / Real.sqrt ((r : ℝ)⁻¹ - 1) < 0 := by
    have hsqrtpi : 0 < Real.sqrt (2 / Real.pi) :=
      Real.sqrt_pos.2 (by positivity)
    have hnum : 0 < 2 * (1 - Real.exp gamma) * Real.sqrt (2 / Real.pi) := by
      exact mul_pos (mul_pos (by norm_num) hg) hsqrtpi
    have hratio : (r : ℝ)⁻¹ - 2 < 0 := by linarith
    have hden : 0 < Real.sqrt ((r : ℝ)⁻¹ - 1) := Real.sqrt_pos.2 (by linarith)
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hnum hratio) hden
  have hcoef :
      2 * (1 - (p : ℝ)) * (1 - Real.exp gamma) * Real.sqrt (2 / Real.pi) *
          ((r : ℝ)⁻¹ - 2) / Real.sqrt ((r : ℝ)⁻¹ - 1) ≤
      2 * (1 - (p' : ℝ)) * (1 - Real.exp gamma) * Real.sqrt (2 / Real.pi) *
          ((r : ℝ)⁻¹ - 2) / Real.sqrt ((r : ℝ)⁻¹ - 1) := by
    have hp : 1 - (p' : ℝ) ≤ 1 - (p : ℝ) := by linarith
    have hm := mul_le_mul_of_nonpos_right hp hfactor.le
    calc
      2 * (1 - (p : ℝ)) * (1 - Real.exp gamma) * Real.sqrt (2 / Real.pi) *
          ((r : ℝ)⁻¹ - 2) / Real.sqrt ((r : ℝ)⁻¹ - 1) =
        (1 - (p : ℝ)) *
          (2 * (1 - Real.exp gamma) * Real.sqrt (2 / Real.pi) *
            ((r : ℝ)⁻¹ - 2) / Real.sqrt ((r : ℝ)⁻¹ - 1)) := by ring
      _ ≤ (1 - (p' : ℝ)) *
          (2 * (1 - Real.exp gamma) * Real.sqrt (2 / Real.pi) *
            ((r : ℝ)⁻¹ - 2) / Real.sqrt ((r : ℝ)⁻¹ - 1)) := hm
      _ = 2 * (1 - (p' : ℝ)) * (1 - Real.exp gamma) * Real.sqrt (2 / Real.pi) *
          ((r : ℝ)⁻¹ - 2) / Real.sqrt ((r : ℝ)⁻¹ - 1) := by ring
  have hphi : PhiGamma ⟨(q : ℝ), q.2.1⟩ ≤ PhiGamma ⟨(q' : ℝ), q'.2.1⟩ := by
    rw [show PhiGamma ⟨(q : ℝ), q.2.1⟩ =
          2 * (1 - (p : ℝ)) * (1 - Real.exp gamma) * Real.sqrt (2 / Real.pi) *
            ((r : ℝ)⁻¹ - 2) / Real.sqrt ((r : ℝ)⁻¹ - 1) by
          dsimp [q]
          linarith [hkeq],
      show PhiGamma ⟨(q' : ℝ), q'.2.1⟩ =
          2 * (1 - (p' : ℝ)) * (1 - Real.exp gamma) * Real.sqrt (2 / Real.pi) *
            ((r : ℝ)⁻¹ - 2) / Real.sqrt ((r : ℝ)⁻¹ - 1) by
          dsimp [q']
          linarith [hk'eq]]
    exact hcoef
  have hq : (q : ℝ) ≤ q' := by
    by_contra hn
    have hlt : (q' : ℝ) < q := lt_of_not_ge hn
    have hrev := phiGamma_strictMono hlt
    change PhiGamma ⟨(q' : ℝ), q'.2.1⟩ < PhiGamma ⟨(q : ℝ), q.2.1⟩ at hrev
    exact (not_lt_of_ge hphi) hrev
  dsimp [q, q'] at hq
  linarith

/-- The nested supremum `lambdaUpper` is antitone in its parameter `p`. -/
theorem lambdaUpper_antitone_p (p p' : Set.Ioo (0 : ℝ) 1) (hpp' : (p : ℝ) ≤ p') :
    lambdaUpper p' ≤ lambdaUpper p := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : Nonempty (Set.Ioo (0 : ℝ) (Real.log 2)) :=
    ⟨⟨Real.log 2 / 2, by constructor <;> linarith⟩⟩
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, by norm_num⟩⟩
  have : Nonempty (Set.Iio (0 : ℝ)) := ⟨⟨-1, by norm_num⟩⟩
  change (⨆ beta : Set.Ioo (0 : ℝ) (Real.log 2), ⨆ delta : Set.Ioi (0 : ℝ),
      min ((beta : ℝ) * delta)
        (⨆ gamma : Set.Iio (0 : ℝ), (gamma : ℝ) * delta +
          kappaStar p' gamma (expNeg beta))) ≤
    ⨆ beta : Set.Ioo (0 : ℝ) (Real.log 2), ⨆ delta : Set.Ioi (0 : ℝ),
      min ((beta : ℝ) * delta)
        (⨆ gamma : Set.Iio (0 : ℝ), (gamma : ℝ) * delta +
          kappaStar p gamma (expNeg beta))
  refine ciSup_le fun beta => ?_
  refine ciSup_le fun delta => ?_
  have hinner : (⨆ gamma : Set.Iio (0 : ℝ), (gamma : ℝ) * delta +
      kappaStar p' gamma (expNeg beta)) ≤
      ⨆ gamma : Set.Iio (0 : ℝ), (gamma : ℝ) * delta +
        kappaStar p gamma (expNeg beta) := by
    refine ciSup_le fun gamma => ?_
    have hκ := kappaStar_antitone_p p p' hpp' gamma (expNeg beta)
    calc
      (gamma : ℝ) * delta + kappaStar p' gamma (expNeg beta) ≤
          (gamma : ℝ) * delta + kappaStar p gamma (expNeg beta) :=
        add_le_add_right hκ _
      _ ≤ ⨆ g : Set.Iio (0 : ℝ), (g : ℝ) * delta + kappaStar p g (expNeg beta) :=
        le_ciSup (lambdaUpper_inner_bddAbove p beta delta) gamma
  have hmin : min ((beta : ℝ) * delta)
      (⨆ gamma : Set.Iio (0 : ℝ), (gamma : ℝ) * delta +
        kappaStar p' gamma (expNeg beta)) ≤
      min ((beta : ℝ) * delta)
        (⨆ gamma : Set.Iio (0 : ℝ), (gamma : ℝ) * delta +
          kappaStar p gamma (expNeg beta)) :=
    min_le_min le_rfl hinner
  exact hmin.trans
    ((le_ciSup (lambdaUpper_outer_bddAbove p beta) delta).trans
      (le_ciSup (lambdaUpper_bddAbove p) beta))

end LISPowerLaw.Proofs.Exponents

end
