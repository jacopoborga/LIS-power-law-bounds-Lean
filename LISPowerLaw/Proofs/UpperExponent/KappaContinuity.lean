module

public import Mathlib
public import LISPowerLaw.Frozen.D40_kappaStar
public import LISPowerLaw.Frozen.D42_expNeg
public import LISPowerLaw.Frozen.S41_kappaStar_spec
public import LISPowerLaw.Proofs.KappaStar.Gamma
public import LISPowerLaw.Proofs.UpperExponent.GammaInverse

@[expose] public section

namespace LISPowerLaw.Proofs.UpperExponent

open LISPowerLaw

/-- The negative level prescribed by the Gamma equation for `kappaStar`. -/
noncomputable def kappaStarLevel (p : Set.Ioo (0 : ℝ) 1) (γ : Set.Iio (0 : ℝ))
    (β : Set.Ioo (0 : ℝ) (Real.log 2)) : ℝ :=
  2 * (1 - (p : ℝ)) * (1 - Real.exp γ) * Real.sqrt (2 / Real.pi) *
    ((expNeg β : ℝ)⁻¹ - 2) / Real.sqrt ((expNeg β : ℝ)⁻¹ - 1)

/-- The level prescribed by the root equation is negative. -/
theorem kappaStarLevel_neg (p : Set.Ioo (0 : ℝ) 1) (γ : Set.Iio (0 : ℝ))
    (β : Set.Ioo (0 : ℝ) (Real.log 2)) : kappaStarLevel p γ β < 0 := by
  obtain ⟨hk, heq⟩ := kappaStar_spec p γ (expNeg β)
  let q : Set.Ioo (-(1 / 2 : ℝ)) 0 :=
    ⟨-kappaStar p γ (expNeg β), by constructor <;> linarith [hk.1, hk.2]⟩
  have hlevel : PhiGamma ⟨(q : ℝ), q.2.1⟩ = kappaStarLevel p γ β := by
    dsimp [q, kappaStarLevel]
    linarith [heq]
  rw [← hlevel]
  exact phiGamma_neg q

/-- `kappaStar` is the negative of the inverse Gamma level. -/
theorem kappaStar_eq_neg_phiGammaInverse (p : Set.Ioo (0 : ℝ) 1)
    (γ : Set.Iio (0 : ℝ)) (β : Set.Ioo (0 : ℝ) (Real.log 2)) :
    kappaStar p γ (expNeg β) =
      -(phiGammaInverse ⟨kappaStarLevel p γ β, kappaStarLevel_neg p γ β⟩ : ℝ) := by
  obtain ⟨hk, heq⟩ := kappaStar_spec p γ (expNeg β)
  let q : Set.Ioo (-(1 / 2 : ℝ)) 0 :=
    ⟨-kappaStar p γ (expNeg β), by constructor <;> linarith [hk.1, hk.2]⟩
  have hlevel : PhiGamma ⟨(q : ℝ), q.2.1⟩ = kappaStarLevel p γ β := by
    dsimp [q, kappaStarLevel]
    linarith [heq]
  have huni := existsUnique_phiGamma_eq (kappaStarLevel p γ β) (kappaStarLevel_neg p γ β)
  have hq : q = phiGammaInverse ⟨kappaStarLevel p γ β, kappaStarLevel_neg p γ β⟩ :=
    huni.unique (y₁ := q) hlevel (phiGammaInverse_spec ⟨kappaStarLevel p γ β,
      kappaStarLevel_neg p γ β⟩)
  have hval := congrArg Subtype.val hq
  dsimp [q] at hval
  linarith

/-- The implicit root is jointly continuous in `γ` and `β`. -/
theorem continuous_kappaStar_gamma_beta (p : Set.Ioo (0 : ℝ) 1) :
    Continuous (fun z : Set.Iio (0 : ℝ) × Set.Ioo (0 : ℝ) (Real.log 2) =>
      kappaStar p z.1 (expNeg z.2)) := by
  have hExpNeg : Continuous (fun β : Set.Ioo (0 : ℝ) (Real.log 2) => (expNeg β : ℝ)) := by
    unfold expNeg
    change Continuous (fun β : Set.Ioo (0 : ℝ) (Real.log 2) => Real.exp (-(β : ℝ)))
    fun_prop
  have hr : Continuous (fun z : Set.Iio (0 : ℝ) × Set.Ioo (0 : ℝ) (Real.log 2) =>
      (expNeg z.2 : ℝ)) := hExpNeg.comp continuous_snd
  have hinv : Continuous (fun z : Set.Iio (0 : ℝ) × Set.Ioo (0 : ℝ) (Real.log 2) =>
      (expNeg z.2 : ℝ)⁻¹) :=
    hr.inv₀ fun z => ne_of_gt (lt_trans (by norm_num) (expNeg z.2).2.1)
  have hdenpos (z : Set.Iio (0 : ℝ) × Set.Ioo (0 : ℝ) (Real.log 2)) :
      0 < Real.sqrt ((expNeg z.2 : ℝ)⁻¹ - 1) := by
    have hrpos : 0 < (expNeg z.2 : ℝ) := lt_trans (by norm_num) (expNeg z.2).2.1
    have hrlt : (expNeg z.2 : ℝ) < 1 := (expNeg z.2).2.2
    have hinvgt : 1 < (expNeg z.2 : ℝ)⁻¹ := by
      have hh := one_div_lt_one_div_of_lt hrpos hrlt
      simpa using hh
    exact Real.sqrt_pos.2 (by linarith)
  have hlevel : Continuous (fun z : Set.Iio (0 : ℝ) × Set.Ioo (0 : ℝ) (Real.log 2) =>
      kappaStarLevel p z.1 z.2) := by
    have hdenarg : Continuous (fun z : Set.Iio (0 : ℝ) × Set.Ioo (0 : ℝ) (Real.log 2) =>
        (expNeg z.2 : ℝ)⁻¹ - 1) := hinv.sub continuous_const
    have hden : Continuous (fun z : Set.Iio (0 : ℝ) × Set.Ioo (0 : ℝ) (Real.log 2) =>
        Real.sqrt ((expNeg z.2 : ℝ)⁻¹ - 1)) := Real.continuous_sqrt.comp hdenarg
    have hnum : Continuous (fun z : Set.Iio (0 : ℝ) × Set.Ioo (0 : ℝ) (Real.log 2) =>
        2 * (1 - (p : ℝ)) * (1 - Real.exp z.1) * Real.sqrt (2 / Real.pi) *
          ((expNeg z.2 : ℝ)⁻¹ - 2)) := by fun_prop
    have hquot := hnum.div₀ hden (fun z => (hdenpos z).ne')
    convert hquot using 1; rfl
  let levelPoint : Set.Iio (0 : ℝ) × Set.Ioo (0 : ℝ) (Real.log 2) → Set.Iio (0 : ℝ) :=
    fun z => ⟨kappaStarLevel p z.1 z.2, kappaStarLevel_neg p z.1 z.2⟩
  have hlevelSubtype : Continuous levelPoint :=
    hlevel.codRestrict (fun z => by
      change kappaStarLevel p z.1 z.2 < 0
      exact kappaStarLevel_neg p z.1 z.2)
  have hinv : Continuous (fun z => phiGammaInverse (levelPoint z)) :=
    phiGammaInverse_continuous.comp hlevelSubtype
  have hneg : Continuous (fun z : Set.Iio (0 : ℝ) × Set.Ioo (0 : ℝ) (Real.log 2) =>
      -(phiGammaInverse (levelPoint z) : ℝ)) :=
    continuous_neg.comp (continuous_subtypeVal.comp hinv)
  have heq : (fun z : Set.Iio (0 : ℝ) × Set.Ioo (0 : ℝ) (Real.log 2) =>
      kappaStar p z.1 (expNeg z.2)) = fun z =>
      -(phiGammaInverse (levelPoint z) : ℝ) := by
    funext z
    exact kappaStar_eq_neg_phiGammaInverse p z.1 z.2
  rw [heq]
  exact hneg

end LISPowerLaw.Proofs.UpperExponent

end
