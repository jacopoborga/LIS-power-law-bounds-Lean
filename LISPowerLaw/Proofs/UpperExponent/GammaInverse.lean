module

public import Mathlib
public import LISPowerLaw.Frozen.D32_PhiGamma
public import LISPowerLaw.Proofs.KappaStar.Gamma

@[expose] public section

namespace LISPowerLaw.Proofs.UpperExponent

open LISPowerLaw

/-- The inverse of `PhiGamma` on its negative range. -/
noncomputable def phiGammaInverse (c : Set.Iio (0 : ℝ)) : Set.Ioo (-(1 / 2 : ℝ)) 0 :=
  Classical.choose (existsUnique_phiGamma_eq c (by exact c.2))

/-- The inverse map solves the defining Gamma level equation. -/
theorem phiGammaInverse_spec (c : Set.Iio (0 : ℝ)) :
    PhiGamma ⟨(phiGammaInverse c : ℝ), (phiGammaInverse c).2.1⟩ = c :=
  (Classical.choose_spec (existsUnique_phiGamma_eq c (by exact c.2))).1

/-- The inverse of the increasing Gamma map is monotone. -/
theorem phiGammaInverse_monotone :
    Monotone (fun c : Set.Iio (0 : ℝ) => phiGammaInverse c) := by
  intro c₁ c₂ h
  by_contra hnot
  have hrev : phiGammaInverse c₂ < phiGammaInverse c₁ := lt_of_not_ge hnot
  have hphi := phiGamma_strictMono hrev
  change PhiGamma ⟨(phiGammaInverse c₂ : ℝ), (phiGammaInverse c₂).2.1⟩ <
    PhiGamma ⟨(phiGammaInverse c₁ : ℝ), (phiGammaInverse c₁).2.1⟩ at hphi
  rw [phiGammaInverse_spec, phiGammaInverse_spec] at hphi
  exact (not_lt_of_ge h) hphi

/-- The inverse Gamma map is onto its open interval of arguments. -/
theorem phiGammaInverse_surjective :
    Function.Surjective (fun c : Set.Iio (0 : ℝ) => phiGammaInverse c) := by
  intro q
  let c : Set.Iio (0 : ℝ) := ⟨PhiGamma ⟨(q : ℝ), q.2.1⟩, phiGamma_neg q⟩
  have hq : phiGammaInverse c = q := by
    have hu := existsUnique_phiGamma_eq (c : ℝ) c.2
    exact (hu.unique (y₁ := q) rfl (phiGammaInverse_spec c)).symm
  exact ⟨c, hq⟩

/-- The inverse Gamma map is continuous because it is monotone and onto an interval. -/
theorem phiGammaInverse_continuous :
    Continuous (fun c : Set.Iio (0 : ℝ) => phiGammaInverse c) :=
  phiGammaInverse_monotone.continuous_of_denseRange phiGammaInverse_surjective.denseRange

end LISPowerLaw.Proofs.UpperExponent

end
