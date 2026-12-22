module

public import Mathlib
public import LISPowerLaw.Frozen.D40_kappaStar
public import LISPowerLaw.Frozen.S41_kappaStar_spec
public import LISPowerLaw.Proofs.KappaStar.Gamma

@[expose] public section

namespace LISPowerLaw.Proofs.UpperExponent

open LISPowerLaw

/-- A strict level bound for the defining Gamma equation bounds the positive root. -/
theorem kappaStar_lt_of_level_bound (p : Set.Ioo (0 : ℝ) 1) (γ : Set.Iio (0 : ℝ))
    (r : Set.Ioo (1 / 2 : ℝ) 1) (η : Set.Ioo (0 : ℝ) (1 / 2 : ℝ))
    (hlevel : PhiGamma ⟨-(η : ℝ), neg_lt_neg η.2.2⟩ <
      2 * (1 - (p : ℝ)) * (1 - Real.exp γ) * Real.sqrt (2 / Real.pi) *
        ((r : ℝ)⁻¹ - 2) / Real.sqrt ((r : ℝ)⁻¹ - 1)) :
    kappaStar p γ r < η := by
  obtain ⟨hk, heq⟩ := kappaStar_spec p γ r
  by_contra hnot
  have hηκ : (η : ℝ) ≤ kappaStar p γ r := le_of_not_gt hnot
  let qκ : Set.Ioo (-(1 / 2 : ℝ)) 0 :=
    ⟨-kappaStar p γ r, by constructor <;> linarith [hk.1, hk.2]⟩
  let qη : Set.Ioo (-(1 / 2 : ℝ)) 0 :=
    ⟨-(η : ℝ), by constructor <;> linarith [η.2.1, η.2.2]⟩
  have hq : (qκ : ℝ) ≤ qη := by dsimp [qκ, qη]; linarith
  have hphi : PhiGamma ⟨(qκ : ℝ), qκ.2.1⟩ ≤ PhiGamma ⟨(qη : ℝ), qη.2.1⟩ := by
    exact phiGamma_strictMono.monotone hq
  have heq' : PhiGamma ⟨(qκ : ℝ), qκ.2.1⟩ =
      2 * (1 - (p : ℝ)) * (1 - Real.exp γ) * Real.sqrt (2 / Real.pi) *
        ((r : ℝ)⁻¹ - 2) / Real.sqrt ((r : ℝ)⁻¹ - 1) := by
    have hsub : (⟨(qκ : ℝ), qκ.2.1⟩ : Set.Ioi (-(1 / 2 : ℝ))) =
        ⟨-kappaStar p γ r, neg_lt_neg hk.2⟩ := by
      apply Subtype.ext
      rfl
    rw [hsub]
    linarith [heq]
  have hηeq : PhiGamma ⟨(qη : ℝ), qη.2.1⟩ =
      PhiGamma ⟨-(η : ℝ), neg_lt_neg η.2.2⟩ := by
    congr 1
  rw [hηeq] at hphi
  linarith

end LISPowerLaw.Proofs.UpperExponent

end
