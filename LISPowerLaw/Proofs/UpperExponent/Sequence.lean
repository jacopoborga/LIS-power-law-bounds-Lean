module

public import Mathlib
public import LISPowerLaw.Frozen.D40_kappaStar
public import LISPowerLaw.Frozen.D42_expNeg
public import LISPowerLaw.Frozen.D43_lambdaUpper
public import LISPowerLaw.Frozen.S44_lambdaUpper_inner_bddAbove
public import LISPowerLaw.Proofs.Exponents.Positive

@[expose] public section

namespace LISPowerLaw.Proofs.UpperExponent

open LISPowerLaw
open Filter Topology

/-- A maximizing sequence for the nested supremum defining `lambdaUpper`. -/
theorem exists_maximizingSequence (p : Set.Ioo (0 : ℝ) 1) :
    ∃ β : ℕ → Set.Ioo (0 : ℝ) (Real.log 2),
    ∃ δ : ℕ → Set.Ioi (0 : ℝ),
      Tendsto (fun n => min ((β n : ℝ) * δ n)
        (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ n + kappaStar p γ (expNeg (β n))))
        atTop (𝓝 (lambdaUpper p)) := by
  let objective (β : Set.Ioo (0 : ℝ) (Real.log 2)) (δ : Set.Ioi (0 : ℝ)) :=
    min ((β : ℝ) * δ) (⨆ γ : Set.Iio (0 : ℝ),
      (γ : ℝ) * δ + kappaStar p γ (expNeg β))
  let outer (β : Set.Ioo (0 : ℝ) (Real.log 2)) := ⨆ δ : Set.Ioi (0 : ℝ), objective β δ
  let beta0 : Set.Ioo (0 : ℝ) (Real.log 2) := ⟨Real.log 2 / 2, by
    have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    constructor <;> linarith⟩
  let delta0 : Set.Ioi (0 : ℝ) := ⟨1, by norm_num⟩
  have hchoose (n : ℕ) : ∃ β δ, lambdaUpper p - 1 / (n + 1 : ℝ) < objective β δ := by
    have hpos : 0 < (1 / (n + 1 : ℝ)) := by positivity
    have hsup : lambdaUpper p - 1 / (n + 1 : ℝ) < ⨆ β, outer β := by
      rw [lambdaUpper]
      linarith
    obtain ⟨v, ⟨β, rfl⟩, hv⟩ := exists_lt_of_lt_csSup
      (s := Set.range outer) ⟨outer beta0, ⟨beta0, rfl⟩⟩ (by
      simpa only [iSup] using hsup)
    obtain ⟨w, ⟨δ, rfl⟩, hw⟩ := exists_lt_of_lt_csSup
      (s := Set.range (objective β)) ⟨objective β delta0, ⟨delta0, rfl⟩⟩ hv
    exact ⟨β, δ, hw⟩
  let βn : ℕ → Set.Ioo (0 : ℝ) (Real.log 2) := fun n => Classical.choose (hchoose n)
  let δn : ℕ → Set.Ioi (0 : ℝ) := fun n => Classical.choose (Classical.choose_spec (hchoose n))
  have hlower (n : ℕ) : lambdaUpper p - 1 / (n + 1 : ℝ) < objective (βn n) (δn n) :=
    Classical.choose_spec (Classical.choose_spec (hchoose n))
  have hupper (n : ℕ) : objective (βn n) (δn n) ≤ lambdaUpper p := by
    dsimp [objective]
    rw [lambdaUpper]
    exact (le_ciSup (lambdaUpper_outer_bddAbove p (βn n)) (δn n)).trans
      (le_ciSup (lambdaUpper_bddAbove p) (βn n))
  refine ⟨βn, δn, ?_⟩
  change Tendsto (fun n => objective (βn n) (δn n)) atTop (𝓝 (lambdaUpper p))
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    have hrecip : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hev := (tendsto_order.1 hrecip).2 (lambdaUpper p - a) (by linarith)
    filter_upwards [hev] with n hn
    exact lt_trans (by linarith) (hlower n)
  · intro b hb
    filter_upwards with n
    exact lt_of_le_of_lt (hupper n) hb

/-- Positive attainment value keeps the δ coordinates of a maximizing sequence away from zero. -/
theorem eventually_delta_lower_bound (p : Set.Ioo (0 : ℝ) 1)
    (β : ℕ → Set.Ioo (0 : ℝ) (Real.log 2)) (δ : ℕ → Set.Ioi (0 : ℝ))
    (hlim : Tendsto (fun n => min ((β n : ℝ) * δ n)
      (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ n + kappaStar p γ (expNeg (β n))))
      atTop (𝓝 (lambdaUpper p))) :
    ∀ᶠ n : ℕ in atTop, lambdaUpper p / (2 * Real.log 2) < δ n := by
  have hpos : 0 < lambdaUpper p := LISPowerLaw.Proofs.Exponents.lambdaUpper_pos p
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hhalf : lambdaUpper p / 2 < lambdaUpper p := by linarith
  have hnear : ∀ᶠ n : ℕ in atTop,
      lambdaUpper p / 2 < min ((β n : ℝ) * δ n)
        (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ n + kappaStar p γ (expNeg (β n))) :=
    (tendsto_order.1 hlim).1 (lambdaUpper p / 2) hhalf
  filter_upwards [hnear] with n hn
  have hmin : min ((β n : ℝ) * δ n)
      (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ n + kappaStar p γ (expNeg (β n))) ≤
      (β n : ℝ) * δ n := min_le_left _ _
  have hprod : (β n : ℝ) * δ n < Real.log 2 * δ n :=
    mul_lt_mul_of_pos_right (β n).2.2 (δ n).2
  have hscale : lambdaUpper p < 2 * (Real.log 2 * δ n) := by
    linarith [hn, hmin, hprod]
  rw [div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hlog)]
  nlinarith [hscale]

end LISPowerLaw.Proofs.UpperExponent

end
