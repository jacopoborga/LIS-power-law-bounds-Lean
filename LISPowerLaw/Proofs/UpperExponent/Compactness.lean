module

public import Mathlib
public import LISPowerLaw.Frozen.D40_kappaStar
public import LISPowerLaw.Frozen.D42_expNeg
public import LISPowerLaw.Proofs.UpperExponent.Sequence
public import LISPowerLaw.Proofs.UpperExponent.SequenceBounds

@[expose] public section

namespace LISPowerLaw.Proofs.UpperExponent

open Filter Topology
/-- A bounded-δ maximizing sequence has a subsequence converging to interior parameters. -/
theorem exists_interior_subseq_of_bounded_delta (p : Set.Ioo (0 : ℝ) 1)
    (β : ℕ → Set.Ioo (0 : ℝ) (Real.log 2)) (δ : ℕ → Set.Ioi (0 : ℝ))
    (hlim : Tendsto (fun n => min ((β n : ℝ) * δ n)
      (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ n + kappaStar p γ (expNeg (β n))))
      atTop (𝓝 (lambdaUpper p)))
    (D : ℝ) (hδ : ∀ᶠ n : ℕ in atTop, (δ n : ℝ) ≤ D) :
    ∃ betaLimit : Set.Ioo (0 : ℝ) (Real.log 2),
    ∃ deltaLimit : Set.Ioi (0 : ℝ), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      Tendsto (fun n => (β (φ n) : ℝ)) atTop (𝓝 betaLimit) ∧
      Tendsto (fun n => (δ (φ n) : ℝ)) atTop (𝓝 deltaLimit) ∧
      Tendsto (fun n => min ((β (φ n) : ℝ) * δ (φ n))
        (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ (φ n) + kappaStar p γ (expNeg (β (φ n)))))
        atTop (𝓝 (lambdaUpper p)) := by
  have hpos : 0 < lambdaUpper p := LISPowerLaw.Proofs.Exponents.lambdaUpper_pos p
  have hdelta_lower := LISPowerLaw.Proofs.UpperExponent.eventually_delta_lower_bound p β δ hlim
  obtain ⟨a, ha, hbeta_lower⟩ :=
    LISPowerLaw.Proofs.UpperExponent.eventually_beta_lower_bound_positive p β δ hlim
  obtain ⟨margin, hmargin, hbeta_upper⟩ :=
    LISPowerLaw.Proofs.UpperExponent.eventually_beta_below_log2_margin p β δ hlim
  let b := Real.log 2 - margin
  let c := lambdaUpper p / (2 * Real.log 2)
  have hc : 0 < c := div_pos hpos (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  have hβlo : ∀ᶠ n : ℕ in atTop, a ≤ (β n : ℝ) := hbeta_lower
  have hβhi : ∀ᶠ n : ℕ in atTop, (β n : ℝ) ≤ b := hbeta_upper
  have hδlo : ∀ᶠ n : ℕ in atTop, c ≤ (δ n : ℝ) := hdelta_lower.mono fun n hn => hn.le
  have hδhi : ∀ᶠ n : ℕ in atTop, (δ n : ℝ) ≤ D := hδ
  let parameters : ℕ → ℝ × ℝ := fun n => ((β n : ℝ), (δ n : ℝ))
  let box : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc c D
  have hmem : ∀ᶠ n : ℕ in atTop, parameters n ∈ box := by
    filter_upwards [hβlo, hβhi, hδlo, hδhi] with n hβl hβu hδl hδu
    exact ⟨⟨hβl, hβu⟩, ⟨hδl, hδu⟩⟩
  have hcompact : IsCompact box := by
    dsimp [box]
    exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨z, hz, φ, hφ, hconv⟩ := hcompact.tendsto_subseq' hmem.frequently
  have hbeta_co : Tendsto (fun n => (β (φ n) : ℝ)) atTop (𝓝 z.1) := by
    have hfirst := (continuous_fst.continuousAt (x := z)).tendsto.comp hconv
    simpa [parameters, Function.comp_def] using hfirst
  have hdelta_co : Tendsto (fun n => (δ (φ n) : ℝ)) atTop (𝓝 z.2) := by
    have hsecond := (continuous_snd.continuousAt (x := z)).tendsto.comp hconv
    simpa [parameters, Function.comp_def] using hsecond
  have hb_lt : b < Real.log 2 := by dsimp [b]; linarith
  let betaLimit : Set.Ioo (0 : ℝ) (Real.log 2) :=
    ⟨z.1, lt_of_lt_of_le ha hz.1.1, lt_of_le_of_lt hz.1.2 hb_lt⟩
  let deltaLimit : Set.Ioi (0 : ℝ) := ⟨z.2, lt_of_lt_of_le hc hz.2.1⟩
  have hphi_top : Tendsto φ atTop atTop := hφ.tendsto_atTop
  refine ⟨betaLimit, deltaLimit, φ, hφ, ?_, ?_, ?_⟩
  · simpa [betaLimit] using hbeta_co
  · simpa [deltaLimit] using hdelta_co
  · exact hlim.comp hphi_top

/-- Every maximizing sequence has a subsequence converging to an interior parameter pair. -/
theorem exists_interior_subseq_of_maximizing (p : Set.Ioo (0 : ℝ) 1)
    (β : ℕ → Set.Ioo (0 : ℝ) (Real.log 2)) (δ : ℕ → Set.Ioi (0 : ℝ))
    (hlim : Tendsto (fun n => min ((β n : ℝ) * δ n)
      (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ n + kappaStar p γ (expNeg (β n))))
      atTop (𝓝 (lambdaUpper p))) :
    ∃ betaLimit : Set.Ioo (0 : ℝ) (Real.log 2),
    ∃ deltaLimit : Set.Ioi (0 : ℝ), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      Tendsto (fun n => (β (φ n) : ℝ)) atTop (𝓝 betaLimit) ∧
      Tendsto (fun n => (δ (φ n) : ℝ)) atTop (𝓝 deltaLimit) ∧
      Tendsto (fun n => min ((β (φ n) : ℝ) * δ (φ n))
        (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ (φ n) + kappaStar p γ (expNeg (β (φ n)))))
        atTop (𝓝 (lambdaUpper p)) := by
  obtain ⟨D, _, hδ⟩ := LISPowerLaw.Proofs.UpperExponent.eventually_delta_upper_bound p β δ hlim
  exact exists_interior_subseq_of_bounded_delta p β δ hlim D hδ

end LISPowerLaw.Proofs.UpperExponent

end
