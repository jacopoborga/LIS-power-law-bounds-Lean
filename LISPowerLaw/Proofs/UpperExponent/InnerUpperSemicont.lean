module

public import Mathlib
public import LISPowerLaw.Frozen.D40_kappaStar
public import LISPowerLaw.Frozen.D42_expNeg
public import LISPowerLaw.Frozen.S44_lambdaUpper_inner_bddAbove
public import LISPowerLaw.Proofs.Exponents.Positive
public import LISPowerLaw.Proofs.UpperExponent.Compactness
public import LISPowerLaw.Proofs.UpperExponent.GammaBoundary
public import LISPowerLaw.Proofs.UpperExponent.KappaContinuity

@[expose] public section

namespace LISPowerLaw.Proofs.UpperExponent

open Filter LISPowerLaw Topology

/-- Joint continuity gives convergence of the implicit root along convergent parameters. -/
theorem tendsto_kappaStar_gamma_beta (p : Set.Ioo (0 : ℝ) 1)
    (γ : ℕ → Set.Iio (0 : ℝ)) (β : ℕ → Set.Ioo (0 : ℝ) (Real.log 2))
    (γ₀ : Set.Iio (0 : ℝ)) (β₀ : Set.Ioo (0 : ℝ) (Real.log 2))
    (hγ : Tendsto γ atTop (𝓝 γ₀)) (hβ : Tendsto β atTop (𝓝 β₀)) :
    Tendsto (fun n => kappaStar p (γ n) (expNeg (β n))) atTop
      (𝓝 (kappaStar p γ₀ (expNeg β₀))) := by
  let f := fun z : Set.Iio (0 : ℝ) × Set.Ioo (0 : ℝ) (Real.log 2) =>
    kappaStar p z.1 (expNeg z.2)
  have hf : Tendsto f (𝓝 (γ₀, β₀)) (𝓝 (f (γ₀, β₀))) :=
    (continuous_kappaStar_gamma_beta p).continuousAt.tendsto
  have hpair := hγ.prodMk_nhds hβ
  change Tendsto (fun n => f (γ n, β n)) atTop (𝓝 (f (γ₀, β₀)))
  exact hf.comp hpair

/-- Along an interior maximizing sequence, the inner supremum at the limit is at least λ*. -/
theorem lambdaUpper_le_inner_at_limit (p : Set.Ioo (0 : ℝ) 1)
    (β : ℕ → Set.Ioo (0 : ℝ) (Real.log 2)) (δ : ℕ → Set.Ioi (0 : ℝ))
    (betaLimit : Set.Ioo (0 : ℝ) (Real.log 2)) (deltaLimit : Set.Ioi (0 : ℝ))
    (hβ : Tendsto (fun n => (β n : ℝ)) atTop (𝓝 betaLimit))
    (hδ : Tendsto (fun n => (δ n : ℝ)) atTop (𝓝 deltaLimit))
    (hobj : Tendsto (fun n => min ((β n : ℝ) * δ n)
      (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ n + kappaStar p γ (expNeg (β n))))
      atTop (𝓝 (lambdaUpper p))) :
    lambdaUpper p ≤
      (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * deltaLimit +
        kappaStar p γ (expNeg betaLimit)) := by
  let inner (n : ℕ) := ⨆ γ : Set.Iio (0 : ℝ),
    (γ : ℝ) * δ n + kappaStar p γ (expNeg (β n))
  let term (n : ℕ) (γ : Set.Iio (0 : ℝ)) :=
    (γ : ℝ) * δ n + kappaStar p γ (expNeg (β n))
  have hchoose (n : ℕ) : ∃ γ : Set.Iio (0 : ℝ),
      inner n - 1 / (n + 1 : ℝ) < term n γ := by
    have hpos : 0 < (1 / (n + 1 : ℝ)) := by positivity
    have hsup : inner n - 1 / (n + 1 : ℝ) < ⨆ γ : Set.Iio (0 : ℝ), term n γ := by
      simpa only [inner, term] using (sub_lt_self (inner n) hpos)
    exact exists_lt_of_lt_ciSup hsup
  let γn : ℕ → Set.Iio (0 : ℝ) := fun n => Classical.choose (hchoose n)
  have happrox (n : ℕ) : inner n - 1 / (n + 1 : ℝ) < term n (γn n) :=
    Classical.choose_spec (hchoose n)
  have hlampos : 0 < lambdaUpper p := LISPowerLaw.Proofs.Exponents.lambdaUpper_pos p
  have hobjnear : ∀ᶠ n : ℕ in atTop,
      lambdaUpper p / 2 < min ((β n : ℝ) * δ n) (inner n) := by
    have h := (tendsto_order.1 hobj).1 (lambdaUpper p / 2) (by linarith)
    simpa [inner] using h
  have heps : ∀ᶠ n : ℕ in atTop, 1 / (n + 1 : ℝ) < lambdaUpper p / 4 := by
    have htend : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact htend.eventually (Iio_mem_nhds (by linarith))
  have htermpos : ∀ᶠ n : ℕ in atTop, lambdaUpper p / 4 < term n (γn n) := by
    filter_upwards [hobjnear, heps] with n hn he
    have hinner : min ((β n : ℝ) * δ n) (inner n) ≤ inner n := min_le_right _ _
    have hinnerLower : lambdaUpper p / 2 < inner n := lt_of_lt_of_le hn hinner
    exact lt_trans (by linarith) (happrox n)
  have hb : 0 < (betaLimit : ℝ) / 2 := half_pos betaLimit.2.1
  have hd : 0 < (deltaLimit : ℝ) / 2 := half_pos deltaLimit.2
  have hβnear : ∀ᶠ n : ℕ in atTop, (betaLimit : ℝ) / 2 ≤ β n := by
    filter_upwards [(tendsto_order.1 hβ).1 ((betaLimit : ℝ) / 2) (by linarith)] with n hn
    exact le_of_lt hn
  have hδnear : ∀ᶠ n : ℕ in atTop, (deltaLimit : ℝ) / 2 ≤ δ n := by
    filter_upwards [(tendsto_order.1 hδ).1 ((deltaLimit : ℝ) / 2) (by linarith)] with n hn
    exact le_of_lt hn
  let η : Set.Ioo (0 : ℝ) (1 / 2 : ℝ) :=
    ⟨min (lambdaUpper p / 8) (1 / 4), by
      constructor
      · exact lt_min (by positivity) (by norm_num)
      · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have heta : (η : ℝ) < lambdaUpper p / 4 := by
    dsimp [η]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨margin, hmargin, huniform⟩ :=
    exists_uniform_kappa_bound_near_gamma_zero p ((betaLimit : ℝ) / 2) hb η
  have hγmem : ∀ᶠ n : ℕ in atTop,
      (γn n : ℝ) ∈ Set.Icc (-1 / (deltaLimit : ℝ)) (-margin) := by
    filter_upwards [htermpos, hβnear, hδnear] with n hterm hβn hδn
    have hγδlower : -1 / 2 < (γn n : ℝ) * δ n := by
      obtain ⟨_, hκlt⟩ := kappaStar_spec p (γn n) (expNeg (β n))
      have hval := hterm
      dsimp [term] at hval
      linarith
    have hγd : (γn n : ℝ) * δ n ≤ (γn n : ℝ) * ((deltaLimit : ℝ) / 2) :=
      mul_le_mul_of_nonpos_left hδn (γn n).2.le
    have hγlower : -1 / (deltaLimit : ℝ) ≤ (γn n : ℝ) := by
      have hscaled : -1 / 2 < (γn n : ℝ) * ((deltaLimit : ℝ) / 2) := by
        linarith [hγδlower, hγd]
      rw [div_le_iff₀ deltaLimit.2]
      nlinarith [hscaled]
    have hγupper : (γn n : ℝ) ≤ -margin := by
      by_contra hnot
      have hnear : -margin < (γn n : ℝ) := lt_of_not_ge hnot
      have hκ := huniform (β n) hβn (γn n) hnear
      have hγδ : (γn n : ℝ) * δ n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (γn n).2.le (δ n).2.le
      have hval : term n (γn n) < η := by
        dsimp [term]
        linarith
      exact (not_lt_of_ge (le_of_lt hterm)) (lt_trans hval heta)
    exact ⟨hγlower, hγupper⟩
  let gammaReal (n : ℕ) : ℝ := γn n
  have hcompact : IsCompact (Set.Icc (-1 / (deltaLimit : ℝ)) (-margin)) := isCompact_Icc
  obtain ⟨g, hg, φ, hφ, hgconv⟩ := hcompact.tendsto_subseq' (x := gammaReal)
    (hγmem.frequently)
  let gammaLimit : Set.Iio (0 : ℝ) := ⟨g, lt_of_le_of_lt hg.2 (by linarith)⟩
  have hgReal : Tendsto (fun n => gammaReal (φ n)) atTop (𝓝 g) := by
    simpa [gammaReal, Function.comp_def] using hgconv
  have hgamma : Tendsto (fun n => γn (φ n)) atTop (𝓝 gammaLimit) :=
    tendsto_subtype_rng.mpr hgReal
  have hbetaReal : Tendsto (fun n => (β (φ n) : ℝ)) atTop (𝓝 (betaLimit : ℝ)) :=
    hβ.comp hφ.tendsto_atTop
  have hbeta : Tendsto (fun n => β (φ n)) atTop (𝓝 betaLimit) :=
    tendsto_subtype_rng.mpr hbetaReal
  have hdelta : Tendsto (fun n => (δ (φ n) : ℝ)) atTop (𝓝 (deltaLimit : ℝ)) :=
    hδ.comp hφ.tendsto_atTop
  have hκ : Tendsto (fun n => kappaStar p (γn (φ n)) (expNeg (β (φ n)))) atTop
      (𝓝 (kappaStar p gammaLimit (expNeg betaLimit))) := by
    exact tendsto_kappaStar_gamma_beta p (fun n => γn (φ n)) (fun n => β (φ n))
      gammaLimit betaLimit hgamma hbeta
  have htermLimit : Tendsto (fun n => term (φ n) (γn (φ n))) atTop
      (𝓝 ((gammaLimit : ℝ) * deltaLimit + kappaStar p gammaLimit (expNeg betaLimit))) := by
    have hprod := (show Tendsto (fun n => (γn (φ n) : ℝ)) atTop (𝓝 g) from hgReal).mul hdelta
    convert hprod.add hκ using 1
  have hobjSeq := hobj.comp hφ.tendsto_atTop
  have hepsSeq : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) := by
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hlowerSeq : Tendsto (fun n =>
      min ((β (φ n) : ℝ) * δ (φ n)) (inner (φ n)) - 1 / (φ n + 1 : ℝ))
      atTop (𝓝 (lambdaUpper p)) := by
    simpa using hobjSeq.sub hepsSeq
  have htermBound : ∀ n, min ((β (φ n) : ℝ) * δ (φ n)) (inner (φ n)) -
      1 / (φ n + 1 : ℝ) ≤ term (φ n) (γn (φ n)) := by
    intro n
    have hmin : min ((β (φ n) : ℝ) * δ (φ n)) (inner (φ n)) ≤ inner (φ n) := min_le_right _ _
    linarith [happrox (φ n)]
  have hlevel := le_of_tendsto_of_tendsto hlowerSeq htermLimit (Filter.Eventually.of_forall htermBound)
  have hinnerAtLimit := le_ciSup (lambdaUpper_inner_bddAbove p betaLimit deltaLimit) gammaLimit
  exact hlevel.trans hinnerAtLimit

end LISPowerLaw.Proofs.UpperExponent

end
