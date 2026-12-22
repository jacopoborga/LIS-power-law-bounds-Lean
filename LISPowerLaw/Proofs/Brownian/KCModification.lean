module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import LISPowerLaw.Proofs.Brownian.KCBorelCantelli
public import LISPowerLaw.Proofs.Brownian.KCSeries
public import LISPowerLaw.Proofs.Brownian.KCMarkov

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace LISPowerLaw.Proofs.Brownian
/-- Summable fixed-radius error events imply almost-sure convergence of real-valued sequences. -/
theorem ae_tendsto_of_summable_distance_tails {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hfinite : ∀ m : ℕ,
      (∑' n, P {ω | (1 / (m + 1 : ℝ)) ≤ dist (f n ω) (g ω)}) ≠ ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)) := by
  have hae : ∀ᵐ ω ∂P, ∀ m : ℕ,
      ∀ᶠ n in atTop, ω ∉ {ω | (1 / (m + 1 : ℝ)) ≤ dist (f n ω) (g ω)} := by
    rw [ae_all_iff]
    intro m
    exact ae_eventually_not_mem_events P
      (fun n => {ω | (1 / (m + 1 : ℝ)) ≤ dist (f n ω) (g ω)}) (hfinite m)
  filter_upwards [hae] with ω hω
  rw [tendsto_iff_dist_tendsto_zero]
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [] with n
    have hnonneg : 0 ≤ dist (f n ω) (g ω) := dist_nonneg
    linarith
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (ε⁻¹)
    have hsmall : (1 / (m + 1 : ℝ)) < ε := by
      apply (div_lt_iff₀ (by positivity : 0 < (m + 1 : ℝ))).2
      have hmInv : 1 / ε < (m : ℝ) := by simpa using hm
      have hm' : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).1 hmInv
      nlinarith
    have hev : ∀ᶠ n in atTop, dist (f n ω) (g ω) < 1 / (m + 1 : ℝ) := by
      filter_upwards [hω m] with n hn
      exact lt_of_not_ge hn
    exact hev.mono fun n hn => lt_trans hn hsmall

/-- Polynomially decaying error probabilities with exponent greater than one imply K7 convergence. -/
theorem ae_tendsto_of_nat_add_rpow_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {q : ℝ} (hq : 1 < q)
    (C : ℕ → ℝ)
    (hbound : ∀ (m n : ℕ),
      P {ω | (1 / (m + 1 : ℝ)) ≤ dist (f n ω) (g ω)} ≤
        ENNReal.ofReal (C m / (n + 1 : ℝ) ^ q)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)) := by
  apply ae_tendsto_of_summable_distance_tails
  intro m
  refine ne_top_of_le_ne_top
    (ennreal_tsum_nat_add_rpow_ne_top (C := C m) (q := q) hq) ?_
  exact tsum_le_tsum (fun n => hbound m n)

/-- The Kolmogorov condition gives almost-sure convergence along any `O(1/n)` approximation. -/
theorem ae_tendsto_of_kolmogorov_approximation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {p q : ℝ} {M : ℝ≥0}
    (hX : IsKolmogorovProcess X P p q M) (hq : 1 < q)
    (d : ℕ → ℝ≥0) (t : ℝ≥0)
    (hindex : ∀ n, edist (d n) t ≤ ENNReal.ofReal (1 / (n + 1 : ℝ))) :
    ∀ᵐ ω ∂P, Tendsto (fun n => X (d n) ω) atTop (𝓝 (X t ω)) := by
  let C : ℕ → ℝ := fun m =>
    (M : ℝ) / (1 / (m + 1 : ℝ)) ^ p
  apply ae_tendsto_of_nat_add_rpow_tail_bound hq C
  intro m n
  let δ : ℝ≥0 := ⟨1 / (m + 1 : ℝ), by positivity⟩
  have hδ : 0 < δ := by
    have hδ' : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
    exact NNReal.coe_pos.mpr hδ'
  have hδr : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have hthreshold : (δ : ℝ) = 1 / (m + 1 : ℝ) := rfl
  have htail := real_increment_polynomial_tail_bound hX (d n) t n (hindex n) δ hδ
  have halg : (M : ℝ) * (1 / (n + 1 : ℝ)) ^ q / (δ : ℝ) ^ p =
      C m / (n + 1 : ℝ) ^ q := by
    dsimp [C]
    rw [hthreshold]
    rw [Real.div_rpow (by positivity : 0 ≤ (1 : ℝ))
      (by positivity : 0 ≤ (n + 1 : ℝ)) q,
      Real.div_rpow (by positivity : 0 ≤ (1 : ℝ))
      (by positivity : 0 ≤ (m + 1 : ℝ)) p]
    simp only [Real.one_rpow]
    field_simp
  rw [← hthreshold]
  rw [← halg]
  exact htail

/-- On every bounded horizon, a dyadic approximation sequence converges almost surely to `X t`. -/
theorem exists_dyadic_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {p q : ℝ} {M : ℝ≥0}
    (hX : IsKolmogorovProcess X P p q M) (hq : 1 < q) (N : ℕ)
    (t : Set.Icc (0 : ℝ≥0) N) :
    ∃ d : ℕ → dyadicHorizonGrid N,
      Tendsto (fun n => (d n : Set.Icc (0 : ℝ≥0) N)) atTop (𝓝 t) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => X (d n).1.1 ω) atTop (𝓝 (X t.1 ω)) := by
  obtain ⟨d, hrate, hconv⟩ := exists_dyadicHorizonGrid_seq_tendsto N t
  have hindex := dyadicHorizonGrid_seq_edist_bound hrate
  have ha := ae_tendsto_of_kolmogorov_approximation hX hq
    (fun n => (d n).1.1) t.1 hindex
  exact ⟨d, hconv, ha⟩

/-- A continuous path that agrees with the process on the dyadic horizon agrees
almost surely with it at every point of that horizon. -/
theorem ae_eq_of_continuous_dyadic_extension {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {p q : ℝ} {M : ℝ≥0}
    (hX : IsKolmogorovProcess X P p q M) (hq : 1 < q) (N : ℕ)
    {G : Set Ω} (hG : ∀ᵐ ω ∂P, ω ∈ G)
    (Y : ℝ≥0 → Ω → ℝ)
    (hYcont : ∀ ω, Continuous fun t => Y t ω)
    (hYgrid : ∀ ω ∈ G, ∀ x : dyadicHorizonGrid N,
      Y x.1.1 ω = X x.1.1 ω)
    (t : Set.Icc (0 : ℝ≥0) N) :
    Y t.1 =ᵐ[P] X t.1 := by
  obtain ⟨d, hconv, ha⟩ := exists_dyadic_ae_tendsto hX hq N t
  have hcoord : Tendsto (fun n => (d n).1.1) atTop (𝓝 t.1) :=
    continuous_subtypeVal.continuousAt.tendsto.comp hconv
  filter_upwards [hG, ha] with ω hω hωX
  have hYseq : Tendsto (fun n => Y (d n).1.1 ω) atTop (𝓝 (Y t.1 ω)) :=
    (hYcont ω).continuousAt.tendsto.comp hcoord
  have hseqEq : ∀ n, X (d n).1.1 ω = Y (d n).1.1 ω := by
    intro n
    exact (hYgrid ω hω (d n)).symm
  have hXseq : Tendsto (fun n => X (d n).1.1 ω) atTop (𝓝 (Y t.1 ω)) := by
    apply hYseq.congr'
    filter_upwards [] with n
    exact (hseqEq n).symm
  exact tendsto_nhds_unique hXseq hωX

end LISPowerLaw.Proofs.Brownian

end
