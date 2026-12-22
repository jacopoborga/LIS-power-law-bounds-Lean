module

public import Mathlib
public import LISPowerLaw.Proofs.P2Mirror.Defs

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.Lemma25

open LISPowerLaw.Proofs.P2Mirror

/-- A measure is sigma-finite when it has an integrable, measurable, everywhere
positive density. The level sets where the density exceeds `1/(n+1)` give a
countable finite-measure cover. -/
theorem sigmaFinite_of_integrable_pos
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hfmeas : Measurable f) (hf : Integrable f μ)
    (hfpos : ∀ x, 0 < f x) : SigmaFinite μ := by
  let A : ℕ → Set α := fun n => {x | ((n + 1 : ℝ)⁻¹) ≤ f x}
  have hc (n : ℕ) : 0 < (n + 1 : ℝ)⁻¹ := by positivity
  have hfiniteIntegral : ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ∞ := by
    have hfnonneg : ∀ x, 0 ≤ f x := fun x => (hfpos x).le
    rw [← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall hfnonneg)]
    exact ENNReal.ofReal_lt_top
  have hAmeas (n : ℕ) : MeasurableSet (A n) := by
    dsimp [A]
    exact measurableSet_le measurable_const hfmeas
  have hAfinite (n : ℕ) : μ (A n) < ∞ := by
    have hpoint : ∀ x, ENNReal.ofReal ((n + 1 : ℝ)⁻¹) *
        (A n).indicator (fun _ => (1 : ℝ≥0∞)) x ≤ ENNReal.ofReal (f x) := by
      intro x
      by_cases hx : x ∈ A n
      · rw [Set.indicator_of_mem hx]
        have hle : (n + 1 : ℝ)⁻¹ ≤ f x := hx
        simpa only [mul_one] using ENNReal.ofReal_le_ofReal hle
      · rw [Set.indicator_of_notMem hx, mul_zero]
        exact zero_le
    have hbound : ENNReal.ofReal ((n + 1 : ℝ)⁻¹) * μ (A n) ≤
        ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
      calc
        _ = ∫⁻ x, ENNReal.ofReal ((n + 1 : ℝ)⁻¹) *
            (A n).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
          rw [lintegral_const_mul _ (measurable_const.indicator (hAmeas n)),
            lintegral_indicator_const (hAmeas n)]
          simp
        _ ≤ _ := lintegral_mono hpoint
    have hAne : μ (A n) ≠ ∞ := by
      by_contra htop
      have hcn : ENNReal.ofReal ((n + 1 : ℝ)⁻¹) ≠ 0 :=
        ENNReal.ofReal_ne_zero_iff.mpr (hc n)
      have htople : ∞ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
        calc
          ∞ = ENNReal.ofReal ((n + 1 : ℝ)⁻¹) * μ (A n) := by simp [htop, hcn]
          _ ≤ _ := hbound
      exact (not_lt_of_ge htople) hfiniteIntegral
    exact lt_top_iff_ne_top.mpr hAne
  have hcount : (Set.range A).Countable := Set.countable_range A
  have hcover : ⋃₀ Set.range A = Set.univ := by
    ext x
    simp only [Set.mem_sUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (f x)⁻¹
    refine ⟨A n, ⟨n, rfl⟩, ?_⟩
    dsimp [A]
    have hnplus : (f x)⁻¹ < (n + 1 : ℝ) := by linarith
    have hinv : (n + 1 : ℝ)⁻¹ < f x := by
      have h := (inv_lt_inv₀ (by positivity : 0 < (n + 1 : ℝ))
        (inv_pos.mpr (hfpos x))).2 hnplus
      simpa using h
    exact hinv.le
  exact MeasureTheory.Measure.sigmaFinite_of_countable hcount
    (by
      intro s hs
      rcases hs with ⟨n, rfl⟩
      exact hAfinite n)
    hcover

/-- The Lévy measure in `IsSubordinatorLM` is sigma-finite, even though the
predicate does not package a sigma-finiteness typeclass assumption. -/
theorem sigmaFinite_levyMeasure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) : SigmaFinite ν := by
  have hdef : Integrable
      (fun z : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(z : ℝ))) ν := by
    simpa only [neg_one_mul] using (hη.2.2.2.2 1 1 (by norm_num)).2.1
  apply sigmaFinite_of_integrable_pos
    (measurable_const.sub (Real.continuous_exp.measurable.comp
      (measurable_neg.comp measurable_subtypeVal))) hdef
  intro z
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr z.2))

end LISPowerLaw.Proofs.Lemma25

end
