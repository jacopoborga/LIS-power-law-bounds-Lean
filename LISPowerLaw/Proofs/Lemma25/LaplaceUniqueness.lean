module

public import LISPowerLaw.Proofs.PoissonRM.Moments

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.Lemma25

/-- Probability measures on the nonnegative half-line are determined by their
Laplace transforms. The proof maps `x` to `exp(-x)` and uses compact moment
uniqueness on `[0,1]`. -/
theorem measure_eq_of_laplace_eq
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμnonneg : μ {x : ℝ | x < 0} = 0)
    (hνnonneg : ν {x : ℝ | x < 0} = 0)
    (hLap : ∀ q : ℝ, 0 ≤ q →
      ∫ x, Real.exp (-q * x) ∂μ = ∫ x, Real.exp (-q * x) ∂ν) :
    μ = ν := by
  let Y : ℝ → ℝ := fun x => Real.exp (-x)
  have hYmeas : Measurable Y := by
    dsimp [Y]
    exact Real.continuous_exp.measurable.comp measurable_neg
  have hYemb : MeasurableEmbedding Y :=
    Real.isOpenEmbedding_exp.measurableEmbedding.comp measurableEmbedding_neg
  have hμae : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [ae_iff]
    have hsets : {x : ℝ | ¬ 0 ≤ x} = {x | x < 0} := by
      ext x
      simp
    rw [hsets]
    exact hμnonneg
  have hνae : ∀ᵐ x ∂ν, 0 ≤ x := by
    rw [ae_iff]
    have hsets : {x : ℝ | ¬ 0 ≤ x} = {x | x < 0} := by
      ext x
      simp
    rw [hsets]
    exact hνnonneg
  have hμsupport : (μ.map Y) (Set.Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply hYmeas (MeasurableSet.compl measurableSet_Icc)]
    apply (measure_eq_zero_iff_ae_notMem).2
    filter_upwards [hμae] with x hx
    intro hmem
    have hYmem : Y x ∈ Set.Icc 0 1 := by
      constructor
      · exact (Real.exp_pos _).le
      · dsimp [Y]
        exact Real.exp_le_one_iff.mpr (by linarith)
    exact hmem hYmem
  have hνsupport : (ν.map Y) (Set.Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply hYmeas (MeasurableSet.compl measurableSet_Icc)]
    apply (measure_eq_zero_iff_ae_notMem).2
    filter_upwards [hνae] with x hx
    intro hmem
    have hYmem : Y x ∈ Set.Icc 0 1 := by
      constructor
      · exact (Real.exp_pos _).le
      · dsimp [Y]
        exact Real.exp_le_one_iff.mpr (by linarith)
    exact hmem hYmem
  have hmoment : ∀ k : ℕ,
      ∫ y, y ^ k ∂μ.map Y = ∫ y, y ^ k ∂ν.map Y := by
    intro k
    have hpow : Measurable (fun y : ℝ => y ^ k) := by fun_prop
    have hμpow : Integrable (fun y : ℝ => y ^ k) (μ.map Y) :=
      LISPowerLaw.Proofs.PoissonRM.integrable_pow_of_compl_null hμsupport k
    have hνpow : Integrable (fun y : ℝ => y ^ k) (ν.map Y) :=
      LISPowerLaw.Proofs.PoissonRM.integrable_pow_of_compl_null hνsupport k
    calc
      _ = ∫ x, (Y x) ^ k ∂μ :=
        integral_map hYmeas.aemeasurable hμpow.aestronglyMeasurable
      _ = ∫ x, Real.exp (-((k : ℝ) * x)) ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        simp [Y, ← Real.exp_natCast_mul]
      _ = ∫ x, Real.exp (-((k : ℝ) * x)) ∂ν := by
        simpa only [neg_mul] using hLap (k : ℝ) (Nat.cast_nonneg k)
      _ = ∫ x, (Y x) ^ k ∂ν := by
        symm
        apply integral_congr_ae
        filter_upwards with x
        simp [Y, ← Real.exp_natCast_mul]
      _ = _ := (integral_map hYmeas.aemeasurable hνpow.aestronglyMeasurable).symm
  have hmap : μ.map Y = ν.map Y :=
    LISPowerLaw.Proofs.PoissonRM.measure_eq_of_moments_eq hμsupport hνsupport hmoment
  exact hYemb.map_injective hmap

end LISPowerLaw.Proofs.Lemma25

end
