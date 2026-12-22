module

public import LISPowerLaw.Proofs.PoissonRM.GroupedMomentFactor

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {N : Ω → Measure α} {P : Measure Ω} {μ : Measure α} [SigmaFinite μ]

/-- Measurability of the finite vector of exponentially transformed counts on finite-mass
queries. -/
theorem IsLaplacePRM.aemeasurable_exp_count_vector (hN : IsLaplacePRM N P μ)
    {n : ℕ} (C : Fin n → Set α) (hC : ∀ i, MeasurableSet (C i))
    (hμC : ∀ i, μ (C i) < ∞) :
    AEMeasurable (fun ω i => Real.exp (-((N ω (C i)).toReal))) P := by
  apply aemeasurable_pi_iff.mpr
  intro i
  have hcount := (IsLaplacePRM.hasLaw_count hN (hC i) (ne_of_lt (hμC i))).aemeasurable
  exact (Real.continuous_exp.measurable.comp
    (measurable_neg.comp ENNReal.measurable_toReal)).comp_aemeasurable hcount

/-- Every finite vector of exponentially transformed counts lies in the unit cube. -/
theorem IsLaplacePRM.exp_count_vector_mem_Icc (_hN : IsLaplacePRM N P μ)
    {n : ℕ} (C : Fin n → Set α) (ω : Ω) :
    (fun i => Real.exp (-((N ω (C i)).toReal))) ∈ Set.Icc 0 1 := by
  change (∀ i, 0 ≤ Real.exp (-((N ω (C i)).toReal))) ∧
    (∀ i, Real.exp (-((N ω (C i)).toReal)) ≤ 1)
  constructor
  · intro i
    exact Real.exp_nonneg _
  · intro i
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr ENNReal.toReal_nonneg

/-- The law of a finite transformed-count vector is supported on the unit cube. -/
theorem IsLaplacePRM.map_exp_count_vector_compl_Icc_eq_zero (hN : IsLaplacePRM N P μ)
    {n : ℕ} (C : Fin n → Set α) (hC : ∀ i, MeasurableSet (C i))
    (hμC : ∀ i, μ (C i) < ∞) :
    (P.map (fun ω i => Real.exp (-((N ω (C i)).toReal)))) (Set.Icc 0 1)ᶜ = 0 := by
  let Y : Ω → Fin n → ℝ := fun ω i => Real.exp (-((N ω (C i)).toReal))
  have hY := IsLaplacePRM.aemeasurable_exp_count_vector hN C hC hμC
  rw [Measure.map_apply_of_aemeasurable hY (MeasurableSet.compl measurableSet_Icc)]
  apply (measure_eq_zero_iff_ae_notMem).2
  filter_upwards with ω
  exact fun hω => hω (IsLaplacePRM.exp_count_vector_mem_Icc hN C ω)

/-- Measurability of the finite array of transformed counts on finite-mass blocks. -/
theorem IsLaplacePRM.aemeasurable_exp_count_array_blocks (hN : IsLaplacePRM N P μ)
    {m n : ℕ} (B : Fin m → Set α) (hB : ∀ i, MeasurableSet (B i))
    (hμB : ∀ i, μ (B i) < ∞) (C : Fin m → Fin n → Set α)
    (hC : ∀ i j, MeasurableSet (C i j)) :
    AEMeasurable (fun ω i j => Real.exp (-((N ω (C i j ∩ B i)).toReal))) P := by
  apply aemeasurable_pi_iff.mpr
  intro i
  exact IsLaplacePRM.aemeasurable_exp_count_vector hN
    (fun j => C i j ∩ B i) (fun j => (hC i j).inter (hB i))
    (fun j => (measure_mono Set.inter_subset_right).trans_lt (hμB i))

/-- The law of the finite transformed-count array on finite-mass blocks is supported on the
unit cube. -/
theorem IsLaplacePRM.map_exp_count_array_blocks_compl_Icc_eq_zero
    (hN : IsLaplacePRM N P μ) {m n : ℕ} (B : Fin m → Set α)
    (hB : ∀ i, MeasurableSet (B i)) (hμB : ∀ i, μ (B i) < ∞)
    (C : Fin m → Fin n → Set α) (hC : ∀ i j, MeasurableSet (C i j)) :
    (P.map (fun ω i j => Real.exp (-((N ω (C i j ∩ B i)).toReal)))) (Set.Icc 0 1)ᶜ = 0 := by
  let Y : Ω → Fin m → Fin n → ℝ := fun ω i j =>
    Real.exp (-((N ω (C i j ∩ B i)).toReal))
  have hY := IsLaplacePRM.aemeasurable_exp_count_array_blocks hN B hB hμB C hC
  rw [Measure.map_apply_of_aemeasurable hY (MeasurableSet.compl measurableSet_Icc)]
  apply (measure_eq_zero_iff_ae_notMem).2
  filter_upwards with ω
  intro hω
  have hbound : Y ω ∈ Set.Icc 0 1 := by
    change (∀ i j, 0 ≤ Y ω i j) ∧ (∀ i j, Y ω i j ≤ 1)
    constructor
    · intro i j
      exact Real.exp_nonneg _
    · intro i j
      change Real.exp (-((N ω (C i j ∩ B i)).toReal)) ≤ 1
      rw [Real.exp_le_one_iff]
      exact neg_nonpos.mpr ENNReal.toReal_nonneg
  exact hω hbound

end LISPowerLaw.Proofs.PoissonRM

end
