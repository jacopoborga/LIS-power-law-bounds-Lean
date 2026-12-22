module

public import LISPowerLaw.Proofs.TwoTagBranching.T155BranchingSubset

/-! Fixed-cutoff product bounds for the two independent T128 children. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TwoTagBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- Independent coordinates have the product of their stated marginal laws. -/
theorem t155_map_pair_eq_prod_of_hasLaw_of_indep
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → α) (Y : Ω → β) (μ : Measure α) (ν : Measure β)
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (hInd : IndepFun X Y P)
    (hXm : AEMeasurable X P) (hYm : AEMeasurable Y P) :
    P.map (fun ω => (X ω, Y ω)) = μ.prod ν := by
  rw [hInd.map_prod_eq_prod_map_map hXm hYm, hX.map_eq, hY.map_eq]

/-- The product of the two rescaled one-child powers factors into the common cutoff power and
the inverse product of the child lengths. -/
theorem rpow_two_child_ratios_factor
    (ε F₁ F₂ β : ℝ) (hε : 0 < ε) (hF₁ : 0 < F₁) (hF₂ : 0 < F₂) :
    (ε / F₁) ^ β * (ε / F₂) ^ β = ε ^ (2 * β) * (F₁ * F₂) ^ (-β) := by
  rw [Real.rpow_def_of_pos (div_pos hε hF₁),
    Real.rpow_def_of_pos (div_pos hε hF₂),
    Real.rpow_def_of_pos hε, Real.rpow_def_of_pos (mul_pos hF₁ hF₂)]
  rw [Real.log_div hε.ne' hF₁.ne', Real.log_div hε.ne' hF₂.ne',
    Real.log_mul hF₁.ne' hF₂.ne']
  calc
    _ = Real.exp (((Real.log ε - Real.log F₁) * β) +
        ((Real.log ε - Real.log F₂) * β)) := (Real.exp_add _ _).symm
    _ = Real.exp (Real.log ε * (2 * β) +
        (Real.log F₁ + Real.log F₂) * -β) := by
      congr 1
      ring
    _ = Real.exp (Real.log ε * (2 * β)) *
        Real.exp ((Real.log F₁ + Real.log F₂) * -β) := Real.exp_add _ _

/-- If T153 bounds each of two independent child survival events at fixed cutoffs, their
product-law joint event has the product bound. -/
theorem t155_product_child_survival_bound
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set α) (B : Set β) (a b : ℝ)
    (_hA : MeasurableSet A) (_hB : MeasurableSet B)
    (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hμ : μ A ≤ ENNReal.ofReal a) (hν : ν B ≤ ENNReal.ofReal b) :
    (μ.prod ν) (A ×ˢ B) ≤ ENNReal.ofReal (a * b) := by
  rw [Measure.prod_prod A B]
  calc
    μ A * ν B ≤ ENNReal.ofReal a * ENNReal.ofReal b :=
      mul_le_mul hμ hν (by simp) (by simp)
    _ = ENNReal.ofReal (a * b) := by rw [ENNReal.ofReal_mul ha]

/-- At fixed positive stopped lengths, the product of the two T153 child bounds has the
common-cutoff power and inverse-length factor used in the T155 compensation estimate. -/
theorem t155_two_child_scaled_survival_bound
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set α) (B : Set β) (ε F₁ F₂ lam : ℝ)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hε : 0 < ε) (hF₁ : 0 < F₁) (hF₂ : 0 < F₂)
    (hμ : μ A ≤ ENNReal.ofReal ((ε / F₁) ^ lam))
    (hν : ν B ≤ ENNReal.ofReal ((ε / F₂) ^ lam)) :
    (μ.prod ν) (A ×ˢ B) ≤
      ENNReal.ofReal (ε ^ (2 * lam) * (F₁ * F₂) ^ (-lam)) := by
  have hscaled := t155_product_child_survival_bound μ ν A B
    ((ε / F₁) ^ lam) ((ε / F₂) ^ lam) hA hB
    (Real.rpow_nonneg (div_nonneg hε.le hF₁.le) lam)
    (Real.rpow_nonneg (div_nonneg hε.le hF₂.le) lam) hμ hν
  rw [rpow_two_child_ratios_factor ε F₁ F₂ lam hε hF₁ hF₂] at hscaled
  exact hscaled

end LISPowerLaw.Proofs.TwoTagBranching

end
