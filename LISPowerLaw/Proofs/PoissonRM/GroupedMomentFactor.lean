module

public import LISPowerLaw.Proofs.PoissonRM.GroupedMoments

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {N : Ω → Measure α} {P : Measure Ω} {μ : Measure α} [SigmaFinite μ]

/-- The transformed mixed moments of the blockwise count vectors factor into their marginal
moments, even when queries overlap inside a block. -/
theorem IsLaplacePRM.integral_mixed_exp_count_moment_blocks_eq_prod
    (hN : IsLaplacePRM N P μ) {m n : ℕ} (B : Fin m → Set α)
    (hB : ∀ i, MeasurableSet (B i)) (hdisj : Pairwise (Function.onFun Disjoint B))
    (hμB : ∀ i, μ (B i) < ∞) (C : Fin m → Fin n → Set α)
    (hC : ∀ i j, MeasurableSet (C i j)) (k : Fin m → Fin n → ℕ) :
    ∫ ω, ∏ i, ∏ j, (Real.exp (-((N ω (C i j ∩ B i)).toReal))) ^ k i j ∂P =
      ∏ i, ∫ ω, ∏ j, (Real.exp (-((N ω (C i j ∩ B i)).toReal))) ^ k i j ∂P := by
  classical
  rw [IsLaplacePRM.integral_mixed_exp_count_moment_blocks hN B hB hdisj hμB C hC k]
  apply Finset.prod_congr rfl
  intro i hi
  let B₁ : Fin 1 → Set α := fun _ => B i
  let C₁ : Fin 1 → Fin n → Set α := fun _ j => C i j
  let k₁ : Fin 1 → Fin n → ℕ := fun _ j => k i j
  have hB₁ : ∀ a, MeasurableSet (B₁ a) := by
    intro a
    exact hB i
  have hdisj₁ : Pairwise (Function.onFun Disjoint B₁) := by
    intro a b hab
    have : a = b := Subsingleton.elim _ _
    exact (hab this).elim
  have hμB₁ : ∀ a, μ (B₁ a) < ∞ := by
    intro a
    exact hμB i
  have hC₁ : ∀ a j, MeasurableSet (C₁ a j) := by
    intro a j
    exact hC i j
  have hrow := IsLaplacePRM.integral_mixed_exp_count_moment_blocks hN
    B₁ hB₁ hdisj₁ hμB₁ C₁ hC₁ k₁
  simpa [B₁, C₁, k₁] using hrow.symm

end LISPowerLaw.Proofs.PoissonRM

end
