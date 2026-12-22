module

public import Mathlib

/-!
Renewal proof route via the Choquet–Deny maximum principle.
1. Derive positive mean and local finiteness by the non-lattice and Laplace bounds.
2. Bound the mass of translated intervals uniformly by first crossing.
3. Sum the convolution powers and isolate the initial atom in the renewal equation.
4. Integrate the cumulative renewal function over a sliding interval of length d.
5. Use the interval bound to obtain Lipschitz control and compactness of translates.
6. Pass the renewal equation to centered limits by domination by the increment.
7. Prove bounded harmonic differences constant by the maximum principle and density.
8. Deduce linearity and use the initial atom to determine the slope d / m.
9. Squeeze interval masses between translated averages to obtain Blackwell's limit.
10. Approximate antitone tests by interval steps and bound the residual tails.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace LISPowerLaw.Proofs.Renewal

/-- The `n`th partial sum of a sequence of real increments. -/
def renewalSum {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, X i ω

/-- Pointwise unfolding rule for a renewal partial sum. -/
theorem renewalSum_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    renewalSum X n ω = ∑ i ∈ Finset.range n, X i ω := rfl

theorem measurable_renewalSum {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (_hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable (renewalSum X n) := by
  classical
  unfold renewalSum
  fun_prop

theorem ae_nonneg_renewalSum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (hnonneg : ∀ i, 0 ≤ᵐ[P] X i) (n : ℕ) :
    0 ≤ᵐ[P] renewalSum X n := by
  classical
  unfold renewalSum
  have hω : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range n, 0 ≤ X i ω :=
    (eventually_all_finset (Finset.range n)).2 fun i hi => hnonneg i
  filter_upwards [hω] with ω hω
  exact Finset.sum_nonneg fun i hi => hω i hi
/-- Under the non-lattice hypothesis, a nonnegative integrable increment has positive mean. -/
theorem integral_pos_of_nonlattice {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (_hX : Measurable X)
    (hnonneg : 0 ≤ᵐ[P] X) (hXint : Integrable X P)
    (hnonlattice : ∀ r : ℝ, 0 < r → P {ω | ∀ n : ℤ, X ω ≠ n * r} ≠ 0) :
    0 < ∫ ω, X ω ∂P := by
  apply (integral_pos_iff_support_of_nonneg_ae hnonneg hXint).2
  have hsupport : P (Function.support X) ≠ 0 := by
    intro hzero
    have hsub : {ω | ∀ n : ℤ, X ω ≠ n * (1 : ℝ)} ⊆ Function.support X := by
      intro ω hω
      change X ω ≠ 0
      intro hx
      exact hω 0 (by simp [hx])
    have hm : P {ω | ∀ n : ℤ, X ω ≠ n * (1 : ℝ)} ≤ P (Function.support X) :=
      measure_mono hsub
    rw [hzero] at hm
    have hmeasure : P {ω | ∀ n : ℤ, X ω ≠ n * (1 : ℝ)} = 0 := le_antisymm hm bot_le
    exact (hnonlattice 1 zero_lt_one) hmeasure
  exact (pos_iff_ne_zero).2 hsupport
end LISPowerLaw.Proofs.Renewal

end
