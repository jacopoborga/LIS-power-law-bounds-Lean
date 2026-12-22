module

public import LISPowerLaw.Proofs.Renewal.Basic
public import LISPowerLaw.Proofs.Renewal.LocalFiniteness
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace LISPowerLaw.Proofs.Renewal

/-- The renewal measure is the countable sum of the laws of the partial sums. -/
noncomputable def renewalMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) : Measure ℝ :=
  Measure.sum (fun n : ℕ => P.map (renewalSum X n))

/-- Measurable-set masses of the renewal measure are the corresponding renewal series. -/
theorem renewalMeasure_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (A : Set ℝ) (hA : MeasurableSet A) :
    renewalMeasure P X A =
      ∑' n : ℕ, P {ω | renewalSum X n ω ∈ A} := by
  rw [renewalMeasure, Measure.sum_apply _ hA]
  apply tsum_congr
  intro n
  rw [Measure.map_apply_of_aemeasurable
    (measurable_renewalSum X hX n).aemeasurable hA]
  rfl

/-- The renewal measure is finite on every half-line bounded above. -/
theorem renewalMeasure_Iic_lt_top {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hnonneg : ∀ i, 0 ≤ᵐ[P] X i)
    (hnonlattice : ∀ r : ℝ, 0 < r →
      P {ω | ∀ k : ℤ, X 0 ω ≠ k * r} ≠ 0) (x : ℝ) :
    renewalMeasure P X (Set.Iic x) < ⊤ := by
  rw [renewalMeasure_apply P X hX (Set.Iic x) measurableSet_Iic]
  simpa only [Set.mem_Iic] using
    renewal_mass_finite_from_laplace P X hX hindep hident hnonneg hnonlattice x
end LISPowerLaw.Proofs.Renewal

end
