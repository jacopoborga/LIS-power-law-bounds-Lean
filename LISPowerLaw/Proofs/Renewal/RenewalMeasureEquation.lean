module

public import LISPowerLaw.Proofs.Renewal.KeyRenewalMeasureIntegral
public import LISPowerLaw.Proofs.Renewal.RenewalConvolution
public import LISPowerLaw.Proofs.Renewal.RenewalFirstCrossing
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace LISPowerLaw.Proofs.Renewal
/-- Splitting off the zero-th renewal law leaves the laws of the positive-index
renewal sums. -/
theorem renewalMeasure_eq_zero_add_shifted {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) :
    renewalMeasure P X = Measure.dirac 0 +
      Measure.sum (fun n : ℕ => P.map (renewalSum X (n + 1))) := by
  ext A hA
  rw [renewalMeasure, Measure.sum_apply _ hA, add_apply, Measure.sum_apply _ hA]
  have hzero : P.map (renewalSum X 0) A = Measure.dirac 0 A := by
    rw [show renewalSum X 0 = fun _ => (0 : ℝ) by funext ω; simp [renewalSum],
      Measure.map_const]
    simp
  rw [← hzero]
  exact tsum_eq_zero_add' CompleteLattice.summable

/-- The full renewal measure satisfies the measure renewal equation `U = δ₀ + U * F`. -/
theorem renewalMeasure_eq_dirac_add_conv {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    renewalMeasure P X = Measure.dirac 0 +
      (renewalMeasure P X).conv (P.map (X 0)) := by
  have hconv :
      (renewalMeasure P X).conv (P.map (X 0)) =
        Measure.sum (fun n : ℕ =>
          (P.map (renewalSum X n)).conv (P.map (X 0))) := by
    change Measure.map (fun z : ℝ × ℝ => z.1 + z.2)
      ((Measure.sum fun n : ℕ => P.map (renewalSum X n)).prod (P.map (X 0))) = _
    rw [Measure.prod_sum_left, Measure.map_sum (by fun_prop)]
    apply Measure.sum_congr
    intro n
    rfl
  calc
    renewalMeasure P X = Measure.dirac 0 +
        Measure.sum (fun n : ℕ => P.map (renewalSum X (n + 1))) :=
      renewalMeasure_eq_zero_add_shifted P X
    _ = Measure.dirac 0 +
        Measure.sum (fun n : ℕ =>
          (P.map (renewalSum X n)).conv (P.map (X 0))) := by
      congr 1
      apply Measure.sum_congr
      intro n
      exact renewalSum_succ_map_eq_conv P X hX hindep hident n
    _ = Measure.dirac 0 + (renewalMeasure P X).conv (P.map (X 0)) := by
      rw [← hconv]
end LISPowerLaw.Proofs.Renewal

end
