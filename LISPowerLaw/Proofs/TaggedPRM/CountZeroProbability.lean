module

public import LISPowerLaw.Proofs.PoissonRM.CountLaw

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- A finite-intensity PRM set has zero-count probability equal to the Poisson exponential. -/
theorem IsLaplacePRM.prob_count_eq_zero
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {N : Ω → Measure α} {μ : Measure α} [SigmaFinite μ]
    (hN : IsLaplacePRM N P μ) {B : Set α} (hB : MeasurableSet B)
    (hμB : μ B ≠ ⊤) :
    P {ω | N ω B = 0} = ENNReal.ofReal (Real.exp (-(μ B).toReal)) := by
  have hLaw := LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.hasLaw_count hN hB hμB
  have hprob := hLaw.measure_eq (measurableSet_singleton (0 : ℝ≥0∞))
  have hpre : (fun n : ℕ => (n : ℝ≥0∞)) ⁻¹' ({0} : Set ℝ≥0∞) = {0} := by
    ext n
    simp
  have hprob0 : P {ω | N ω B = 0} =
      ((poissonMeasure (μ B).toNNReal).map (fun n : ℕ => (n : ℝ≥0∞))) {0} := by
    simpa using hprob
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton (0 : ℝ≥0∞))] at hprob0
  rw [hpre, poissonMeasure_singleton] at hprob0
  have hr : ((μ B).toNNReal : ℝ) = (μ B).toReal :=
    ENNReal.coe_toNNReal_eq_toReal (μ B)
  simpa [hr] using hprob0

/-- A finite-intensity PRM set has a nonzero count with the complementary Poisson probability. -/
theorem IsLaplacePRM.prob_count_ne_zero
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {N : Ω → Measure α} {μ : Measure α} [SigmaFinite μ]
    (hN : IsLaplacePRM N P μ) {B : Set α} (hB : MeasurableSet B)
    (hμB : μ B ≠ ⊤) :
    P {ω | N ω B ≠ 0} =
      1 - ENNReal.ofReal (Real.exp (-(μ B).toReal)) := by
  have hLaw := LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.hasLaw_count hN hB hμB
  let r := (μ B).toNNReal
  have hpre : (fun n : ℕ => (n : ℝ≥0∞)) ⁻¹' (({0} : Set ℝ≥0∞)ᶜ) =
      {n : ℕ | n ≠ 0} := by
    ext n
    simp
  have htarget :
      ((poissonMeasure r).map (fun n : ℕ => (n : ℝ≥0∞)))
        {x : ℝ≥0∞ | x ≠ 0} = 1 - ENNReal.ofReal (Real.exp (-(μ B).toReal)) := by
    rw [show {x : ℝ≥0∞ | x ≠ 0} = ({0} : Set ℝ≥0∞)ᶜ by ext x; simp]
    rw [Measure.map_apply (by fun_prop)
      (MeasurableSet.compl (measurableSet_singleton (0 : ℝ≥0∞)))]
    rw [hpre, show {n : ℕ | n ≠ 0} = ({0} : Set ℕ)ᶜ by ext n; simp]
    have hzeroTop : poissonMeasure r ({0} : Set ℕ) ≠ ⊤ := by
      rw [poissonMeasure_singleton]
      exact ENNReal.ofReal_ne_top
    rw [measure_compl (measurableSet_singleton 0) hzeroTop, measure_univ,
      poissonMeasure_singleton]
    have hr : (r : ℝ) = (μ B).toReal := ENNReal.coe_toNNReal_eq_toReal (μ B)
    rw [hr]
    simp
  calc
    P {ω | N ω B ≠ 0} =
        ((poissonMeasure r).map (fun n : ℕ => (n : ℝ≥0∞)))
          {x : ℝ≥0∞ | x ≠ 0} := by
      exact hLaw.measure_eq
        (MeasurableSet.compl (measurableSet_singleton (0 : ℝ≥0∞)))
    _ = 1 - ENNReal.ofReal (Real.exp (-(μ B).toReal)) := htarget

end LISPowerLaw.Proofs.TaggedPRM

end
