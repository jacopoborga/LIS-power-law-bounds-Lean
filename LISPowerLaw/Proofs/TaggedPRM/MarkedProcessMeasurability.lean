module

public import LISPowerLaw.Proofs.TaggedPRM.MarkedRestrictionSum

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- Restricting a marked measure to marks in `A` turns its full marked sum into the `A` sum. -/
theorem markedJumpSum_restrict_marks
    (N : Measure (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)))
    (A : Set (Set.Ioi (0 : ℝ) × Sign)) (u : ℝ≥0) :
    markedJumpSum (N.restrict {z | z.2 ∈ A}) Set.univ u = markedJumpSum N A u := by
  let S : Set (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)) := {z | z.1 ≤ u}
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_const
  have hset : S ∩ {z | z.2 ∈ A} = {z | z.1 ≤ u ∧ z.2 ∈ A} := by
    ext z
    simp [S]
  rw [markedJumpSum, markedJumpSum]
  simp only [Set.mem_univ, and_true]
  change ∫⁻ z, ENNReal.ofReal (z.2.1 : ℝ)
      ∂(N.restrict {z | z.2 ∈ A}).restrict S =
    ∫⁻ z in {z | z.1 ≤ u ∧ z.2 ∈ A}, ENNReal.ofReal (z.2.1 : ℝ) ∂N
  rw [Measure.restrict_restrict hS, hset]

/-- The full marked size-sum path is measurable as a function of its random measure. -/
theorem measurable_markedJumpSumPath :
    Measurable (fun N : Measure (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)) =>
      fun u => (markedJumpSum N Set.univ u).toReal) := by
  apply measurable_pi_iff.mpr
  intro u
  let S : Set (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)) := {z | z.1 ≤ u}
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_const
  have hf : Measurable (fun z : ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign) =>
      ENNReal.ofReal (z.2.1 : ℝ)) :=
    ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_snd).subtypeVal
  have hEq : (fun N : Measure (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)) =>
      (markedJumpSum N Set.univ u).toReal) =
      fun N => (∫⁻ z, S.indicator (fun z => ENNReal.ofReal (z.2.1 : ℝ)) z ∂N).toReal := by
    funext N
    rw [markedJumpSum]
    simp only [Set.mem_univ, and_true]
    rw [← lintegral_indicator hS]
  rw [hEq]
  exact ENNReal.measurable_toReal.comp
    (Measure.measurable_lintegral (hf.indicator hS))

end LISPowerLaw.Proofs.TaggedPRM

end
