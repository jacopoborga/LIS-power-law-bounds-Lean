module
public import LISPowerLaw.Frozen.D96_markedJumpSum
public import LISPowerLaw.Frozen.D85_jumpMeasure

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedJumps

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem markedJumpSum_eq_lintegral_map_unsigned
    (N : Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign)) (u : ℝ≥0) :
    markedJumpSum N Set.univ u =
      ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ u},
        ENNReal.ofReal (z.2 : ℝ) ∂N.map (fun z => (z.1, z.2.1)) := by
  let A : Set (ℝ≥0 × Set.Ioi (0 : ℝ)) := {z | z.1 ≤ u}
  let B : Set (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign) := {z | z.1 ≤ u}
  have hA : MeasurableSet A := measurableSet_le measurable_fst measurable_const
  have hB : MeasurableSet B := measurableSet_le measurable_fst measurable_const
  have hproj : Measurable (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign => (z.1, z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  let π : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign → ℝ≥0 × Set.Ioi (0 : ℝ) :=
    fun z => (z.1, z.2.1)
  let f : ℝ≥0 × Set.Ioi (0 : ℝ) → ℝ≥0∞ :=
    A.indicator (fun z => ENNReal.ofReal (z.2 : ℝ))
  have hf : Measurable f :=
    (ENNReal.measurable_ofReal.comp measurable_snd.subtypeVal).indicator hA
  rw [markedJumpSum]
  simp only [Set.mem_univ, and_true]
  change (∫⁻ z in B, ENNReal.ofReal (z.2.1 : ℝ) ∂N) = _
  rw [← lintegral_indicator hB]
  calc
    ∫⁻ z, B.indicator (fun z => ENNReal.ofReal (z.2.1 : ℝ)) z ∂N =
        ∫⁻ z, f (π z) ∂N := by
      apply lintegral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        by_cases hz : z.1 ≤ u <;> simp [f, π, A, B, hz]
    _ = ∫⁻ z, f z ∂N.map π := (lintegral_map hf hproj).symm
    _ = ∫⁻ z in A, ENNReal.ofReal (z.2 : ℝ) ∂N.map π := by
      rw [lintegral_indicator hA]


end LISPowerLaw.Proofs.TaggedJumps

end
