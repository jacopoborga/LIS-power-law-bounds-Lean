module

public import LISPowerLaw.Proofs.TaggedPRM.TaggedRestrictions
public import LISPowerLaw.Frozen.D96_markedJumpSum

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- A marked size sum is the size integral of the projected restriction of the marked measure. -/
theorem markedJumpSum_eq_projected_restriction
    (N : Measure (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)))
    (A : Set (Set.Ioi (0 : ℝ) × Sign)) (hA : MeasurableSet A) (u : ℝ≥0) :
    markedJumpSum N A u =
      ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ u},
        ENNReal.ofReal (z.2 : ℝ) ∂
          (N.restrict {z | z.2 ∈ A}).map markedTimeSizeProjection := by
  let B : Set (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)) :=
    {z | z.1 ≤ u ∧ z.2 ∈ A}
  let D : Set (ℝ≥0 × Set.Ioi (0 : ℝ)) := {z | z.1 ≤ u}
  have hB : MeasurableSet B :=
    (measurableSet_le measurable_fst measurable_const).inter (hA.preimage measurable_snd)
  have hD : MeasurableSet D := measurableSet_le measurable_fst measurable_const
  have hπ : Measurable markedTimeSizeProjection :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hf : Measurable (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) => ENNReal.ofReal (z.2 : ℝ)) :=
    ENNReal.measurable_ofReal.comp measurable_snd.subtypeVal
  rw [markedJumpSum]
  calc
    ∫⁻ z in B, ENNReal.ofReal (z.2.1 : ℝ) ∂N =
        ∫⁻ z, B.indicator (fun z => ENNReal.ofReal (z.2.1 : ℝ)) z ∂N := by
          rw [lintegral_indicator hB]
    _ = ∫⁻ z in D, ENNReal.ofReal (z.2 : ℝ)
          ∂(N.restrict {z | z.2 ∈ A}).map markedTimeSizeProjection := by
      rw [MeasureTheory.setLIntegral_map hD hf hπ]
      have hset : ({z | z.1 ≤ u} ∩ {z | z.2 ∈ A}) = B := by
        ext z
        simp [B]
      have hpre : markedTimeSizeProjection ⁻¹' D = {z | z.1 ≤ u} := by
        ext z
        rfl
      rw [hpre]
      rw [Measure.restrict_restrict (measurableSet_le measurable_fst measurable_const)]
      rw [hset]
      rw [lintegral_indicator hB]
      rfl

end LISPowerLaw.Proofs.TaggedPRM

end
