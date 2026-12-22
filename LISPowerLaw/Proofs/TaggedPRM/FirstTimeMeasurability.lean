module

public import LISPowerLaw.Proofs.KillingEstimates.MarkedFirstTimeMeasurable
public import LISPowerLaw.Frozen.D97_markedFirstTime

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- The marked first-time functional is almost everywhere measurable whenever the random
measure is almost everywhere measurable. -/
theorem aemeasurable_markedFirstTime_of_aemeasurable_measure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (N : Ω → Measure (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)))
    (hNm : AEMeasurable N P) (A : Set (Set.Ioi (0 : ℝ) × Sign)) (hA : MeasurableSet A) :
    AEMeasurable (fun ω => markedFirstTime (N ω) A) P := by
  apply LISPowerLaw.Proofs.KillingEstimates.aemeasurable_markedFirstTime_of_counts P N A
  intro t
  have hset : MeasurableSet
      {z : ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign) | z.1 ≤ t ∧ z.2 ∈ A} := by
    exact (measurableSet_le measurable_fst measurable_const).inter
      (hA.preimage measurable_snd)
  exact (Measure.measurable_coe hset).comp_aemeasurable hNm

/-- Restricting a marked measure to a mark set does not change its first marked time. -/
theorem markedFirstTime_restrict_marks
    (N : Measure (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)))
    (A : Set (Set.Ioi (0 : ℝ) × Sign)) :
    markedFirstTime (N.restrict {z | z.2 ∈ A}) Set.univ = markedFirstTime N A := by
  have hcount : ∀ t : ℝ≥0,
      (N.restrict {z | z.2 ∈ A}) {z | z.1 ≤ t ∧ z.2 ∈ Set.univ} =
        N {z | z.1 ≤ t ∧ z.2 ∈ A} := by
    intro t
    have hset : MeasurableSet {z : ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign) |
        z.1 ≤ t ∧ z.2 ∈ Set.univ} :=
      (measurableSet_le measurable_fst measurable_const).inter
        (MeasurableSet.univ.preimage measurable_snd)
    rw [Measure.restrict_apply hset]
    congr 1
    ext z
    simp
  unfold markedFirstTime
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  rw [hcount]

end LISPowerLaw.Proofs.TaggedPRM

end
