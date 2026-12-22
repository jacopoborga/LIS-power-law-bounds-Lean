module

public import LISPowerLaw.Proofs.TaggedPRM.KillingMeasure

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- The first selected time of a countable atomic measure lies after `r` exactly when every
selected atom lies after `r`. -/
theorem lt_markedFirstTime_sum_dirac_iff {α : Type*}
    (a : α → ℝ≥0 × Set.Ioi (0 : ℝ) × Sign)
    (K : Set (Set.Ioi (0 : ℝ) × Sign)) (hK : MeasurableSet K) (r : ℝ≥0∞) :
    r < markedFirstTime (Measure.sum fun i : α => Measure.dirac (a i)) K ↔
      ∃ b : ℝ≥0∞, r < b ∧ ∀ i, (a i).2 ∈ K → b ≤ (a i).1 := by
  classical
  let N : Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign) :=
    Measure.sum fun i : α => Measure.dirac (a i)
  have hnonzero (u : ℝ≥0) :
      N {z | z.1 ≤ u ∧ z.2 ∈ K} ≠ 0 ↔
        ∃ i, (a i).1 ≤ u ∧ (a i).2 ∈ K := by
    apply measure_sum_dirac_apply_ne_zero_iff a
    exact measurableSet_le measurable_fst measurable_const |>.inter
      (hK.preimage measurable_snd)
  rw [show markedFirstTime N K =
      ⨅ u ∈ {u : ℝ≥0 | N {z | z.1 ≤ u ∧ z.2 ∈ K} ≠ 0}, (u : ℝ≥0∞) by rfl]
  simp only [lt_iInf_iff]
  constructor
  · rintro ⟨b, hrb, hbound⟩
    refine ⟨b, hrb, ?_⟩
    intro i hi
    let u : ℝ≥0 := (a i).1
    have hu : N {z | z.1 ≤ u ∧ z.2 ∈ K} ≠ 0 :=
      hnonzero u |>.2 ⟨i, le_rfl, hi⟩
    exact le_trans (hbound u) (iInf_le (fun _ : u ∈
      {u : ℝ≥0 | N {z | z.1 ≤ u ∧ z.2 ∈ K} ≠ 0} => (u : ℝ≥0∞)) hu)
  · rintro ⟨b, hrb, hb⟩
    refine ⟨b, hrb, ?_⟩
    intro u
    apply le_iInf
    intro hu
    obtain ⟨i, hit, hiK⟩ := (hnonzero u).mp hu
    exact le_trans (hb i hiK) (ENNReal.coe_le_coe.mpr hit)

end LISPowerLaw.Proofs.TaggedPRM

end
