module

public import LISPowerLaw.Frozen.D94_taggedMarkedJumpMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.TaggedJumps

/-- Removing the sign coordinate from the tagged jump measure leaves the sum of its
clock/size atoms. -/
theorem map_taggedMarkedJumpMeasure_unsigned (e : C(I, ℝ)) (s : ℕ → Sign) (t : I) :
    (taggedMarkedJumpMeasure e s t).map (fun z => (z.1, z.2.1)) =
      Measure.sum fun x : {x : ℝ × Sign // 0 < x.1 ∧
        x.1 ∈ branchingHeights e s x.2 ∧
        0 < taggedFragmentLength e t x.1 ∧
        taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1} =>
          Measure.dirac
            ((taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩).toNNReal,
              (⟨Real.log (taggedFragmentLengthLeft e t x.1.1) -
                Real.log (taggedFragmentLength e t x.1.1),
                sub_pos.mpr (Real.log_lt_log x.2.2.2.1 x.2.2.2.2)⟩ : Set.Ioi (0 : ℝ))) := by
  unfold taggedMarkedJumpMeasure
  let π : ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign) → ℝ≥0 × Set.Ioi (0 : ℝ) :=
    fun z => (z.1, z.2.1)
  have hπ : Measurable π :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  change Measure.map π (Measure.sum fun x => _) = _
  rw [Measure.map_sum hπ.aemeasurable]
  simp [π]

end LISPowerLaw.Proofs.TaggedJumps

end
