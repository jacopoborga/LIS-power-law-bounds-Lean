module

public import LISPowerLaw.Proofs.TaggedJumps.UnsignedMap
public import LISPowerLaw.Proofs.TaggedJumps.SumReindex
public import LISPowerLaw.Proofs.Subordinator.JumpMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.TaggedJumps

/-- The pathwise measure identity follows from a bijection between tagged split heights and
positive path jumps that preserves the clock/size atom. -/
theorem map_taggedMarkedJumpMeasure_eq_pathJumpMeasure_of_equiv
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (hindex : {x : ℝ × Sign // 0 < x.1 ∧
      x.1 ∈ branchingHeights e s x.2 ∧
      0 < taggedFragmentLength e t x.1 ∧
      taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1} ≃
      {u : ℝ≥0 // 0 < u ∧
        Function.leftLim (fun u => (taggedLampertiXi e t u).toReal) u <
          (taggedLampertiXi e t u).toReal})
    (hatom : ∀ x, ((taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩).toNNReal,
        (⟨Real.log (taggedFragmentLengthLeft e t x.1.1) -
            Real.log (taggedFragmentLength e t x.1.1),
          sub_pos.mpr (Real.log_lt_log x.2.2.2.1 x.2.2.2.2)⟩ : Set.Ioi (0 : ℝ))) =
      Subordinator.pathJumpAtom (fun u => (taggedLampertiXi e t u).toReal) (hindex x)) :
    (taggedMarkedJumpMeasure e s t).map (fun z => (z.1, z.2.1)) =
      Subordinator.pathJumpMeasure (fun u => (taggedLampertiXi e t u).toReal) := by
  let A := {x : ℝ × Sign // 0 < x.1 ∧
    x.1 ∈ branchingHeights e s x.2 ∧
    0 < taggedFragmentLength e t x.1 ∧
    taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1}
  let atom : A → ℝ≥0 × Set.Ioi (0 : ℝ) := fun x =>
    ((taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩).toNNReal,
      (⟨Real.log (taggedFragmentLengthLeft e t x.1.1) -
          Real.log (taggedFragmentLength e t x.1.1),
        sub_pos.mpr (Real.log_lt_log x.2.2.2.1 x.2.2.2.2)⟩ : Set.Ioi (0 : ℝ)))
  rw [map_taggedMarkedJumpMeasure_unsigned]
  change Measure.sum (fun x : A => Measure.dirac (atom x)) = _
  rw [← measure_sum_reindex_equiv hindex.symm
    (fun x : A => Measure.dirac (atom x))]
  rw [Subordinator.pathJumpMeasure]
  congr 1
  funext j
  exact congrArg Measure.dirac (by
    simpa [atom] using hatom (hindex.symm j))

end LISPowerLaw.Proofs.TaggedJumps

end
