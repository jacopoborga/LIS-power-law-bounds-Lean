module

public import LISPowerLaw.Proofs.TaggedJumps.SourceIndex
public import LISPowerLaw.Proofs.TaggedJumps.SumReindex

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.TaggedJumps

/-- The signed atom associated with one admissible tagged source atom. -/
noncomputable def taggedSourceMeasureAtom (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (x : {x : ℝ × Sign // 0 < x.1 ∧
      x.1 ∈ branchingHeights e s x.2 ∧
      0 < taggedFragmentLength e t x.1 ∧
      taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1}) :
    ℝ≥0 × Set.Ioi (0 : ℝ) × Sign :=
  ((taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩).toNNReal,
    (⟨Real.log (taggedFragmentLengthLeft e t x.1.1) -
        Real.log (taggedFragmentLength e t x.1.1),
      sub_pos.mpr (Real.log_lt_log x.2.2.2.1 x.2.2.2.2)⟩ : Set.Ioi (0 : ℝ)),
    x.1.2)

/-- The tagged marked jump measure is the sum over the range of its selected `MinSign` indices. -/
theorem taggedMarkedJumpMeasure_eq_sum_over_selectedMinSignIndices
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I) :
    taggedMarkedJumpMeasure e s t =
      let J := Set.range (taggedSourceMinSignIndex e s t)
      let E := taggedSourceMinSignIndexEquivRange e s t
      Measure.sum fun j : J =>
        Measure.dirac (taggedSourceMeasureAtom e s t (E.symm j)) := by
  let A := {x : ℝ × Sign // 0 < x.1 ∧
    x.1 ∈ branchingHeights e s x.2 ∧
    0 < taggedFragmentLength e t x.1 ∧
    taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1}
  let J := Set.range (taggedSourceMinSignIndex e s t)
  let E := taggedSourceMinSignIndexEquivRange e s t
  change Measure.sum (fun x : A => Measure.dirac (taggedSourceMeasureAtom e s t x)) = _
  have hreindex := measure_sum_reindex_equiv E
    (fun j : J => Measure.dirac (taggedSourceMeasureAtom e s t (E.symm j)))
  have hleft : (fun x : A => Measure.dirac (taggedSourceMeasureAtom e s t x)) =
      fun x => Measure.dirac
        (taggedSourceMeasureAtom e s t (E.symm (E x))) := by
    funext x
    exact congrArg (fun a => Measure.dirac (taggedSourceMeasureAtom e s t a))
      (E.left_inv x).symm
  rw [hleft]
  exact hreindex

end LISPowerLaw.Proofs.TaggedJumps

end
