module

public import LISPowerLaw.Proofs.TaggedPRM.FirstKillingAtom
public import LISPowerLaw.Frozen.D94_taggedMarkedJumpMeasure

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- For the tagged marked jump measure, a strict lower bound on its first selected time is
equivalent to a uniform lower bound on the times of all selected source atoms. -/
theorem lt_markedFirstTime_taggedMarkedJumpMeasure_iff
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (K : Set (Set.Ioi (0 : ℝ) × Sign)) (hK : MeasurableSet K) (r : ℝ≥0∞) :
    r < markedFirstTime (taggedMarkedJumpMeasure e s t) K ↔
      ∃ b : ℝ≥0∞, r < b ∧ ∀ x : {x : ℝ × Sign //
        0 < x.1 ∧ x.1 ∈ branchingHeights e s x.2 ∧
        0 < taggedFragmentLength e t x.1 ∧
        taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1},
        ((taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩).toNNReal,
          (⟨Real.log (taggedFragmentLengthLeft e t x.1.1) -
              Real.log (taggedFragmentLength e t x.1.1),
            sub_pos.mpr (Real.log_lt_log x.2.2.2.1 x.2.2.2.2)⟩ : Set.Ioi (0 : ℝ)),
          x.1.2).2 ∈ K →
          b ≤ ((taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩).toNNReal) := by
  classical
  let A := {x : ℝ × Sign // 0 < x.1 ∧
    x.1 ∈ branchingHeights e s x.2 ∧
    0 < taggedFragmentLength e t x.1 ∧
    taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1}
  let atom : A → ℝ≥0 × Set.Ioi (0 : ℝ) × Sign := fun x =>
    ((taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩).toNNReal,
      (⟨Real.log (taggedFragmentLengthLeft e t x.1.1) -
          Real.log (taggedFragmentLength e t x.1.1),
        sub_pos.mpr (Real.log_lt_log x.2.2.2.1 x.2.2.2.2)⟩ : Set.Ioi (0 : ℝ)),
      x.1.2)
  change r < markedFirstTime (Measure.sum fun x : A => Measure.dirac (atom x)) K ↔ _
  exact lt_markedFirstTime_sum_dirac_iff atom K hK r

end LISPowerLaw.Proofs.TaggedPRM

end
