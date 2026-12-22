module

public import LISPowerLaw.Proofs.TaggedPRM.KillingThreshold
public import LISPowerLaw.Frozen.D94_taggedMarkedJumpMeasure

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- The mark of an admissible tagged atom lies in the killing set exactly when its sign is
negative and its current length is smaller than the left length minus that length. -/
theorem taggedAtom_mem_killingSet_iff
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (x : {x : ℝ × Sign // 0 < x.1 ∧
      x.1 ∈ branchingHeights e s x.2 ∧
      0 < taggedFragmentLength e t x.1 ∧
      taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1}) :
    (((⟨Real.log (taggedFragmentLengthLeft e t x.1.1) -
        Real.log (taggedFragmentLength e t x.1.1),
        sub_pos.mpr (Real.log_lt_log x.2.2.2.1 x.2.2.2.2)⟩ : Set.Ioi (0 : ℝ)),
        x.1.2) ∈ {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}) ↔
      x.1.2 = Sign.minus ∧
        taggedFragmentLength e t x.1.1 <
          taggedFragmentLengthLeft e t x.1.1 - taggedFragmentLength e t x.1.1 := by
  have hlen : 0 < taggedFragmentLength e t x.1.1 := x.2.2.2.1
  have hdrop : taggedFragmentLength e t x.1.1 <
      taggedFragmentLengthLeft e t x.1.1 := x.2.2.2.2
  have hleft : 0 < taggedFragmentLengthLeft e t x.1.1 := lt_trans hlen hdrop
  have hratio := log_two_lt_log_ratio_iff hlen hleft
  change (Real.log 2 <
      Real.log (taggedFragmentLengthLeft e t x.1.1) -
        Real.log (taggedFragmentLength e t x.1.1) ∧ x.1.2 = Sign.minus) ↔ _
  constructor
  · rintro ⟨hlog, hsign⟩
    exact ⟨hsign, hratio.mp hlog⟩
  · rintro ⟨hsign, hdrop⟩
    exact ⟨hratio.mpr hdrop, hsign⟩

end LISPowerLaw.Proofs.TaggedPRM

end
