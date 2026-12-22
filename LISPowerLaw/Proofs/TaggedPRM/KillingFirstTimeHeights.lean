module

public import LISPowerLaw.Proofs.TaggedPRM.MarkedFirstTime
public import LISPowerLaw.Proofs.TaggedPRM.KillingAtom

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- The first killing-marked time is uniformly separated from `r` exactly when all negative
source atoms with the strict killing-height drop have clock times uniformly separated from `r`.-/
theorem lt_markedFirstTime_taggedMarkedJumpMeasure_iff_killingHeights
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I) (r : ℝ≥0∞) :
    r < markedFirstTime (taggedMarkedJumpMeasure e s t)
        {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} ↔
      ∃ b : ℝ≥0∞, r < b ∧
        ∀ x : {x : ℝ × Sign // 0 < x.1 ∧
          x.1 ∈ branchingHeights e s x.2 ∧
          0 < taggedFragmentLength e t x.1 ∧
          taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1},
          x.1.2 = Sign.minus →
          taggedFragmentLength e t x.1.1 <
            taggedFragmentLengthLeft e t x.1.1 - taggedFragmentLength e t x.1.1 →
          b ≤ (taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩).toNNReal := by
  have hK : MeasurableSet {y : Set.Ioi (0 : ℝ) × Sign |
      Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} := by
    exact (measurableSet_lt measurable_const
      (measurable_subtypeVal.comp measurable_fst)).inter
        ((measurableSet_singleton Sign.minus).preimage measurable_snd)
  rw [lt_markedFirstTime_taggedMarkedJumpMeasure_iff e s t
    {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} hK r]
  constructor
  · rintro ⟨b, hrb, hb⟩
    refine ⟨b, hrb, ?_⟩
    intro x hsign hdrop
    have hmark := (taggedAtom_mem_killingSet_iff e s t x).2 ⟨hsign, hdrop⟩
    exact hb x hmark
  · rintro ⟨b, hrb, hb⟩
    refine ⟨b, hrb, ?_⟩
    intro x hmark
    obtain ⟨hsign, hdrop⟩ := (taggedAtom_mem_killingSet_iff e s t x).1 hmark
    exact hb x hsign hdrop

end LISPowerLaw.Proofs.TaggedPRM

end
