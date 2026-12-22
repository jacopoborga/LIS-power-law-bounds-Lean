module

public import LISPowerLaw.Proofs.TaggedJumps.RawPathCoding

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.TaggedJumps

/-- TJ2: indexed representation of `𝒩` by the `MinSign` indices of the split minima. -/
theorem exists_indexed_taggedMarkedJumpMeasure :
    ∃ (J : (I → ℝ) × I → Set ℕ) (x : ℕ → (I → ℝ) × I → ℝ≥0 × Set.Ioi (0 : ℝ)),
      (∀ j, MeasurableSet {b | j ∈ J b}) ∧ (∀ j, Measurable (x j)) ∧
      ∀ (e : C(I, ℝ)) (s : ℕ → Sign) (t : I),
        Regularity.HasStrictDistinctInteriorLocalMinima e →
        (∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < e u) → t ∈ Set.Ioo (0 : I) 1 →
        taggedMarkedJumpMeasure e s t =
          Measure.sum fun j : J (⇑e, t) => Measure.dirac ((x j (⇑e, t)).1,
            (x j (⇑e, t)).2, s j) := by
  refine ⟨rawTaggedSplitIndexSet, rawTaggedSplitCandidateAtom, ?_, ?_, ?_⟩
  · exact measurableSet_rawTaggedSplitIndexSet
  · exact measurable_rawTaggedSplitCandidateAtom
  · intro e s t hreg hpos ht
    unfold rawTaggedSplitIndexSet rawTaggedSplitCandidateAtom
    rw [rawPathContinuousRepresentative_coe e]
    exact taggedMarkedJumpMeasure_eq_sum_over_splitIndices e s t hreg

end LISPowerLaw.Proofs.TaggedJumps

end
