module

public import Mathlib
public import LISPowerLaw.Frozen.D113_positiveSplitSiblingPiece
public import LISPowerLaw.Frozen.D193_IsSubordinatorWithDriftAndLevyMeasure
public import LISPowerLaw.Frozen.D194_IsNonArithmeticLevyPair

/-! Frozen anchor `LISPowerLaw.NotDiscardedAbove`. Do not edit: hashed in the frozen manifest. -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Event (5.2), L1382–1386. Test the length at the split, including equality. -/
def NotDiscardedAbove (e : C(I, ℝ)) (s : ℕ → Sign) (η : I → Set I)
    (t : I) (ε : Set.Ioo (0 : ℝ) 1) : Prop :=
  ∀ m : I, ∀ hm : m ∈ Set.Ioo (0 : I) 1, ∀ hsg : MinSign e s m Sign.minus,
    t ∈ splitCell e m (minSign_splitCellWitness e s m Sign.minus hm hsg) →
    (ε : ℝ) ≤ taggedFragmentLength e t (e m) → t ∉ η m

-- SANITY: with only positive signs there are no relevant splits.

end LISPowerLaw

end
