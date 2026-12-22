module

public import Mathlib
public import LISPowerLaw.Frozen.D108_discardRuleOf

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem isDiscardingRule_discardRuleOf (f : C(I, ℝ)) (w : ℕ → Sign) (O : Set I) :
    IsDiscardingRule f w (discardRuleOf f O) := by
  classical
  unfold IsDiscardingRule
  intro m hm hsg
  let C_m := splitCell f m (minSign_splitCellWitness f w m Sign.minus hm hsg)
  change
    (if (O ∩ (C_m ∩ Set.Iio m)).Nonempty then C_m ∩ Set.Ioi m else C_m ∩ Set.Iio m) =
      C_m ∩ Set.Iio m ∨
    (if (O ∩ (C_m ∩ Set.Iio m)).Nonempty then C_m ∩ Set.Ioi m else C_m ∩ Set.Iio m) =
      C_m ∩ Set.Ioi m ∨ _
  by_cases hO : (O ∩ (C_m ∩ Set.Iio m)).Nonempty
  · right
    left
    rw [ite_eq_left hO]
  · left
    rw [ite_eq_right hO]

end LISPowerLaw.Proofs.BalancedCells

end
