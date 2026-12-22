module

public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.TwoSidedFiniteGrid

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp

/-- A unit-time bridge prefix, evaluated at the normalized clamped query time, recovers the
original path at that clamped time. This is the forward-coordinate identification used when a
finite stopping-cell law is tested against dyadic stopped-path cylinders. -/
theorem bridgePrefix_eval_normalized_clamp {f : C(I, ℝ)} (T : I)
    (hT : 0 < (T : ℝ)) (x : ℝ≥0) :
    let r : I := ⟨min (x : ℝ) (T : ℝ) / (T : ℝ), by
      constructor
      · exact div_nonneg (le_min (NNReal.coe_nonneg x) T.property.1) hT.le
      · rw [div_le_one hT]
        exact min_le_right _ _⟩
    (f.comp (bridgePrefixTimeMap T)) r =
      f (Set.projIcc 0 1 zero_le_one (min (x : ℝ) (T : ℝ))) := by
  let r : I := ⟨min (x : ℝ) (T : ℝ) / (T : ℝ), by
    constructor
    · exact div_nonneg (le_min (NNReal.coe_nonneg x) T.property.1) hT.le
    · rw [div_le_one hT]
      exact min_le_right _ _⟩
  have hclamp : min (x : ℝ) (T : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact le_min (NNReal.coe_nonneg x) T.property.1
    · exact (min_le_right _ _).trans T.property.2
  have htime : (T : ℝ) * (r : ℝ) = min (x : ℝ) (T : ℝ) := by
    dsimp [r]
    field_simp [ne_of_gt hT]
  change f ((bridgePrefixTimeMap T) r) =
    f (Set.projIcc 0 1 zero_le_one (min (x : ℝ) (T : ℝ)))
  rw [Set.projIcc_of_mem zero_le_one hclamp]
  apply congrArg f
  apply Subtype.ext
  exact htime
end LISPowerLaw.Proofs.BridgeDecomp

end
