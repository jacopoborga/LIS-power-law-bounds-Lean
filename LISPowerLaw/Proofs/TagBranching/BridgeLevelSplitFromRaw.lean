module

public import LISPowerLaw.Proofs.TagBranching.BridgeLevelRawSplit
public import LISPowerLaw.Proofs.TagBranching.BridgeLevelSplitChild

/-! Reconstruct the deterministic bridge split from its two stopped pieces and their durations. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

/-- The bridge-level split is the raw stopped-path split applied to its forward and backward
pieces, with their respective durations. -/
theorem bridgeLevelSplitPair_eq_rawStoppedSplitPairEval (f : C(I, ℝ)) (y : ℝ) :
    bridgeLevelSplitPair f y = rawStoppedSplitPairEval y
      ((fwdPiece f y, bwdPiece f y),
        (Real.toNNReal (fwdHit f y : ℝ),
          Real.toNNReal (1 - (bwdHit f y : ℝ)))) := by
  let s : ℝ := (fwdHit f y : ℝ)
  let t : ℝ := (bwdHit f y : ℝ)
  let L : ℝ := 1 + s - t
  have hs : (Real.toNNReal (fwdHit f y : ℝ) : ℝ) = (fwdHit f y : ℝ) :=
    Real.coe_toNNReal _ (fwdHit f y).property.1
  have ht : (Real.toNNReal (1 - (bwdHit f y : ℝ)) : ℝ) =
      1 - (bwdHit f y : ℝ) :=
    Real.coe_toNNReal _ (sub_nonneg.mpr (bwdHit f y).property.2)
  have hden :
      1 + (fwdHit f y : ℝ) - (bwdHit f y : ℝ) =
        (fwdHit f y : ℝ) + (1 - (bwdHit f y : ℝ)) := by
    ring
  have hbacktime (u : I) : childBackwardTime (bwdHit f y)
      ((fwdHit f y : ℝ) + (1 - (bwdHit f y : ℝ))) u =
        Real.toNNReal (max 0 ((1 - (bwdHit f y : ℝ)) - (u : ℝ) *
          ((fwdHit f y : ℝ) + (1 - (bwdHit f y : ℝ))))) := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (le_max_left (0 : ℝ) _)]
    rfl
  have hfwdtime (u : I) : childForwardTime (bwdHit f y)
      ((fwdHit f y : ℝ) + (1 - (bwdHit f y : ℝ))) u =
        Real.toNNReal (max 0 ((u : ℝ) *
          ((fwdHit f y : ℝ) + (1 - (bwdHit f y : ℝ))) -
          (1 - (bwdHit f y : ℝ)))) := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (le_max_left (0 : ℝ) _)]
    rfl
  apply Prod.ext
  · funext u
    simp only [bridgeLevelSplitPair, rawStoppedSplitPairEval]
    rw [hs, ht, hden, hbacktime u, hfwdtime u]
  · apply Subtype.ext
    simp only [bridgeLevelSplitPair, rawStoppedSplitPairEval]
    rw [hs, ht, hden]

/-- The measurable raw split and ordinary split agree when the two stopped input pieces are
the bridge's continuous forward and backward pieces. -/
theorem bridgeLevelSplitPair_eq_rawStoppedSplitPair (f : C(I, ℝ)) (y : ℝ) :
    bridgeLevelSplitPair f y = rawStoppedSplitPair y
      ((fwdPiece f y, bwdPiece f y),
        (Real.toNNReal (fwdHit f y : ℝ),
          Real.toNNReal (1 - (bwdHit f y : ℝ)))) := by
  rw [rawStoppedSplitPair_eq_eval y _
    (LISPowerLaw.Proofs.BridgeDecomp.continuous_bwdPiece f y)
    (LISPowerLaw.Proofs.BridgeDecomp.continuous_fwdPiece f y)]
  exact bridgeLevelSplitPair_eq_rawStoppedSplitPairEval f y
end LISPowerLaw.Proofs.TagBranching

end
