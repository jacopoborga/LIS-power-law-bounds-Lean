module

public import LISPowerLaw.Proofs.TagBranching.BridgePieces

/-! Package the Vervaat child's path and tag together in the stopped bridge coordinates. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

open LISPowerLaw.Proofs.BridgeDecomp

/-- The child pair is a deterministic function of the two stopped exterior bridge pieces and
their relative durations. This is the child coordinate in the fixed-level bridge decomposition. -/
theorem vervaatCell_childPair_eq_splitPieces {f : C(I, ℝ)}
    (hend : f 0 = f 1) {y h : ℝ}
    (hlevel : h + f (firstArgmin f) = -y)
    (hmin : f (firstArgmin f) < -y)
    (hstart : -y < f 0) (hendLevel : -y < f 1)
    (hs0 : 0 < (fwdHit f y : ℝ))
    (hsτ : (fwdHit f y : ℝ) < firstArgmin f)
    (hτt : (firstArgmin f : ℝ) < bwdHit f y)
    (ht1 : (bwdHit f y : ℝ) < 1) :
    (childPath
        (⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩ : C(I, ℝ))
        (unitInterval.symm (firstArgmin f)) h,
      childTag
        (⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩ : C(I, ℝ))
        (unitInterval.symm (firstArgmin f)) h) =
      ((fun u : I =>
          if (u : ℝ) < (1 - (bwdHit f y : ℝ)) /
              (1 + (fwdHit f y : ℝ) - (bwdHit f y : ℝ)) then
            (bwdPiece f y (childBackwardTime (bwdHit f y)
              (1 + (fwdHit f y : ℝ) - (bwdHit f y : ℝ)) u) + y) /
              Real.sqrt (1 + (fwdHit f y : ℝ) - (bwdHit f y : ℝ))
          else
            (fwdPiece f y (childForwardTime (bwdHit f y)
              (1 + (fwdHit f y : ℝ) - (bwdHit f y : ℝ)) u) + y) /
              Real.sqrt (1 + (fwdHit f y : ℝ) - (bwdHit f y : ℝ))),
        ⟨(1 - (bwdHit f y : ℝ)) /
            (1 + (fwdHit f y : ℝ) - (bwdHit f y : ℝ)), by
          constructor
          · apply div_nonneg (sub_nonneg.mpr (le_of_lt ht1))
            linarith [hs0]
          · apply (div_le_one (by nlinarith [hs0, ht1])).2
            nlinarith [hs0]⟩) := by
  apply Prod.ext
  · funext u
    exact vervaatCell_childPath_eq_splitPieces
      hend hlevel hmin hstart hendLevel hs0 hsτ hτt ht1 u
  · exact vervaatCell_tag_eq_hitSplit
      hend hlevel hmin hstart hendLevel hs0 hsτ hτt ht1
end LISPowerLaw.Proofs.TagBranching

end
