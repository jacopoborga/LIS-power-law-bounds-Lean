module

public import LISPowerLaw.Proofs.TagBranching.BridgeLevelCellCoordinates
public import LISPowerLaw.Proofs.TagBranching.VervaatBridgeChild

/-! Identify a live Vervaat child with the deterministic split of the two bridge pieces. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

/-- The child pair obtained by joining the backward and forward bridge pieces at their cyclic
seam and dividing by the square root of their combined duration. -/
noncomputable def bridgeLevelSplitPair (f : C(I, ℝ)) (y : ℝ) :
    (I → ℝ) × I :=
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
    Set.projIcc 0 1 zero_le_one
      ((1 - (bwdHit f y : ℝ)) /
        (1 + (fwdHit f y : ℝ) - (bwdHit f y : ℝ))))

/-- On a live bridge level, the Vervaat child pair is the split bridge-piece pair. -/
theorem vervaatCell_childPair_eq_bridgeLevelSplitPair {f : C(I, ℝ)}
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
        (unitInterval.symm (firstArgmin f)) h) = bridgeLevelSplitPair f y := by
  have hpair := vervaatCell_childPair_eq_splitPieces hend hlevel hmin hstart hendLevel
      hs0 hsτ hτt ht1
  have hpath := congrArg Prod.fst hpair
  have htag := congrArg Prod.snd hpair
  apply Prod.ext
  · simpa [bridgeLevelSplitPair] using hpath
  · dsimp [bridgeLevelSplitPair]
    have hratio : (1 - (bwdHit f y : ℝ)) /
        (1 + (fwdHit f y : ℝ) - (bwdHit f y : ℝ)) ∈ Set.Icc 0 1 := by
      constructor
      · apply div_nonneg (sub_nonneg.mpr (le_of_lt ht1))
        linarith [hs0]
      · apply (div_le_one (by nlinarith [hs0, ht1])).2
        nlinarith [hs0]
    apply Subtype.ext
    rw [Set.projIcc_of_mem zero_le_one hratio]
    exact congrArg Subtype.val htag
end LISPowerLaw.Proofs.TagBranching

end
