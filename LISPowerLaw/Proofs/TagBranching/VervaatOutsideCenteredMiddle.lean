module

public import LISPowerLaw.Proofs.TagBranching.BridgeLevelMidPieceMinimumValue
public import LISPowerLaw.Proofs.TagBranching.BridgeLevelMidPieceCoordinates
public import LISPowerLaw.Proofs.TagBranching.VervaatOutsidePieces

/-! Express the flattened Vervaat outside path using only centered middle-piece values. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

/-- On an active Vervaat cell, the outside path is the retained middle piece centered at its
minimum and rescaled to the retained interval's length, with a constant value on the cell. -/
theorem vervaatOutside_eq_centered_middlePiece {f : C(I, ℝ)}
    (hend : f 0 = f 1) {y h : ℝ}
    (hlevel : h + f (firstArgmin f) = -y)
    (hmin : f (firstArgmin f) < -y)
    (hstart : -y < f 0) (hendLevel : -y < f 1)
    (hs0 : 0 < (fwdHit f y : ℝ))
    (hsτ : (fwdHit f y : ℝ) < firstArgmin f)
    (hτt : (firstArgmin f : ℝ) < bwdHit f y)
    (ht1 : (bwdHit f y : ℝ) < 1)
    (hgap : fwdHit f y < bwdHit f y)
    (hunique : ∀ s : I, (∀ u : I, f s ≤ f u) → s = firstArgmin f) :
    ∃ a b : I,
      cellOf (⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩ : C(I, ℝ))
        (unitInterval.symm (firstArgmin f)) h = Set.Ioo a b ∧
      (a : ℝ) = (bwdHit f y : ℝ) - firstArgmin f ∧
      (b : ℝ) = 1 + (fwdHit f y : ℝ) - firstArgmin f ∧
      ∀ v : I,
        (outside
          (⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩ : C(I, ℝ))
          (unitInterval.symm (firstArgmin f)) h).2.2 v =
          if v ≤ a then
            Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) *
              (midPiece f y (Set.projIcc 0 1 zero_le_one
                  ((firstArgmin
                    (⟨midPiece f y,
                      continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩ : C(I, ℝ)) : ℝ) +
                    (v : ℝ) / ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)))) -
                midPiece f y
                  (firstArgmin
                    (⟨midPiece f y,
                      continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩ : C(I, ℝ))))
          else if b ≤ v then
            Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) *
              (midPiece f y (Set.projIcc 0 1 zero_le_one
                  ((firstArgmin
                    (⟨midPiece f y,
                      continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩ : C(I, ℝ)) : ℝ) +
                    ((v : ℝ) - 1) / ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)))) -
                midPiece f y
                  (firstArgmin
                    (⟨midPiece f y,
                      continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩ : C(I, ℝ))))
          else
            -Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) *
              midPiece f y
                (firstArgmin
                  (⟨midPiece f y,
                    continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩ : C(I, ℝ))) := by
  let q : I := firstArgmin
    (⟨midPiece f y, continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩ : C(I, ℝ))
  have hbarrier := vervaat_level_eq_neg_sqrt_gap_mul_midPiece_minimum
    hgap hunique hsτ hτt hlevel
  have hleftCoord := vervaatMidLeftCoord_eq_minimum_shift
    hgap hunique hsτ hτt
  have hrightCoord := vervaatMidRightCoord_eq_minimum_shift
    hgap hunique hsτ hτt
  obtain ⟨a, b, hcell, ha, hb, hpath⟩ := vervaatOutside_eq_piecewise_scaledMidPiece
    hend hlevel hmin hstart hendLevel hs0 hsτ hτt ht1
  refine ⟨a, b, hcell, ha, hb, ?_⟩
  intro v
  rw [hpath v, hbarrier, hleftCoord v, hrightCoord v]
  by_cases hleft : v ≤ a
  · simp [hleft]
    ring
  · by_cases hright : b ≤ v
    · simp [hleft, hright]
      ring
    · simp [hleft, hright]

end LISPowerLaw.Proofs.TagBranching

end
