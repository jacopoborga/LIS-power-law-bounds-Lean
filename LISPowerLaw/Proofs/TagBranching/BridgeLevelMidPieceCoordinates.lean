module

public import LISPowerLaw.Proofs.TagBranching.BridgeLevelMidPieceArgmin
public import LISPowerLaw.Proofs.TagBranching.VervaatOutsidePieces

/-! Rewrite the exterior coordinates of a Vervaat cell using the middle-piece minimum. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

/-- The left exterior coordinate in the middle bridge piece is the minimum location plus the
left exterior displacement divided by the retained interval length. -/
theorem vervaatMidLeftCoord_eq_minimum_shift {f : C(I, ℝ)} {y : ℝ}
    (hgap : fwdHit f y < bwdHit f y)
    (hunique : ∀ s : I, (∀ u : I, f s ≤ f u) → s = firstArgmin f)
    (hsτ : (fwdHit f y : ℝ) < firstArgmin f)
    (hτt : (firstArgmin f : ℝ) < bwdHit f y) (v : I) :
    vervaatMidLeftCoord f y v =
      Set.projIcc 0 1 zero_le_one
        ((firstArgmin
            (⟨midPiece f y, continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩ : C(I, ℝ)) : ℝ) +
          (v : ℝ) / ((bwdHit f y : ℝ) - (fwdHit f y : ℝ))) := by
  let s : I := fwdHit f y
  let t : I := bwdHit f y
  let τ : I := firstArgmin f
  have harg := firstArgmin_midPiece_eq_affine_firstArgmin hgap hunique hsτ hτt
  have hst : (s : ℝ) < (t : ℝ) := hgap
  have hqmem : ((τ : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr (by dsimp [s, τ]; exact le_of_lt hsτ))
        (sub_nonneg.mpr hst.le)
    · exact (div_le_one (sub_pos.mpr hst)).2 (by dsimp [s, t, τ]; linarith [hτt])
  have hqval : ((firstArgmin
      (⟨midPiece f y, continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩ : C(I, ℝ)) : I) : ℝ) =
      ((τ : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ)) := by
    rw [harg]
    exact congrArg (fun x : I => (x : ℝ)) (Set.projIcc_of_mem zero_le_one hqmem)
  unfold vervaatMidLeftCoord
  apply congrArg (Set.projIcc 0 1 zero_le_one)
  calc
    ((τ : ℝ) + (v : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ)) =
        ((τ : ℝ) - (s : ℝ) + (v : ℝ)) / ((t : ℝ) - (s : ℝ)) := by ring
    _ = ((τ : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ)) +
        (v : ℝ) / ((t : ℝ) - (s : ℝ)) := add_div _ _ _
    _ = ((firstArgmin
        (⟨midPiece f y, continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩ : C(I, ℝ)) : I) : ℝ) +
        (v : ℝ) / ((t : ℝ) - (s : ℝ)) := by rw [← hqval]

/-- The right exterior coordinate in the middle bridge piece is the minimum location plus the
right exterior displacement divided by the retained interval length. -/
theorem vervaatMidRightCoord_eq_minimum_shift {f : C(I, ℝ)} {y : ℝ}
    (hgap : fwdHit f y < bwdHit f y)
    (hunique : ∀ s : I, (∀ u : I, f s ≤ f u) → s = firstArgmin f)
    (hsτ : (fwdHit f y : ℝ) < firstArgmin f)
    (hτt : (firstArgmin f : ℝ) < bwdHit f y) (v : I) :
    vervaatMidRightCoord f y v =
      Set.projIcc 0 1 zero_le_one
        ((firstArgmin
            (⟨midPiece f y, continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩ : C(I, ℝ)) : ℝ) +
          ((v : ℝ) - 1) / ((bwdHit f y : ℝ) - (fwdHit f y : ℝ))) := by
  let s : I := fwdHit f y
  let t : I := bwdHit f y
  let τ : I := firstArgmin f
  have harg := firstArgmin_midPiece_eq_affine_firstArgmin hgap hunique hsτ hτt
  have hst : (s : ℝ) < (t : ℝ) := hgap
  have hqmem : ((τ : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr (by dsimp [s, τ]; exact le_of_lt hsτ))
        (sub_nonneg.mpr hst.le)
    · exact (div_le_one (sub_pos.mpr hst)).2 (by dsimp [s, t, τ]; linarith [hτt])
  have hqval : ((firstArgmin
      (⟨midPiece f y, continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩ : C(I, ℝ)) : I) : ℝ) =
      ((τ : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ)) := by
    rw [harg]
    exact congrArg (fun x : I => (x : ℝ)) (Set.projIcc_of_mem zero_le_one hqmem)
  unfold vervaatMidRightCoord
  apply congrArg (Set.projIcc 0 1 zero_le_one)
  calc
    ((τ : ℝ) + (v : ℝ) - 1 - (s : ℝ)) / ((t : ℝ) - (s : ℝ)) =
        ((τ : ℝ) - (s : ℝ) + ((v : ℝ) - 1)) / ((t : ℝ) - (s : ℝ)) := by ring
    _ = ((τ : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ)) +
        ((v : ℝ) - 1) / ((t : ℝ) - (s : ℝ)) := add_div _ _ _
    _ = ((firstArgmin
        (⟨midPiece f y, continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩ : C(I, ℝ)) : I) : ℝ) +
        ((v : ℝ) - 1) / ((t : ℝ) - (s : ℝ)) := by rw [← hqval]

end LISPowerLaw.Proofs.TagBranching

end
