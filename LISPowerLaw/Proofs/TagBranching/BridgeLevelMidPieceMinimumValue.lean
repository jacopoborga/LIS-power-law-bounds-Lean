module

public import LISPowerLaw.Proofs.TagBranching.BridgeLevelMidPieceArgmin

/-! Recover the bridge minimum value from its normalized middle piece. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

/-- The minimum value of the normalized middle piece is the bridge minimum shifted by the
barrier and divided by the square root of the retained interval length. -/
theorem midPiece_at_firstArgmin_eq_scaled_bridge_minimum {f : C(I, ℝ)} {y : ℝ}
    (hgap : fwdHit f y < bwdHit f y)
    (hunique : ∀ s : I, (∀ u : I, f s ≤ f u) → s = firstArgmin f)
    (hsτ : (fwdHit f y : ℝ) < firstArgmin f)
    (hτt : (firstArgmin f : ℝ) < bwdHit f y) :
    midPiece f y
        (firstArgmin
          (⟨midPiece f y, continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩ : C(I, ℝ))) =
      (f (firstArgmin f) + y) /
        Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) := by
  let s : I := fwdHit f y
  let t : I := bwdHit f y
  let τ : I := firstArgmin f
  let G : C(I, ℝ) := ⟨midPiece f y,
    continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩
  let q : I := Set.projIcc 0 1 zero_le_one
    (((τ : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ)))
  have hst : (s : ℝ) < (t : ℝ) := hgap
  have hqmem : ((τ : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr (by dsimp [s, τ]; exact le_of_lt hsτ))
        (sub_nonneg.mpr hst.le)
    · exact (div_le_one (sub_pos.mpr hst)).2 (by
        dsimp [s, t, τ]
        linarith [hτt])
  have hqval : (q : ℝ) =
      ((τ : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ)) := by
    dsimp [q]
    exact congrArg (fun x : I => (x : ℝ))
      (Set.projIcc_of_mem zero_le_one hqmem)
  have hinterp : (1 - (q : ℝ)) * (s : ℝ) + (q : ℝ) * (t : ℝ) = (τ : ℝ) := by
    rw [hqval]
    field_simp [ne_of_gt hst]
    ring
  have harg : firstArgmin G = q :=
    firstArgmin_midPiece_eq_affine_firstArgmin hgap hunique hsτ hτt
  have hproj : Set.projIcc 0 1 zero_le_one
      ((1 - (q : ℝ)) * (s : ℝ) + (q : ℝ) * (t : ℝ)) = τ := by
    rw [hinterp]
    exact Set.projIcc_of_mem zero_le_one τ.property
  change midPiece f y (firstArgmin G) = _
  rw [harg]
  change (f (Set.projIcc 0 1 zero_le_one
      ((1 - (q : ℝ)) * (s : ℝ) + (q : ℝ) * (t : ℝ))) + y) /
      Real.sqrt ((t : ℝ) - (s : ℝ)) = _
  rw [hproj]

/-- On a live Vervaat level, the excursion barrier is the negative square-root-scaled minimum of
the retained normalized middle bridge piece. -/
theorem vervaat_level_eq_neg_sqrt_gap_mul_midPiece_minimum {f : C(I, ℝ)}
    {y h : ℝ} (hgap : fwdHit f y < bwdHit f y)
    (hunique : ∀ s : I, (∀ u : I, f s ≤ f u) → s = firstArgmin f)
    (hsτ : (fwdHit f y : ℝ) < firstArgmin f)
    (hτt : (firstArgmin f : ℝ) < bwdHit f y)
    (hlevel : h + f (firstArgmin f) = -y) :
    h = -Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) *
      midPiece f y
        (firstArgmin
          (⟨midPiece f y, continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩ : C(I, ℝ))) := by
  have hvalue := midPiece_at_firstArgmin_eq_scaled_bridge_minimum
    hgap hunique hsτ hτt
  have hroot : Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (sub_pos.mpr hgap))
  calc
    h = -(f (firstArgmin f) + y) := by linarith [hlevel]
    _ = -Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) *
        ((f (firstArgmin f) + y) /
          Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ))) := by
          field_simp
    _ = -Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) *
        midPiece f y
          (firstArgmin
            (⟨midPiece f y, continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩ : C(I, ℝ))) := by
          rw [← hvalue]

end LISPowerLaw.Proofs.TagBranching

end
