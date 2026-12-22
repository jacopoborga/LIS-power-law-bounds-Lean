module

public import LISPowerLaw.Proofs.TagBranching.BridgeLevelMidPieceMinimumValue

/-! Recover the Vervaat cell endpoints from the normalized middle-piece minimum. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

/-- The Vervaat cell endpoints are determined by the duration of the split child and the
minimum location of the retained middle bridge piece. -/
theorem vervaatCell_endpoints_eq_middle_minimum_coordinates {f : C(I, ℝ)}
    {y h : ℝ} (hend : f 0 = f 1)
    (hlevel : h + f (firstArgmin f) = -y)
    (hmin : f (firstArgmin f) < -y)
    (hstart : -y < f 0) (hendLevel : -y < f 1)
    (hs0 : 0 < (fwdHit f y : ℝ))
    (hsτ : (fwdHit f y : ℝ) < firstArgmin f)
    (hτt : (firstArgmin f : ℝ) < bwdHit f y)
    (ht1 : (bwdHit f y : ℝ) < 1)
    (hgap : fwdHit f y < bwdHit f y)
    (hunique : ∀ s : I, (∀ u : I, f s ≤ f u) → s = firstArgmin f) :
    cellLo
        (⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩ : C(I, ℝ))
        (unitInterval.symm (firstArgmin f)) h =
        (1 - (((firstArgmin
          (⟨midPiece f y, continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩ : C(I, ℝ)) : I) : ℝ))) *
          ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) ∧
    cellHi
        (⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩ : C(I, ℝ))
        (unitInterval.symm (firstArgmin f)) h =
        1 - (((firstArgmin
          (⟨midPiece f y, continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩ : C(I, ℝ)) : I) : ℝ)) *
          ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) := by
  let τ : I := firstArgmin f
  let s : I := fwdHit f y
  let t : I := bwdHit f y
  let V : C(I, ℝ) := ⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩
  let T : I := unitInterval.symm (firstArgmin f)
  obtain ⟨a, b, hcell, ha, hb⟩ := vervaatCell_eq_Ioo_fwdBwdHits
    hend hlevel hmin hstart hendLevel hs0 hsτ hτt ht1
  have habReal : (a : ℝ) < (b : ℝ) := by
    rw [ha, hb]
    nlinarith [hs0, ht1]
  have hab : a < b := by exact_mod_cast habReal
  have hends := cellEndpoints_eq_of_eq_Ioo hab hcell
  have harg := firstArgmin_midPiece_eq_affine_firstArgmin hgap hunique hsτ hτt
  have hargval : ((firstArgmin
      (⟨midPiece f y, continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩ : C(I, ℝ)) : I) : ℝ) =
      ((τ : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ)) := by
    rw [harg]
    have hmem : ((τ : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (sub_nonneg.mpr (by dsimp [s, τ]; exact le_of_lt hsτ))
          (sub_nonneg.mpr (by exact_mod_cast hgap.le))
      · exact (div_le_one (sub_pos.mpr (by exact_mod_cast hgap))).2 (by
          dsimp [s, t, τ]
          linarith [hτt])
    exact congrArg (fun x : I => (x : ℝ))
      (Set.projIcc_of_mem zero_le_one hmem)
  have hτcoord : (τ : ℝ) - (s : ℝ) =
      ((firstArgmin
        (⟨midPiece f y, continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩ : C(I, ℝ)) : I) : ℝ) *
        ((t : ℝ) - (s : ℝ)) := by
    rw [hargval]
    rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr (by exact_mod_cast hgap)))]
  constructor
  · change cellLo V T h = _
    rw [hends.1, ha]
    change (t : ℝ) - (τ : ℝ) =
      (1 - (((firstArgmin
        (⟨midPiece f y, continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩ : C(I, ℝ)) : I) : ℝ))) *
        ((t : ℝ) - (s : ℝ))
    rw [show (t : ℝ) - (τ : ℝ) =
      ((t : ℝ) - (s : ℝ)) - ((τ : ℝ) - (s : ℝ)) by ring, hτcoord]
    ring
  · change cellHi V T h = _
    rw [hends.2, hb]
    change 1 + (s : ℝ) - (τ : ℝ) =
      1 - (((firstArgmin
        (⟨midPiece f y, continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩ : C(I, ℝ)) : I) : ℝ)) *
        ((t : ℝ) - (s : ℝ))
    rw [show 1 + (s : ℝ) - (τ : ℝ) =
      1 - ((τ : ℝ) - (s : ℝ)) by ring, hτcoord]

end LISPowerLaw.Proofs.TagBranching

end
