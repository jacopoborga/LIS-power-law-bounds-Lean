module

public import LISPowerLaw.Proofs.TagBranching.BridgeLevelCellCoordinates
public import LISPowerLaw.Proofs.BridgeDecomp.TwoSided

/-! Recover the bridge minimum's location from its normalized middle piece. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

/-- The unique minimum of a bridge restricted and linearly normalized to its two level hits is
the affine image of the bridge's minimum location. -/
theorem firstArgmin_midPiece_eq_affine_firstArgmin {f : C(I, ℝ)} {y : ℝ}
    (hgap : fwdHit f y < bwdHit f y)
    (hunique : ∀ s : I, (∀ u : I, f s ≤ f u) → s = firstArgmin f)
    (hsτ : (fwdHit f y : ℝ) < firstArgmin f)
    (hτt : (firstArgmin f : ℝ) < bwdHit f y) :
    firstArgmin
      (⟨midPiece f y, continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩ : C(I, ℝ)) =
      Set.projIcc 0 1 zero_le_one
        (((firstArgmin f : ℝ) - (fwdHit f y : ℝ)) /
          ((bwdHit f y : ℝ) - (fwdHit f y : ℝ))) := by
  let s : I := fwdHit f y
  let t : I := bwdHit f y
  let τ : I := firstArgmin f
  let G : C(I, ℝ) := ⟨midPiece f y,
    continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩
  let q : I := Set.projIcc 0 1 zero_le_one
    (((τ : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ)))
  have hst : (s : ℝ) < (t : ℝ) := hgap
  have hτs : (s : ℝ) < (τ : ℝ) := hsτ
  have htτ : (τ : ℝ) < (t : ℝ) := hτt
  have hqmem : ((τ : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hτs.le) (sub_nonneg.mpr hst.le)
    · exact (div_le_one (sub_pos.mpr hst)).2 (sub_le_sub_right htτ.le _)
  have hqval : (q : ℝ) =
      ((τ : ℝ) - (s : ℝ)) / ((t : ℝ) - (s : ℝ)) := by
    dsimp [q]
    exact congrArg (fun x : I => (x : ℝ))
      (Set.projIcc_of_mem zero_le_one hqmem)
  have htime (u : I) :
      (1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · nlinarith [s.property.1, t.property.1, u.property.1, u.property.2]
    · nlinarith [s.property.2, t.property.2, u.property.1, u.property.2]
  have htimeq : (1 - (q : ℝ)) * (s : ℝ) + (q : ℝ) * (t : ℝ) = (τ : ℝ) := by
    rw [hqval]
    field_simp [ne_of_gt hst]
    ring
  have hminq : ∀ u : I, G q ≤ G u := by
    intro u
    have hqu : (1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := htime u
    have hqproj : Set.projIcc 0 1 zero_le_one
        ((1 - (q : ℝ)) * (s : ℝ) + (q : ℝ) * (t : ℝ)) = τ := by
      rw [htimeq]
      exact Set.projIcc_of_mem zero_le_one τ.property
    have huproj : Set.projIcc 0 1 zero_le_one
        ((1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ)) =
          ⟨(1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ), hqu⟩ :=
      Set.projIcc_of_mem zero_le_one hqu
    have hbase : f τ ≤ f ⟨(1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ), hqu⟩ :=
      firstArgmin_spec f _
    have hden : 0 < Real.sqrt ((t : ℝ) - (s : ℝ)) :=
      Real.sqrt_pos.2 (sub_pos.mpr hst)
    change (f (Set.projIcc 0 1 zero_le_one
      ((1 - (q : ℝ)) * (s : ℝ) + (q : ℝ) * (t : ℝ))) + y) /
        Real.sqrt ((t : ℝ) - (s : ℝ)) ≤
      (f (Set.projIcc 0 1 zero_le_one
        ((1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ))) + y) /
        Real.sqrt ((t : ℝ) - (s : ℝ))
    rw [hqproj, huproj]
    exact (div_le_div_iff_of_pos_right hden).2 (by linarith)
  have hminAt : G (firstArgmin G) = G q := by
    apply le_antisymm
    · exact firstArgmin_spec G q
    · exact hminq (firstArgmin G)
  have htimeArg :
      (1 - ((firstArgmin G : I) : ℝ)) * (s : ℝ) +
        ((firstArgmin G : I) : ℝ) * (t : ℝ) = (τ : ℝ) := by
    have hargmem : ((1 - ((firstArgmin G : I) : ℝ)) * (s : ℝ) +
        ((firstArgmin G : I) : ℝ) * (t : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      htime (firstArgmin G)
    have hargproj := Set.projIcc_of_mem zero_le_one hargmem
    have hqproj := Set.projIcc_of_mem zero_le_one hqmem
    have heq : f ⟨(1 - ((firstArgmin G : I) : ℝ)) * (s : ℝ) +
        ((firstArgmin G : I) : ℝ) * (t : ℝ), hargmem⟩ = f τ := by
      have h := hminAt
      change (f (Set.projIcc 0 1 zero_le_one
          ((1 - ((firstArgmin G : I) : ℝ)) * (s : ℝ) +
            ((firstArgmin G : I) : ℝ) * (t : ℝ))) + y) /
            Real.sqrt ((t : ℝ) - (s : ℝ)) =
        (f (Set.projIcc 0 1 zero_le_one
          ((1 - (q : ℝ)) * (s : ℝ) + (q : ℝ) * (t : ℝ))) + y) /
            Real.sqrt ((t : ℝ) - (s : ℝ)) at h
      rw [htimeq, Set.projIcc_of_mem zero_le_one τ.property,
        hargproj] at h
      have hmul := (div_eq_div_iff
        (ne_of_gt (Real.sqrt_pos.2 (sub_pos.mpr hst)))
        (ne_of_gt (Real.sqrt_pos.2 (sub_pos.mpr hst)))).mp h
      have hcancel := mul_right_cancel₀
        (ne_of_gt (Real.sqrt_pos.2 (sub_pos.mpr hst))) hmul
      linarith
    have hargMin : ∀ v : I, f ⟨(1 - ((firstArgmin G : I) : ℝ)) * (s : ℝ) +
        ((firstArgmin G : I) : ℝ) * (t : ℝ), hargmem⟩ ≤ f v := by
      intro v
      simpa [heq] using (firstArgmin_spec f v)
    have hargEqτ : ⟨(1 - ((firstArgmin G : I) : ℝ)) * (s : ℝ) +
        ((firstArgmin G : I) : ℝ) * (t : ℝ), hargmem⟩ = τ :=
      hunique _ (by simpa [heq] using hargMin)
    exact congrArg (fun x : I => (x : ℝ)) hargEqτ
  have hqeq : firstArgmin G = q := by
    apply Subtype.ext
    have hlin : (firstArgmin G : ℝ) = (q : ℝ) := by
      nlinarith [htimeArg, htimeq]
    exact hlin
  simpa [G, q] using hqeq

end LISPowerLaw.Proofs.TagBranching

end
