module

public import LISPowerLaw.Proofs.TagBranching.BridgeLevelRawSplitTest
public import LISPowerLaw.Proofs.TagBranching.BridgeLevelSplitFromRaw
public import LISPowerLaw.Proofs.TagBranching.StoppedRationalHit
public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.StoppedAssembly

/-! Identify rational hit clocks of continuous bridge pieces with their exact durations. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

/-- Rational sampling of a forward stopped bridge piece returns the exact first-hit duration. -/
theorem rationalHitBelowNN_fwdPiece_eq_fwdHit {f : C(I, ℝ)} {y : ℝ}
    (hHit : {t : I | f t ≤ -y}.Nonempty) (hstart : -y < f 0) :
    rationalHitBelowNN (fwdPiece f y) y = Real.toNNReal (fwdHit f y : ℝ) := by
  let τ : ℝ≥0 := Real.toNNReal (fwdHit f y : ℝ)
  have hτcoe : (τ : ℝ) = (fwdHit f y : ℝ) :=
    Real.coe_toNNReal _ (fwdHit f y).property.1
  have hτlevel : fwdPiece f y τ = -y :=
    fwdPiece_eq_level_of_hit_le hHit hstart (by rw [hτcoe])
  have hpieceHit : {s : ℝ≥0 | fwdPiece f y s ≤ -y}.Nonempty := ⟨τ, hτlevel.le⟩
  have hfirst : ∀ s : ℝ≥0, fwdPiece f y s ≤ -y →
      (fwdHit f y : ℝ) ≤ (s : ℝ) := by
    intro s hs
    let v : I := ⟨min (s : ℝ) (fwdHit f y : ℝ),
      ⟨le_min (NNReal.coe_nonneg s) (fwdHit f y).property.1,
        (min_le_right _ _).trans (fwdHit f y).property.2⟩⟩
    have hproj : Set.projIcc 0 1 zero_le_one
        (min (s : ℝ) (fwdHit f y : ℝ)) = v :=
      Set.projIcc_of_mem zero_le_one v.property
    have hfv : f v ≤ -y := by
      change f (Set.projIcc 0 1 zero_le_one
        (min (s : ℝ) (fwdHit f y : ℝ))) ≤ -y at hs
      rw [hproj] at hs
      exact hs
    have hτv := fwdHit_le_of_mem hfv
    have hτvR : (fwdHit f y : ℝ) ≤ (v : ℝ) := by exact_mod_cast hτv
    have hvs : (v : ℝ) ≤ (s : ℝ) := by
      change min (s : ℝ) (fwdHit f y : ℝ) ≤ (s : ℝ)
      exact min_le_left _ _
    exact hτvR.trans hvs
  have hhitEq : hitBelow (fwdPiece f y) y = τ := by
    apply le_antisymm
    · exact hitBelow_le_of_mem hτlevel.le
    · have hhit := hitBelow_spec
        (LISPowerLaw.Proofs.BridgeDecomp.continuous_fwdPiece f y) hpieceHit
      have hτhit : (fwdHit f y : ℝ) ≤ (hitBelow (fwdPiece f y) y : ℝ) :=
        hfirst _ hhit
      have hτhit' : (τ : ℝ) ≤ (hitBelow (fwdPiece f y) y : ℝ) := by
        rw [hτcoe]
        exact hτhit
      exact_mod_cast hτhit'
  have htail : ∀ s : ℝ≥0, hitBelow (fwdPiece f y) y ≤ s →
      fwdPiece f y s ≤ -y := by
    intro s hs
    have hτs : τ ≤ s := by rw [← hhitEq]; exact hs
    have hτsR : (fwdHit f y : ℝ) ≤ (s : ℝ) := by
      rw [← hτcoe]
      exact_mod_cast hτs
    rw [fwdPiece_eq_level_of_hit_le hHit hstart hτsR]
  have hrat := rationalHitBelow_eq_hitBelow_of_tail htail
  change (rationalHitBelow (fwdPiece f y) y).toNNReal = τ
  rw [hrat, hhitEq]
  simp [τ]

/-- Rational sampling of a backward stopped bridge piece returns the duration from the right
endpoint to the last hit. -/
theorem rationalHitBelowNN_bwdPiece_eq_duration {f : C(I, ℝ)} {y : ℝ}
    (hHit : {t : I | f t ≤ -y}.Nonempty) (hend : -y < f 1) :
    rationalHitBelowNN (bwdPiece f y) y =
      Real.toNNReal (1 - (bwdHit f y : ℝ)) := by
  rw [← LISPowerLaw.Proofs.BridgeDecomp.HitSplit.reverse_piece]
  have hrevHit : {t : I | (reversePath f) t ≤ -y}.Nonempty := by
    obtain ⟨t, ht⟩ := hHit
    refine ⟨reversePoint t, ?_⟩
    change f (reversePoint (reversePoint t)) ≤ -y
    simpa [reversePoint_involutive] using ht
  have hrevStart : -y < (reversePath f) 0 := by
    simpa [reversePath, reversePoint] using hend
  rw [rationalHitBelowNN_fwdPiece_eq_fwdHit hrevHit hrevStart]
  rw [bwdHit_eq_reverse_fwdHit]
  simp [reversePoint]

/-- On a live bridge level, rationally reconstructed piece durations recover the exact split
child pair. -/
theorem rationalRawSplit_bridgePieces_eq_bridgeLevelSplitPair {f : C(I, ℝ)} {y : ℝ}
    (hgap : fwdHit f y < bwdHit f y)
    (hstart : -y < f 0) (hend : -y < f 1) :
    rationalRawSplit y (fwdPiece f y, bwdPiece f y) = bridgeLevelSplitPair f y := by
  obtain ⟨s, t, hs, _, _⟩ := (fwdHit_lt_bwdHit_iff_two_hits).mp hgap
  have hHit : {u : I | f u ≤ -y}.Nonempty := ⟨s, hs⟩
  rw [rationalRawSplit, rationalHitBelowNN_fwdPiece_eq_fwdHit hHit hstart,
    rationalHitBelowNN_bwdPiece_eq_duration hHit hend]
  exact (bridgeLevelSplitPair_eq_rawStoppedSplitPair f y).symm

end LISPowerLaw.Proofs.TagBranching

end
