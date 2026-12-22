module

public import LISPowerLaw.Proofs.TagBranching.VervaatTag

/-! Pointwise splitting of a Vervaat child along the two bridge hit pieces. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

open LISPowerLaw.Proofs.BridgeDecomp

/-- Time in the backward bridge piece corresponding to a child coordinate. -/
noncomputable def childBackwardTime (t : I) (L : ℝ) (u : I) : ℝ≥0 :=
  ⟨max 0 (1 - (t : ℝ) - (u : ℝ) * L), le_max_left _ _⟩

/-- Time in the forward bridge piece corresponding to a child coordinate. -/
noncomputable def childForwardTime (t : I) (L : ℝ) (u : I) : ℝ≥0 :=
  ⟨max 0 ((u : ℝ) * L - (1 - (t : ℝ))), le_max_left _ _⟩

/-- The Vervaat child is the two stopped bridge pieces joined at the cyclic seam and normalized
by the square root of their total duration. -/
theorem vervaatCell_childPath_eq_splitPieces {f : C(I, ℝ)}
    (hend : f 0 = f 1) {y h : ℝ}
    (hlevel : h + f (firstArgmin f) = -y)
    (hmin : f (firstArgmin f) < -y)
    (hstart : -y < f 0) (hendLevel : -y < f 1)
    (hs0 : 0 < (fwdHit f y : ℝ))
    (hsτ : (fwdHit f y : ℝ) < firstArgmin f)
    (hτt : (firstArgmin f : ℝ) < bwdHit f y)
    (ht1 : (bwdHit f y : ℝ) < 1) (u : I) :
    childPath
      (⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩ : C(I, ℝ))
      (unitInterval.symm (firstArgmin f)) h u =
      if (u : ℝ) < (1 - (bwdHit f y : ℝ)) /
          (1 + (fwdHit f y : ℝ) - (bwdHit f y : ℝ)) then
        (bwdPiece f y (childBackwardTime (bwdHit f y)
          (1 + (fwdHit f y : ℝ) - (bwdHit f y : ℝ)) u) + y) /
          Real.sqrt (1 + (fwdHit f y : ℝ) - (bwdHit f y : ℝ))
      else
        (fwdPiece f y (childForwardTime (bwdHit f y)
          (1 + (fwdHit f y : ℝ) - (bwdHit f y : ℝ)) u) + y) /
          Real.sqrt (1 + (fwdHit f y : ℝ) - (bwdHit f y : ℝ)) := by
  let τ : I := firstArgmin f
  let s : I := fwdHit f y
  let t : I := bwdHit f y
  let L : ℝ := 1 + (s : ℝ) - (t : ℝ)
  let V : C(I, ℝ) := ⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩
  have hL : 0 < L := by dsimp [L, s, t]; linarith [hs0, ht1]
  have hLeft : 0 < (t : ℝ) - τ := by dsimp [t, τ]; linarith [hτt]
  have hRight : 1 + (s : ℝ) - τ < 1 := by dsimp [s, τ]; linarith [hsτ]
  have hInterp : ∀ u : I,
      (1 - (u : ℝ)) * ((t : ℝ) - τ) + (u : ℝ) * (1 + (s : ℝ) - τ) ∈ Set.Icc 0 1 := by
    intro u
    have hu0 : 0 ≤ (u : ℝ) := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    constructor
    · nlinarith [hLeft]
    · nlinarith [hRight]
  have hChild := vervaatCell_childPath_eq_cyclicBridge
    hend hlevel hmin hstart hendLevel hs0 hsτ hτt ht1 u
  rw [hChild]
  change
    (f (BridgeLaw.cyclicPoint τ
      (Set.projIcc 0 1 zero_le_one
        ((1 - (u : ℝ)) * ((t : ℝ) - τ) + (u : ℝ) * (1 + (s : ℝ) - τ)))) + y) /
      Real.sqrt (1 + (s : ℝ) - (t : ℝ)) = _
  have hprojSubtype : Set.projIcc 0 1 zero_le_one
      ((1 - (u : ℝ)) * ((t : ℝ) - τ) + (u : ℝ) * (1 + (s : ℝ) - τ)) =
      ⟨(1 - (u : ℝ)) * ((t : ℝ) - τ) + (u : ℝ) * (1 + (s : ℝ) - τ),
        hInterp u⟩ := Set.projIcc_of_mem zero_le_one (hInterp u)
  rw [hprojSubtype]
  let q : ℝ := (t : ℝ) + (u : ℝ) * L
  have hq : (τ : ℝ) +
      ((1 - (u : ℝ)) * ((t : ℝ) - τ) + (u : ℝ) * (1 + (s : ℝ) - τ)) = q := by
    dsimp [q, L]
    ring
  by_cases hu : (u : ℝ) < (1 - (t : ℝ)) / L
  · have hq1 : q < 1 := by
      dsimp [q]
      rw [lt_div_iff₀ hL] at hu
      nlinarith [hu]
    have hq0 : (t : ℝ) ≤ q := by dsimp [q]; nlinarith [u.2.1, hL]
    have hcyc : BridgeLaw.cyclicPoint τ
        ⟨(1 - (u : ℝ)) * ((t : ℝ) - τ) + (u : ℝ) * (1 + (s : ℝ) - τ),
          hInterp u⟩ = ⟨q, ⟨by linarith [t.2.1], le_of_lt hq1⟩⟩ := by
      apply Subtype.ext
      rw [bridgeCyclicPoint_eq_add]
      · exact hq
      · rw [hq]
        exact hq1
    rw [ite_eq_left hu, hcyc]
    have hBack : childBackwardTime t L u =
        (⟨1 - q, sub_nonneg.mpr (le_of_lt hq1)⟩ : ℝ≥0) := by
      change (⟨max 0 (1 - (t : ℝ) - (u : ℝ) * L), le_max_left _ _⟩ : ℝ≥0) = _
      apply Nonneg.ext
      change max 0 (1 - (t : ℝ) - (u : ℝ) * L) = 1 - q
      have htime : 1 - (t : ℝ) - (u : ℝ) * L = 1 - q := by
        dsimp [q]
        ring
      rw [htime, max_eq_right (sub_nonneg.mpr (le_of_lt hq1))]
    have hBackVal : (childBackwardTime t L u : ℝ) = 1 - q :=
      congrArg (fun x : ℝ≥0 => (x : ℝ)) hBack
    simp only [bwdPiece]
    rw [hBackVal]
    have htime : 1 - (1 - q) = q := by ring
    rw [htime, max_eq_left hq0]
    have hprojq : Set.projIcc 0 1 zero_le_one q =
        (⟨q, ⟨by linarith [t.2.1], le_of_lt hq1⟩⟩ : I) := by
      exact Set.projIcc_of_mem zero_le_one ⟨by linarith [t.2.1], le_of_lt hq1⟩
    rw [hprojq]
  · have hu' : (1 - (t : ℝ)) / L ≤ (u : ℝ) := le_of_not_gt hu
    have hq1 : 1 ≤ q := by
      dsimp [q]
      rw [div_le_iff₀ hL] at hu'
      nlinarith [hu']
    have hq2 : q - 1 ≤ (s : ℝ) := by
      dsimp [q, L]
      nlinarith [u.2.2]
    have hq0 : 0 ≤ q - 1 := sub_nonneg.mpr hq1
    have hcyc : BridgeLaw.cyclicPoint τ
        ⟨(1 - (u : ℝ)) * ((t : ℝ) - τ) + (u : ℝ) * (1 + (s : ℝ) - τ),
          hInterp u⟩ = ⟨q - 1, ⟨hq0, by linarith [u.2.2, hq2]⟩⟩ := by
      have hsum : 1 ≤ (τ : ℝ) +
          ((1 - (u : ℝ)) * ((t : ℝ) - τ) + (u : ℝ) * (1 + (s : ℝ) - τ)) := by
        rw [hq]
        exact hq1
      calc
        BridgeLaw.cyclicPoint τ
            ⟨(1 - (u : ℝ)) * ((t : ℝ) - τ) + (u : ℝ) * (1 + (s : ℝ) - τ),
              hInterp u⟩ =
            ⟨(τ : ℝ) + ((1 - (u : ℝ)) * ((t : ℝ) - τ) +
              (u : ℝ) * (1 + (s : ℝ) - τ)) - 1, by
                constructor
                · linarith [hsum]
                · calc
                    (τ : ℝ) + ((1 - (u : ℝ)) * ((t : ℝ) - τ) +
                        (u : ℝ) * (1 + (s : ℝ) - τ)) - 1 = q - 1 := by rw [hq]
                    _ ≤ (s : ℝ) := hq2
                    _ ≤ 1 := s.2.2⟩ :=
          @bridgeCyclicPoint_eq_sub_one τ
            ⟨(1 - (u : ℝ)) * ((t : ℝ) - τ) + (u : ℝ) * (1 + (s : ℝ) - τ),
              hInterp u⟩ hsum
        _ = ⟨q - 1, ⟨hq0, by linarith [u.2.2, hq2]⟩⟩ := by
          apply Subtype.ext
          exact congrArg (fun x : ℝ => x - 1) hq
    have huTarget : ¬ (u : ℝ) <
        (1 - (bwdHit f y : ℝ)) / (1 + (fwdHit f y : ℝ) - (bwdHit f y : ℝ)) := by
      simpa [s, t, L] using hu
    rw [ite_eq_right huTarget, hcyc]
    have hFront : childForwardTime t L u =
        (⟨q - 1, hq0⟩ : ℝ≥0) := by
      change (⟨max 0 ((u : ℝ) * L - (1 - (t : ℝ))), le_max_left _ _⟩ : ℝ≥0) = _
      apply Nonneg.ext
      change max 0 ((u : ℝ) * L - (1 - (t : ℝ))) = q - 1
      have htime : (u : ℝ) * L - (1 - (t : ℝ)) = q - 1 := by
        dsimp [q]
        ring
      rw [htime, max_eq_right hq0]
    have hFrontVal : (childForwardTime t L u : ℝ) = q - 1 :=
      congrArg (fun x : ℝ≥0 => (x : ℝ)) hFront
    simp only [fwdPiece]
    rw [hFrontVal]
    have htime : min (q - 1) (s : ℝ) = q - 1 := min_eq_left hq2
    rw [htime]
    have hprojq : Set.projIcc 0 1 zero_le_one (q - 1) =
        (⟨q - 1, ⟨hq0, by linarith [u.2.2, hq2]⟩⟩ : I) := by
      exact Set.projIcc_of_mem zero_le_one ⟨hq0, by linarith [u.2.2, hq2]⟩
    rw [hprojq]
end LISPowerLaw.Proofs.TagBranching

end
