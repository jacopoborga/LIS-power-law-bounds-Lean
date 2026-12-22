module

public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.Core
public import LISPowerLaw.Proofs.LawTransfer.ExcursionLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp
/-- Indices strictly between the initial and terminal dyadic grid points. -/
abbrev InteriorDyadicIndex (n : ℕ) :=
  {i : Fin (2 ^ n + 1) // 0 < i.val ∧ i.val < 2 ^ n}

/-- The previous grid time expressed relative to the current interior grid time. -/
noncomputable def dyadicCellRelativeTime (n : ℕ) (i : InteriorDyadicIndex n) : ℝ≥0 :=
  ((i.val.val - 1 : ℕ) : ℝ≥0) / (i.val.val : ℝ≥0)

/-- The relative previous grid time lies strictly between zero and one. -/
theorem dyadicCellRelativeTime_mem (n : ℕ) (i : InteriorDyadicIndex n) :
    0 ≤ dyadicCellRelativeTime n i ∧ dyadicCellRelativeTime n i < 1 := by
  have hk0 : 0 < i.val.val := i.property.1
  have hkR : 0 < (i.val.val : ℝ) := by exact_mod_cast hk0
  constructor
  · exact NNReal.coe_nonneg _
  · apply NNReal.coe_lt_coe.mp
    change ((i.val.val - 1 : ℕ) : ℝ) / (i.val.val : ℝ) < 1
    rw [div_lt_one hkR]
    exact_mod_cast (Nat.sub_lt hk0 (by omega))

/-- Each noninitial interior dyadic first-hit fiber is the corresponding cell of the normalized
preterminal path. -/
theorem dyadicInteriorIndex_fiber_iff_preterminalFirstHitCell {n : ℕ} {y : ℝ}
    {f : C(I, ℝ)} (i : InteriorDyadicIndex n) :
    dyadicFwdHitIndexNat n y f = i.val.val ↔
      normalizedPreterminalPath f (dyadicGridTimeNN n i.val.val)
        (dyadicGridTimeNN_le_one (Nat.le_of_lt i.property.2)) ∈
        preterminalFirstHitCell
          ⟨(dyadicCellRelativeTime n i : ℝ),
            ⟨NNReal.coe_nonneg _, by exact_mod_cast
              (dyadicCellRelativeTime_mem n i).2.le⟩⟩ y := by
  by_cases hk1 : 1 < i.val.val
  · simpa [dyadicCellRelativeTime] using
      (dyadicFwdHitIndexNat_fiber_iff_preterminalFirstHitCell
        (hk1 := hk1) (hk := i.property.2) (y := y) (f := f))
  · have hval : i.val.val = 1 := by omega
    simpa [dyadicCellRelativeTime, hval] using
      (dyadicFwdHitIndexNat_one_fiber_iff_preterminalFirstHitCell
        (n := n) (y := y) (f := f) (by omega))

/-- The normalized prefix and its first-hit cell at a nonterminal dyadic index. -/
noncomputable def dyadicInteriorPreterminalPath (n : ℕ) (i : InteriorDyadicIndex n)
    (f : C(I, ℝ)) : C(I, ℝ) :=
  normalizedPreterminalPath f (dyadicGridTimeNN n i.val.val)
    (dyadicGridTimeNN_le_one (Nat.le_of_lt i.property.2))

noncomputable def dyadicInteriorPreterminalCell (n : ℕ) (y : ℝ)
    (i : InteriorDyadicIndex n) : Set C(I, ℝ) :=
  preterminalFirstHitCell
    ⟨(dyadicCellRelativeTime n i : ℝ),
      ⟨NNReal.coe_nonneg _, by exact_mod_cast (dyadicCellRelativeTime_mem n i).2.le⟩⟩ y

/-- The preterminal cell is exactly the fiber of its dyadic first-hit index. -/
theorem dyadicInteriorPreterminalCell_iff_index {n : ℕ} {y : ℝ}
    {f : C(I, ℝ)} (i : InteriorDyadicIndex n) :
    dyadicInteriorPreterminalPath n i f ∈ dyadicInteriorPreterminalCell n y i ↔
      dyadicFwdHitIndexNat n y f = i.val.val := by
  simpa [dyadicInteriorPreterminalPath, dyadicInteriorPreterminalCell] using
    (dyadicInteriorIndex_fiber_iff_preterminalFirstHitCell
      (i := i) (y := y) (f := f)).symm
/-- A path starting strictly above the barrier has a strictly positive first-hit time. -/
theorem fwdHit_pos_of_start_above {f : C(I, ℝ)} {y : ℝ}
    (hstart : -y < f 0) : 0 < fwdHit f y := by
  by_contra hpos
  have hle : fwdHit f y ≤ (0 : I) := le_of_not_gt hpos
  obtain ⟨t, ht, hft⟩ :=
    (fwdHit_le_iff_exists_of_lt_one (a := (0 : I)) (by norm_num)).mp hle
  have ht0 : t = 0 := le_antisymm ht t.property.1
  subst t
  exact (not_le_of_gt hstart) hft

/-- A path ending strictly above the barrier has a last-hit time strictly before one. -/
theorem bwdHit_lt_one_of_end_above {f : C(I, ℝ)} {y : ℝ}
    (hend : -y < f 1) : bwdHit f y < 1 := by
  have hstartRev : -y < reversePath f 0 := by
    simpa [reversePath, reversePoint] using hend
  rw [bwdHit_eq_reverse_fwdHit]
  apply Subtype.coe_lt_coe.mpr
  change 1 - (fwdHit (reversePath f) y : ℝ) < 1
  have hpos := fwdHit_pos_of_start_above hstartRev
  exact sub_lt_self _ (by exact_mod_cast hpos)
/-- The dyadic forward time is strictly before one exactly when its index is not terminal. -/
theorem dyadicForwardHitTime_lt_one_iff_index_lt_grid (n : ℕ) (y : ℝ)
    (f : C(I, ℝ)) :
    (dyadicForwardHitTime n y f : ℝ) < 1 ↔ dyadicFwdHitIndexNat n y f < 2 ^ n := by
  rw [dyadicForwardHitTime, dyadicStoppingTime_eq_grid]
  change ((dyadicGridTimeNN n (dyadicFwdHitIndexNat n y f) : ℝ)) < 1 ↔ _
  simp only [dyadicGridTimeNN, NNReal.coe_div, NNReal.coe_pow]
  rw [div_lt_one (by positivity)]
  exact_mod_cast (show dyadicFwdHitIndexNat n y f < 2 ^ n ↔
    dyadicFwdHitIndexNat n y f < 2 ^ n from Iff.rfl)
/-- A positive first-hit time always has a positive dyadic first-hit index. -/
theorem dyadicFwdHitIndexNat_pos_of_fwdHit_pos {n : ℕ} {y : ℝ}
    {f : C(I, ℝ)} (hτ : 0 < fwdHit f y) : 0 < dyadicFwdHitIndexNat n y f := by
  have htime : (fwdHit f y : ℝ) ≤ (dyadicForwardHitTime n y f : ℝ) := by
    have happrox : dyadicForwardHitTime n y f =
        dyadicUpperApproxNN n (Real.toNNReal (fwdHit f y : ℝ)) := by
      exact dyadicStoppingTime_eq_upperApproxNN n y f
    have hraw := (dyadicUpperApprox_bounds n (Real.toNNReal (fwdHit f y : ℝ))).1
    have hleft : (fwdHit f y : ℝ) ≤
        dyadicUpperApprox n (Real.toNNReal (fwdHit f y : ℝ)) := by
      simpa only [Real.coe_toNNReal _ (fwdHit f y).property.1] using hraw
    rw [happrox, dyadicUpperApproxNN]
    change (fwdHit f y : ℝ) ≤
      (Real.toNNReal (dyadicUpperApprox n (Real.toNNReal (fwdHit f y : ℝ))) : ℝ)
    rw [Real.coe_toNNReal _ (by
      unfold dyadicUpperApprox
      positivity)]
    exact hleft
  by_contra hidx
  have hzero : dyadicFwdHitIndexNat n y f = 0 := by omega
  have htimezero : (dyadicForwardHitTime n y f : ℝ) = 0 := by
    simp [dyadicForwardHitTime, dyadicStoppingTime_eq_grid,
      dyadicGridTimeNN, hzero]
  rw [htimezero] at htime
  exact (not_le_of_gt hτ) htime
end LISPowerLaw.Proofs.BridgeDecomp

end
