module

public import LISPowerLaw.Proofs.BridgeDecomp.StoppingAdapted

/-! Dyadic approximation of both endpoints of the two-sided hit interval. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp

/-- Dyadic upper approximation to the first hit time on the unit interval. -/
noncomputable def dyadicForwardHitTime (n : ℕ) (y : ℝ) (f : C(I, ℝ)) : ℝ≥0 :=
  dyadicStoppingTime n
    ⟨dyadicFwdHitIndexNat n y f,
      Nat.lt_succ_of_le (dyadicFwdHitIndexNat_le_grid n y f)⟩
/-- The reversed dyadic first-hit times converge, after reversing time, to the last hit of the
original path. -/
theorem tendsto_reverse_dyadic_bwdHitTime (y : ℝ) (f : C(I, ℝ)) :
    Tendsto
      (fun n => 1 - (dyadicStoppingTime n
        ⟨dyadicFwdHitIndexNat n y (reversePath f),
          Nat.lt_succ_of_le
            (dyadicFwdHitIndexNat_le_grid n y (reversePath f))⟩ : ℝ))
      atTop (nhds (bwdHit f y : ℝ)) := by
  let g := reversePath f
  let i : (n : ℕ) → Fin (2 ^ n + 1) := fun n =>
    ⟨dyadicFwdHitIndexNat n y g,
      Nat.lt_succ_of_le (dyadicFwdHitIndexNat_le_grid n y g)⟩
  have htime : Tendsto (fun n => dyadicStoppingTime n (i n)) atTop
      (nhds (Real.toNNReal (fwdHit g y : ℝ))) := by
    simpa [i, g] using tendsto_dyadicStoppingTime y g
  have hreal : Tendsto (fun n => NNReal.toReal (dyadicStoppingTime n (i n))) atTop
      (nhds (fwdHit g y : ℝ)) := by
    have hcoe := NNReal.continuous_coe.continuousAt.tendsto.comp htime
    convert hcoe using 1
    · funext n
      rfl
    · exact congrArg nhds (Real.coe_toNNReal _ (fwdHit g y).property.1).symm
  have hsub : Tendsto (fun n => 1 - NNReal.toReal (dyadicStoppingTime n (i n))) atTop
      (nhds (1 - (fwdHit g y : ℝ))) := by
    simpa using tendsto_const_nhds.sub hreal
  have hlim : (bwdHit f y : ℝ) = 1 - (fwdHit g y : ℝ) := by
    dsimp [g]
    rw [bwdHit_eq_reverse_fwdHit]
    rfl
  rw [hlim]
  simpa [i, g] using hsub

/-- The dyadic approximations of the first and last hit times converge jointly. -/
theorem tendsto_dyadic_twoSidedHitTimes (y : ℝ) (f : C(I, ℝ)) :
    Tendsto
      (fun n =>
        ((dyadicStoppingTime n
            ⟨dyadicFwdHitIndexNat n y f,
              Nat.lt_succ_of_le (dyadicFwdHitIndexNat_le_grid n y f)⟩ : ℝ),
          1 - (dyadicStoppingTime n
            ⟨dyadicFwdHitIndexNat n y (reversePath f),
              Nat.lt_succ_of_le
                (dyadicFwdHitIndexNat_le_grid n y (reversePath f))⟩ : ℝ)))
      atTop (nhds ((fwdHit f y : ℝ), (bwdHit f y : ℝ))) := by
  let g := reversePath f
  let i : (n : ℕ) → Fin (2 ^ n + 1) := fun n =>
    ⟨dyadicFwdHitIndexNat n y f,
      Nat.lt_succ_of_le (dyadicFwdHitIndexNat_le_grid n y f)⟩
  let j : (n : ℕ) → Fin (2 ^ n + 1) := fun n =>
    ⟨dyadicFwdHitIndexNat n y g,
      Nat.lt_succ_of_le (dyadicFwdHitIndexNat_le_grid n y g)⟩
  have htime := tendsto_dyadicStoppingTime y f
  have hfirst : Tendsto (fun n => NNReal.toReal (dyadicStoppingTime n (i n))) atTop
      (nhds (fwdHit f y : ℝ)) := by
    have hcoe := NNReal.continuous_coe.continuousAt.tendsto.comp htime
    convert hcoe using 1
    · funext n
      rfl
    · exact congrArg nhds (Real.coe_toNNReal _ (fwdHit f y).property.1).symm
  have hlast := tendsto_reverse_dyadic_bwdHitTime y f
  have hpairs := Filter.Tendsto.prodMk_nhds hfirst hlast
  simpa [i, j, g] using hpairs
end LISPowerLaw.Proofs.BridgeDecomp

end
