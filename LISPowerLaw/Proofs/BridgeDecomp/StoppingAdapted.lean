module

public import LISPowerLaw.Proofs.BridgeDecomp.FiniteStopping
public import Mathlib.Topology.Bases

/-! Countable-coordinate descriptions of first-hit events in a continuous Brownian past. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp

/-- A continuous half-line path viewed on the unit interval. -/
def unitIntervalPath (w : ℝ≥0 → ℝ) (hw : Continuous w) : C(I, ℝ) :=
  ⟨fun t => w ((t : ℝ).toNNReal), hw.comp
    (continuous_real_toNNReal.comp continuous_subtypeVal)⟩
/-- The `k`th point in the dyadic grid of the unit interval. -/
noncomputable def dyadicGridPoint (n k : ℕ) (hk : k ≤ 2 ^ n) : I :=
  ⟨(k : ℝ) / (2 : ℝ) ^ n, ⟨by positivity, by
    have hq : 0 < (2 : ℝ) ^ n := by positivity
    have hkR : (k : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hk
    exact (div_le_iff₀ hq).2 (by nlinarith)⟩⟩

/-- The corresponding nonnegative-real time for a dyadic grid point. -/
noncomputable def dyadicGridTimeNN (n k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) / (2 : ℝ≥0) ^ n

theorem dyadicGridTimeNN_le_one {n k : ℕ} (hk : k ≤ 2 ^ n) :
    dyadicGridTimeNN n k ≤ 1 := by
  apply NNReal.coe_le_coe.mp
  change (k : ℝ) / (2 : ℝ) ^ n ≤ 1
  have hkR : (k : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hk
  exact (div_le_iff₀ (by positivity)).2 (by nlinarith [hkR])
theorem dyadicGridTimeNN_zero (n : ℕ) : dyadicGridTimeNN n 0 = 0 := by
  simp [dyadicGridTimeNN]

theorem dyadicGridTimeNN_pow (n : ℕ) : dyadicGridTimeNN n (2 ^ n) = 1 := by
  simp [dyadicGridTimeNN]
/-- Below the final grid point, the capped dyadic first-hit index is at most `k`
exactly when the path has hit by the `k`th grid point. -/
theorem dyadicFwdHitIndexNat_le_iff_hitBy {n k : ℕ} {y : ℝ} {f : C(I, ℝ)}
    (hk : k < 2 ^ n) :
    dyadicFwdHitIndexNat n y f ≤ k ↔
      ∃ t : I, t ≤ dyadicGridPoint n k (Nat.le_of_lt hk) ∧ f t ≤ -y := by
  have hq : 0 < (2 : ℝ) ^ n := by positivity
  have hkR : (k : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast hk
  have hgrid : ((dyadicGridPoint n k (Nat.le_of_lt hk) : I) : ℝ) < 1 := by
    change (k : ℝ) / (2 : ℝ) ^ n < 1
    exact (div_lt_iff₀ hq).2 (by nlinarith [hkR])
  rw [← fwdHit_le_iff_exists_of_lt_one hgrid]
  change min (Nat.ceil ((fwdHit f y : ℝ) * (2 : ℝ) ^ n)) (2 ^ n) ≤ k ↔
    (fwdHit f y : ℝ) ≤ (k : ℝ) / (2 : ℝ) ^ n
  have hmin : min (Nat.ceil ((fwdHit f y : ℝ) * (2 : ℝ) ^ n)) (2 ^ n) ≤ k ↔
      Nat.ceil ((fwdHit f y : ℝ) * (2 : ℝ) ^ n) ≤ k := by omega
  rw [hmin, Nat.ceil_le]
  exact (le_div_iff₀ hq).symm

/-- A finite first-hit fiber is determined by its current and preceding sublevel events. -/
theorem natIndex_fiber_iff_current_and_previous (m k : ℕ) :
    m = k ↔ m ≤ k ∧ (k = 0 ∨ ¬ m ≤ k - 1) := by
  omega
/-- Every nonterminal dyadic index fiber is the event of hitting by its grid point but not by
the preceding grid point. The initial fiber has no preceding-time condition. -/
theorem dyadicFwdHitIndexNat_fiber_iff_gridCrossing {n k : ℕ} {y : ℝ} {f : C(I, ℝ)}
    (hk : k < 2 ^ n) :
    dyadicFwdHitIndexNat n y f = k ↔
      (∃ t : I, t ≤ dyadicGridPoint n k (Nat.le_of_lt hk) ∧ f t ≤ -y) ∧
        (k = 0 ∨ ¬ ∃ t : I,
          t ≤ dyadicGridPoint n (k - 1) (Nat.le_of_lt (by omega)) ∧ f t ≤ -y) := by
  rw [natIndex_fiber_iff_current_and_previous]
  rw [dyadicFwdHitIndexNat_le_iff_hitBy hk]
  rw [dyadicFwdHitIndexNat_le_iff_hitBy (by omega)]
/-- The capped dyadic index always lies in its finite grid range. -/
theorem dyadicFwdHitIndexNat_le_grid (n : ℕ) (y : ℝ) (f : C(I, ℝ)) :
    dyadicFwdHitIndexNat n y f ≤ 2 ^ n := by
  simp [dyadicFwdHitIndexNat]
/-- The sampling time assigned to each finite dyadic index. -/
noncomputable def dyadicStoppingTime (n : ℕ) (i : Fin (2 ^ n + 1)) : ℝ≥0 :=
  if i.val = 0 then 0 else if i.val = 2 ^ n then 1 else dyadicGridTimeNN n i.val

theorem dyadicStoppingTime_eq_grid (n : ℕ) (i : Fin (2 ^ n + 1)) :
    dyadicStoppingTime n i = dyadicGridTimeNN n i.val := by
  unfold dyadicStoppingTime
  split_ifs with h0 hlast
  · rw [h0, dyadicGridTimeNN_zero]
  · rw [hlast, dyadicGridTimeNN_pow]
  · rfl
/-- Interior indices give deterministic times strictly between the endpoints, so the
preterminal bridge density applies at each nonboundary cell. -/
theorem dyadicStoppingTime_pos_lt_one (n : ℕ) (i : Fin (2 ^ n + 1))
    (hi0 : 0 < i.val) (hi1 : i.val < 2 ^ n) :
    0 < dyadicStoppingTime n i ∧ dyadicStoppingTime n i < 1 := by
  rw [dyadicStoppingTime_eq_grid]
  constructor
  · apply NNReal.coe_pos.mp
    change 0 < (i.val : ℝ) / (2 : ℝ) ^ n
    positivity
  · apply NNReal.coe_lt_coe.mp
    change (i.val : ℝ) / (2 : ℝ) ^ n < 1
    have hiR : (i.val : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast hi1
    exact (div_lt_one (by positivity)).2 hiR
/-- The finite stopping time attached to the capped first-hit index is the dyadic upper
approximation of the continuous path's first-hit time. -/
theorem dyadicStoppingTime_eq_upperApproxNN (n : ℕ) (y : ℝ) (f : C(I, ℝ)) :
    dyadicStoppingTime n
      ⟨dyadicFwdHitIndexNat n y f,
        Nat.lt_succ_of_le (dyadicFwdHitIndexNat_le_grid n y f)⟩ =
      dyadicUpperApproxNN n (Real.toNNReal (fwdHit f y : ℝ)) := by
  let τ : ℝ≥0 := Real.toNNReal (fwdHit f y : ℝ)
  have hτval : (τ : ℝ) = (fwdHit f y : ℝ) := by
    simp [τ, Real.toNNReal_of_nonneg (fwdHit f y).property.1]
  have hτR : (τ : ℝ) ≤ 1 := by
    rw [hτval]
    exact (fwdHit f y).property.2
  have hceil : Nat.ceil ((τ : ℝ) * (2 : ℝ) ^ n) ≤ 2 ^ n := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_pow]
    change (τ : ℝ) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n
    nlinarith [hτR, (by positivity : 0 < (2 : ℝ) ^ n)]
  have hindex : dyadicFwdHitIndexNat n y f =
      Nat.ceil ((τ : ℝ) * (2 : ℝ) ^ n) := by
    unfold dyadicFwdHitIndexNat
    rw [hτval]
    have hceil' :
        Nat.ceil ((fwdHit f y : ℝ) * (2 : ℝ) ^ n) ≤ 2 ^ n := by
      simpa [hτval] using hceil
    exact Nat.min_eq_left hceil'
  apply NNReal.coe_injective
  rw [dyadicStoppingTime_eq_grid]
  simp [dyadicUpperApproxNN, dyadicUpperApprox, dyadicGridTimeNN, τ, hindex,
    hτval, NNReal.coe_div, NNReal.coe_pow]
  positivity

/-- The finite dyadic stopping times converge to the first-hit time of a continuous path. -/
theorem tendsto_dyadicStoppingTime (y : ℝ) (f : C(I, ℝ)) :
    Tendsto (fun n => dyadicStoppingTime n
      ⟨dyadicFwdHitIndexNat n y f,
        Nat.lt_succ_of_le (dyadicFwdHitIndexNat_le_grid n y f)⟩) atTop
      (nhds (Real.toNNReal (fwdHit f y : ℝ))) := by
  simpa only [dyadicStoppingTime_eq_upperApproxNN] using
    tendsto_dyadicUpperApproxNN (Real.toNNReal (fwdHit f y : ℝ))
end LISPowerLaw.Proofs.BridgeDecomp

end
