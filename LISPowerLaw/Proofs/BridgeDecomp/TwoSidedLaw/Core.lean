module

public import LISPowerLaw.Proofs.BridgeDecomp.JointStopping
public import LISPowerLaw.Proofs.BridgeDecomp.FirstHitDensity
public import LISPowerLaw.Proofs.BridgeDecomp.DyadicCell
public import LISPowerLaw.Proofs.Regularity.PathMeasurability
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Dominated convergence for bounded continuous cylinder tests of the two-sided pieces. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp

/-- A Brownian path restricted to the unit interval is a.e. measurable as a continuous-map-valued
random variable. -/
theorem aemeasurable_unitIntervalPath {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) :
    AEMeasurable (fun ω => unitIntervalPath (fun t => W t ω) (hcont ω)) P := by
  let X : Ω → I → ℝ := fun ω t => W (t : ℝ).toNNReal ω
  have hX (t : I) : AEMeasurable (fun ω => X ω t) P := by
    dsimp [X]
    exact hW.toIsPreBrownianReal.aemeasurable ((t : ℝ).toNNReal)
  have hXcont (ω : Ω) : Continuous (X ω) := by
    dsimp [X]
    exact (hcont ω).comp
      (continuous_real_toNNReal.comp continuous_subtypeVal)
  have h := LISPowerLaw.Proofs.Regularity.aemeasurable_continuous_path hX hXcont
  have heq : (fun ω => (⟨X ω, hXcont ω⟩ : C(I, ℝ))) =
      fun ω => unitIntervalPath (fun t => W t ω) (hcont ω) := by
    funext ω
    apply ContinuousMap.ext
    intro t
    rfl
  rw [← heq]
  exact h
/-- The dyadic forward stopping time is measurable on path space. -/
theorem measurable_dyadicForwardHitTime (n : ℕ) (y : ℝ) :
    Measurable (dyadicForwardHitTime n y) := by
  have hidx : Measurable (dyadicFwdHitIndexNat n y) :=
    measurable_dyadicFwdHitIndexNat n y
  have hcoe : Measurable (fun f : C(I, ℝ) =>
      (dyadicFwdHitIndexNat n y f : ℝ≥0)) :=
    (measurable_of_countable fun k : ℕ => (k : ℝ≥0)).comp hidx
  have htime : (fun f : C(I, ℝ) => dyadicForwardHitTime n y f) =
      fun f => (dyadicFwdHitIndexNat n y f : ℝ≥0) / (2 : ℝ≥0) ^ n := by
    funext f
    simp [dyadicForwardHitTime, dyadicStoppingTime_eq_grid, dyadicGridTimeNN]
  change Measurable (fun f : C(I, ℝ) => dyadicForwardHitTime n y f)
  rw [htime]
  exact hcoe.div_const _
/-- The dyadic upper approximation never precedes the continuous first-hit time. -/
theorem fwdHit_le_dyadicForwardHitTime (n : ℕ) (y : ℝ) (f : C(I, ℝ)) :
    (fwdHit f y : ℝ) ≤ (dyadicForwardHitTime n y f : ℝ) := by
  have happrox : dyadicForwardHitTime n y f =
      dyadicUpperApproxNN n (Real.toNNReal (fwdHit f y : ℝ)) := by
    exact dyadicStoppingTime_eq_upperApproxNN n y f
  have hraw := (dyadicUpperApprox_bounds n
    (Real.toNNReal (fwdHit f y : ℝ))).1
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
end LISPowerLaw.Proofs.BridgeDecomp

end
