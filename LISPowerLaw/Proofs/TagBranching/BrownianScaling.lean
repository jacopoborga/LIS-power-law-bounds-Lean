module

public import Mathlib.Probability.BrownianMotion.Basic
public import LISPowerLaw.Proofs.BridgeDecomp.Defs

/-! Brownian scaling used to normalize the pieces cut from the two-sided bridge. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Brownian motion run at speed `r` and normalized to unit variance per unit time. -/
noncomputable def unitBrownianRescale {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) :
    ℝ≥0 → Ω → ℝ :=
  fun t ω => (√r)⁻¹ * W (r * t) ω

/-- Positive time scaling preserves standard Brownian motion after inverse square-root
normalization. -/
theorem isBrownianReal_unitBrownianRescale {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsBrownianReal W P) {r : ℝ≥0} (hr : r ≠ 0) :
    IsBrownianReal (unitBrownianRescale W r) P := by
  exact hW.smul hr
/-- First-passage times transform covariantly under the same time and space scaling. -/
theorem hitBelow_unitBrownianRescale {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (ω : Ω)
    {r : ℝ≥0} (hr : 0 < r) (y : ℝ) :
    LISPowerLaw.Proofs.BridgeDecomp.hitBelow
        (unitBrownianRescale W r · ω) y =
      (OrderIso.mulLeft₀ r hr).symm
        (LISPowerLaw.Proofs.BridgeDecomp.hitBelow (W · ω) (y * (√r : ℝ))) := by
  let e := OrderIso.mulLeft₀ r hr
  let a : ℝ := (√r : ℝ)
  have ha : 0 < a := by
    dsimp [a]
    exact Real.sqrt_pos.2 (by exact_mod_cast hr)
  have hset : {s : ℝ≥0 |
      unitBrownianRescale W r s ω ≤ -y} =
      e.symm '' {s : ℝ≥0 | W s ω ≤ -(y * a)} := by
    ext s
    constructor
    · intro hs
      refine ⟨r * s, ?_, ?_⟩
      · change W (r * s) ω ≤ -(y * a)
        have hs' : a⁻¹ * W (r * s) ω ≤ -y := by
          simpa [unitBrownianRescale, a] using hs
        have hmul := (mul_le_mul_iff_of_pos_left ha).mpr hs'
        have hsqrt : a * (√r : ℝ)⁻¹ = 1 := by
          dsimp [a]
          exact mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast hr)))
        calc
          W (r * s) ω = (a * a⁻¹) * W (r * s) ω := by
            rw [mul_inv_cancel₀ (ne_of_gt ha), one_mul]
          _ = a * (a⁻¹ * W (r * s) ω) := by ring
          _ ≤ a * -y := hmul
          _ = -(y * a) := by ring
      · change e.symm (e s) = s
        exact e.symm_apply_apply s
    · rintro ⟨u, hu, rfl⟩
      change unitBrownianRescale W r (e.symm u) ω ≤ -y
      have hscaled := hu
      have hmul := (mul_le_mul_iff_of_pos_left (inv_pos.mpr ha)).2 hscaled
      have hsqrt : a * (√r : ℝ)⁻¹ = 1 := by
        dsimp [a]
        exact mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast hr)))
      have htime : r * e.symm u = u := by
        change e (e.symm u) = u
        exact e.apply_symm_apply u
      calc
        (√r : ℝ)⁻¹ * W (r * (e.symm u)) ω =
            (√r : ℝ)⁻¹ * W u ω := by rw [htime]
        _ ≤ (√r : ℝ)⁻¹ * (-(y * a)) := hmul
        _ = -y := by
          have hsqrt' : (√r : ℝ)⁻¹ * a = 1 := by
            rw [mul_comm]
            exact hsqrt
          calc
            (√r : ℝ)⁻¹ * -(y * a) = -(y * ((√r : ℝ)⁻¹ * a)) := by ring
            _ = -y := by rw [hsqrt']; simp
  rw [LISPowerLaw.Proofs.BridgeDecomp.hitBelow, hset]
  change sInf (e.symm '' {s : ℝ≥0 | W s ω ≤ -(y * a)}) =
    e.symm (sInf {s : ℝ≥0 | W s ω ≤ -(y * (√r : ℝ))})
  simp only [a]
  by_cases hne : {s : ℝ≥0 | W s ω ≤ -(y * (√r : ℝ))}.Nonempty
  · have hbdd : BddBelow {s : ℝ≥0 | W s ω ≤ -(y * (√r : ℝ))} := by
      exact ⟨0, fun _ _ => bot_le⟩
    have hglb : IsGLB {s : ℝ≥0 | W s ω ≤ -(y * (√r : ℝ))}
        (sInf {s : ℝ≥0 | W s ω ≤ -(y * (√r : ℝ))}) := isGLB_csInf hne hbdd
    have hglb' := e.symm.isGLB_image'.2 hglb
    exact hglb'.sInf_eq
  · have hEq : {s : ℝ≥0 | W s ω ≤ -(y * (√r : ℝ))} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    rw [hEq]
    simpa using e.symm.map_bot.symm

/-- Stopping commutes with Brownian time and space rescaling. -/
theorem stopBelow_unitBrownianRescale {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (ω : Ω)
    {r : ℝ≥0} (hr : 0 < r) (y : ℝ) (s : ℝ≥0) :
    LISPowerLaw.Proofs.BridgeDecomp.stopBelow
        (unitBrownianRescale W r · ω) y s =
      (√r : ℝ)⁻¹ *
        LISPowerLaw.Proofs.BridgeDecomp.stopBelow
          (W · ω) (y * (√r : ℝ)) (r * s) := by
  let e := OrderIso.mulLeft₀ r hr
  have htime : r * min s
      ((OrderIso.mulLeft₀ r hr).symm
        (LISPowerLaw.Proofs.BridgeDecomp.hitBelow (W · ω)
          (y * (√r : ℝ)))) =
      min (r * s) (LISPowerLaw.Proofs.BridgeDecomp.hitBelow (W · ω)
        (y * (√r : ℝ))) := by
    have hm := e.map_inf s (e.symm
      (LISPowerLaw.Proofs.BridgeDecomp.hitBelow (W · ω) (y * (√r : ℝ))))
    rw [e.apply_symm_apply] at hm
    change e (min s (e.symm
      (LISPowerLaw.Proofs.BridgeDecomp.hitBelow (W · ω)
        (y * (√r : ℝ))))) =
      min (e s) (LISPowerLaw.Proofs.BridgeDecomp.hitBelow (W · ω)
        (y * (√r : ℝ))) at hm
    change r * min s
        ((OrderIso.mulLeft₀ r hr).symm
          (LISPowerLaw.Proofs.BridgeDecomp.hitBelow (W · ω)
            (y * (√r : ℝ)))) =
      min (r * s) (LISPowerLaw.Proofs.BridgeDecomp.hitBelow (W · ω)
        (y * (√r : ℝ))) at hm
    exact hm
  rw [LISPowerLaw.Proofs.BridgeDecomp.stopBelow,
    hitBelow_unitBrownianRescale W ω hr y,
    LISPowerLaw.Proofs.BridgeDecomp.stopBelow]
  change (√r : ℝ)⁻¹ *
      W (r * min s
        ((OrderIso.mulLeft₀ r hr).symm
          (LISPowerLaw.Proofs.BridgeDecomp.hitBelow (W · ω)
            (y * (√r : ℝ))))) ω = _
  rw [htime]
end LISPowerLaw.Proofs.TagBranching

end
