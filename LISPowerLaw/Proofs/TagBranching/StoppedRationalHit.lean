module

public import LISPowerLaw.Proofs.TagBranching.BrownianScaling
public import LISPowerLaw.Proofs.BridgeDecomp.TwoSided

/-! Raw-path measurable rational representatives for stopped first-passage times. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

/-- A raw-path measurable representative of the first time the path is at or below `-y`,
obtained by taking the infimum over positive rational times. -/
noncomputable def rationalHitBelow (w : ℝ≥0 → ℝ) (y : ℝ) : ℝ≥0∞ :=
  ⨅ q : ℚ, if 0 < q ∧ w (q : ℝ).toNNReal ≤ -y then
    ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤

/-- The rational-time first-passage representative is measurable on the raw path space. -/
theorem measurable_rationalHitBelow (y : ℝ) :
    Measurable (fun w : ℝ≥0 → ℝ => rationalHitBelow w y) := by
  unfold rationalHitBelow
  apply Measurable.iInf
  intro q
  have hev : Measurable (fun w : ℝ≥0 → ℝ => w (q : ℝ).toNNReal) := measurable_pi_apply _
  by_cases hq : 0 < q
  · simpa [hq] using (Measurable.ite
      (measurableSet_le hev measurable_const) measurable_const measurable_const)
  · simp [hq]

/-- The NNReal-valued rational representative, with `∞` sent to the empty-hit value `0`. -/
noncomputable def rationalHitBelowNN (w : ℝ≥0 → ℝ) (y : ℝ) : ℝ≥0 :=
  (rationalHitBelow w y).toNNReal

/-- The NNReal-valued rational representative is measurable on raw path space. -/
theorem measurable_rationalHitBelowNN (y : ℝ) :
    Measurable (fun w : ℝ≥0 → ℝ => rationalHitBelowNN w y) := by
  exact ENNReal.measurable_toNNReal.comp (measurable_rationalHitBelow y)

/-- If a continuous path remains below the barrier after its first hit, its first hit is the
infimum of rational crossing times. -/
theorem rationalHitBelow_eq_hitBelow_of_tail {w : ℝ≥0 → ℝ} {y : ℝ}
    (htail : ∀ s, hitBelow w y ≤ s → w s ≤ -y) :
    rationalHitBelow w y = (hitBelow w y : ℝ≥0∞) := by
  let τ := hitBelow w y
  have hcond (q : ℚ) (hq : 0 < q) :
      w (q : ℝ).toNNReal ≤ -y ↔ τ ≤ (q : ℝ).toNNReal := by
    constructor
    · exact hitBelow_le_of_mem
    · exact htail _
  apply le_antisymm
  · by_contra hnot
    have hτlt : (τ : ℝ≥0∞) < ⨅ q : ℚ,
        if 0 < q ∧ w (q : ℝ).toNNReal ≤ -y then
          ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤ := by
      simpa [rationalHitBelow] using lt_of_not_ge hnot
    let X : ℝ≥0∞ := ⨅ q : ℚ,
        if 0 < q ∧ w (q : ℝ).toNNReal ≤ -y then
          ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤
    by_cases htop : X = ⊤
    · obtain ⟨q, hq⟩ := exists_rat_gt (τ : ℝ)
      have hqR : (0 : ℝ) < q :=
        lt_of_le_of_lt (show (0 : ℝ) ≤ (τ : ℝ) by positivity) hq
      have hqQ : (0 : ℚ) < q := by exact_mod_cast hqR
      have hτq : τ ≤ (q : ℝ).toNNReal := by
        apply NNReal.coe_le_coe.mp
        rw [Real.coe_toNNReal q (le_of_lt hqR)]
        exact hq.le
      have hcross : w (q : ℝ).toNNReal ≤ -y := (hcond q hqQ).mpr hτq
      have hterm : (if 0 < q ∧ w (q : ℝ).toNNReal ≤ -y then
          ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤) = ((q : ℝ).toNNReal : ℝ≥0∞) := by
        simp [hqQ, hcross]
      have hle := iInf_le (fun q : ℚ =>
        if 0 < q ∧ w (q : ℝ).toNNReal ≤ -y then
          ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤) q
      change X ≤ (if 0 < q ∧ w (q : ℝ).toNNReal ≤ -y then
        ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤) at hle
      simp [htop, hterm] at hle
    · have hτlt' : τ < X.toNNReal := by
        apply ENNReal.coe_lt_coe.mp
        rw [ENNReal.coe_toNNReal htop]
        exact hτlt
      obtain ⟨q, hq0, hτq, hqX⟩ :=
        NNReal.lt_iff_exists_rat_btwn τ X.toNNReal |>.mp hτlt'
      have hqpos : 0 < (q : ℝ).toNNReal := lt_of_le_of_lt bot_le hτq
      have hqQ : (0 : ℚ) < q := by
        exact_mod_cast (Real.toNNReal_pos.mp hqpos)
      have hτq' : τ ≤ (q : ℝ).toNNReal := hτq.le
      have hcross : w (q : ℝ).toNNReal ≤ -y := (hcond q hqQ).mpr hτq'
      have hterm : (if 0 < q ∧ w (q : ℝ).toNNReal ≤ -y then
          ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤) = ((q : ℝ).toNNReal : ℝ≥0∞) := by
        simp [hqQ, hcross]
      have hle := iInf_le (fun q : ℚ =>
        if 0 < q ∧ w (q : ℝ).toNNReal ≤ -y then
          ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤) q
      have hq_lt_X : ((q : ℝ).toNNReal : ℝ≥0∞) < X := by
        calc
          ((q : ℝ).toNNReal : ℝ≥0∞) < (X.toNNReal : ℝ≥0∞) :=
            ENNReal.coe_lt_coe.mpr hqX
          _ = X := ENNReal.coe_toNNReal htop
      change X ≤ (if 0 < q ∧ w (q : ℝ).toNNReal ≤ -y then
        ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤) at hle
      rw [hterm] at hle
      exact (not_lt_of_ge (by simpa [X] using hle)) hq_lt_X
  · apply le_iInf
    intro q
    by_cases hq : 0 < q ∧ w (q : ℝ).toNNReal ≤ -y
    · have hτq : τ ≤ (q : ℝ).toNNReal := (hcond q hq.1).mp hq.2
      simpa [τ, hq] using (ENNReal.coe_le_coe.mpr hτq)
    · simp [hq]

/-- On a continuously stopped path that reaches the barrier, the rational representative is the
actual stopping duration. -/
theorem rationalHitBelow_stopBelow_eq_hitBelow {w : ℝ≥0 → ℝ} {y : ℝ}
    (hw : Continuous w) (hHit : {s : ℝ≥0 | w s ≤ -y}.Nonempty) :
    rationalHitBelow (stopBelow w y) y = (hitBelow w y : ℝ≥0∞) := by
  let τ := hitBelow w y
  have hcond (q : ℚ) (hq : 0 < q) :
      stopBelow w y (q : ℝ).toNNReal ≤ -y ↔ τ ≤ (q : ℝ).toNNReal := by
    constructor
    · intro hqstop
      by_contra hnot
      have hlt : (q : ℝ).toNNReal < τ := lt_of_not_ge hnot
      rw [stopBelow_eq_of_le_hit hlt.le] at hqstop
      exact (not_lt_of_ge (hitBelow_le_of_mem hqstop)) hlt
    · intro hτq
      rw [stopBelow, min_eq_right hτq]
      exact hitBelow_spec hw hHit
  apply le_antisymm
  · by_contra hnot
    have hτlt : (τ : ℝ≥0∞) < ⨅ q : ℚ,
        if 0 < q ∧ stopBelow w y (q : ℝ).toNNReal ≤ -y then
          ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤ := by
      simpa [rationalHitBelow] using lt_of_not_ge hnot
    let X : ℝ≥0∞ := ⨅ q : ℚ,
        if 0 < q ∧ stopBelow w y (q : ℝ).toNNReal ≤ -y then
          ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤
    by_cases htop : X = ⊤
    · obtain ⟨q, hq⟩ := exists_rat_gt (τ : ℝ)
      have hqR : (0 : ℝ) < q :=
        lt_of_le_of_lt (show (0 : ℝ) ≤ (τ : ℝ) by positivity) hq
      have hqQ : (0 : ℚ) < q := by exact_mod_cast hqR
      have hτq : τ ≤ (q : ℝ).toNNReal := by
        apply NNReal.coe_le_coe.mp
        rw [Real.coe_toNNReal q (le_of_lt hqR)]
        exact hq.le
      have hcross : stopBelow w y (q : ℝ).toNNReal ≤ -y := (hcond q hqQ).mpr hτq
      have hterm : (if 0 < q ∧ stopBelow w y (q : ℝ).toNNReal ≤ -y then
          ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤) = ((q : ℝ).toNNReal : ℝ≥0∞) := by
        simp [hqQ, hcross]
      have hle := iInf_le (fun q : ℚ =>
        if 0 < q ∧ stopBelow w y (q : ℝ).toNNReal ≤ -y then
          ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤) q
      change X ≤ (if 0 < q ∧ stopBelow w y (q : ℝ).toNNReal ≤ -y then
        ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤) at hle
      simp [htop, hterm] at hle
    · have hτlt' : τ < X.toNNReal := by
        apply ENNReal.coe_lt_coe.mp
        rw [ENNReal.coe_toNNReal htop]
        exact hτlt
      obtain ⟨q, hq0, hτq, hqX⟩ :=
        NNReal.lt_iff_exists_rat_btwn τ X.toNNReal |>.mp hτlt'
      have hqpos : 0 < (q : ℝ).toNNReal := lt_of_le_of_lt bot_le hτq
      have hqQ : (0 : ℚ) < q := by
        exact_mod_cast (Real.toNNReal_pos.mp hqpos)
      have hτq' : τ ≤ (q : ℝ).toNNReal := hτq.le
      have hcross : stopBelow w y (q : ℝ).toNNReal ≤ -y := (hcond q hqQ).mpr hτq'
      have hterm : (if 0 < q ∧ stopBelow w y (q : ℝ).toNNReal ≤ -y then
          ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤) = ((q : ℝ).toNNReal : ℝ≥0∞) := by
        simp [hqQ, hcross]
      have hle := iInf_le (fun q : ℚ =>
        if 0 < q ∧ stopBelow w y (q : ℝ).toNNReal ≤ -y then
          ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤) q
      have hq_lt_X : ((q : ℝ).toNNReal : ℝ≥0∞) < X := by
        calc
          ((q : ℝ).toNNReal : ℝ≥0∞) < (X.toNNReal : ℝ≥0∞) :=
            ENNReal.coe_lt_coe.mpr hqX
          _ = X := ENNReal.coe_toNNReal htop
      change X ≤ (if 0 < q ∧ stopBelow w y (q : ℝ).toNNReal ≤ -y then
        ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤) at hle
      rw [hterm] at hle
      exact (not_lt_of_ge (by simpa [X] using hle)) hq_lt_X
  · apply le_iInf
    intro q
    by_cases hq : 0 < q ∧ stopBelow w y (q : ℝ).toNNReal ≤ -y
    · have hτq : τ ≤ (q : ℝ).toNNReal := (hcond q hq.1).mp hq.2
      simpa [τ, hq] using (ENNReal.coe_le_coe.mpr hτq)
    · simp [hq]

/-- For a continuous path starting above the barrier, rational sampling of the stopped path
recovers the exact first-passage duration, including the no-hit case. -/
theorem rationalHitBelowNN_stopBelow_eq_hitBelow_of_start {w : ℝ≥0 → ℝ} {y : ℝ}
    (hw : Continuous w) (hstart : -y < w 0) :
    rationalHitBelowNN (stopBelow w y) y = hitBelow w y := by
  by_cases hHit : {s : ℝ≥0 | w s ≤ -y}.Nonempty
  · have hEq := rationalHitBelow_stopBelow_eq_hitBelow hw hHit
    change (rationalHitBelow (stopBelow w y) y).toNNReal = _
    rw [hEq]
    simp
  · have hEmpty : {s : ℝ≥0 | w s ≤ -y} = ∅ := Set.not_nonempty_iff_eq_empty.mp hHit
    have hτ : hitBelow w y = 0 := by
      rw [hitBelow, hEmpty, NNReal.sInf_empty]
    have hStopped : ∀ s : ℝ≥0, stopBelow w y s = w 0 := by
      intro s
      simp [stopBelow, hτ]
    have hInf : rationalHitBelow (stopBelow w y) y = ⊤ := by
      unfold rationalHitBelow
      have hterm (q : ℚ) :
          (if 0 < q ∧ stopBelow w y (q : ℝ).toNNReal ≤ -y then
            ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤) = ⊤ := by
        by_cases hq : 0 < q ∧ stopBelow w y (q : ℝ).toNNReal ≤ -y
        · have hcontra : False := by
            apply (not_le_of_gt hstart)
            simpa [hStopped] using hq.2
          exact hcontra.elim
        · simp [hq]
      simp_rw [hterm]
      simp
    change (rationalHitBelow (stopBelow w y) y).toNNReal = hitBelow w y
    rw [hInf, hτ]
    rfl
/-- The measurable stopped-duration representative obeys the same deterministic scaling law as
first passage, including the empty-hit convention. -/
theorem rationalHitBelowNN_stopBelow_unitBrownianRescale {Ω : Type*}
    (W : ℝ≥0 → Ω → ℝ) (ω : Ω) {r : ℝ≥0} (hr : 0 < r) {y : ℝ} (hy : 0 < y)
    (hzero : W 0 ω = 0) (hcont : Continuous (W · ω)) :
    rationalHitBelowNN
      (stopBelow (unitBrownianRescale W r · ω) y) y =
      (OrderIso.mulLeft₀ r hr).symm (hitBelow (W · ω) (y * (√r : ℝ))) := by
  have hcont' : Continuous (unitBrownianRescale W r · ω) := by
    dsimp [unitBrownianRescale]
    fun_prop
  have hstart : -y < unitBrownianRescale W r 0 ω := by
    simp [unitBrownianRescale, hzero]
    linarith
  rw [rationalHitBelowNN_stopBelow_eq_hitBelow_of_start hcont' hstart,
    hitBelow_unitBrownianRescale W ω hr y]
end LISPowerLaw.Proofs.TagBranching

end
