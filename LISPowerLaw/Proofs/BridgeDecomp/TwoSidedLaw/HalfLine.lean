module

public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.StoppedAssembly
public import LISPowerLaw.Proofs.Regularity.BrownianGerm
public import LISPowerLaw.Proofs.Brownian.BrownianMoment
public import LISPowerLaw.Proofs.Brownian.KolmogorovChentsov

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp.HitSplit

noncomputable section


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ}



/-- Apply the linear drop theorem to a continuous version of time-inverted Brownian
motion. Only countably many equalities of the version are needed. -/
theorem ae_hit (hW : IsBrownianReal W P) (y : ℝ) (hy : 0 < y) :
    ∀ᵐ ω ∂P, {s : ℝ≥0 | W s ω ≤ -y}.Nonempty := by
  let V := fun (t : ℝ≥0) ω => (t : ℝ) * W (1 / t) ω
  have hV : IsPreBrownianReal V P := hW.toIsPreBrownianReal.inv
  let X := fun t => (hV.aemeasurable t).mk (V t)
  have hx : ∀ t, Measurable (X t) := fun t => (hV.aemeasurable t).measurable_mk
  have he : ∀ t, V t =ᵐ[P] X t := fun t => (hV.aemeasurable t).ae_eq_mk
  have hK := Brownian.gate_isKolmogorovProcess_of_isPreBrownianReal (hV.congr he) hx
  obtain ⟨Y, -, hcont, hmod⟩ := Brownian.gate_kolmogorov_chentsov_nnreal hK (by norm_num)
  have heq (t) : Y t =ᵐ[P] V t := (hmod t).trans (he t).symm
  have hY : IsBrownianReal Y P :=
    ⟨hV.congr (fun t => (heq t).symm), Eventually.of_forall hcont⟩
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, Y ((1/2 : ℝ≥0)^n) ω = V ((1/2 : ℝ≥0)^n) ω :=
    ae_all_iff.mpr fun _ => heq _
  filter_upwards [Regularity.ae_brownian_right_dyadic_linear_drops hY 0 y hy,
    hY.eval_zero_ae_eq_zero, hall] with ω hdrop hz hω
  obtain ⟨n, -, hn⟩ := hdrop 0
  rw [zero_add, hz, sub_zero, hω n] at hn
  let t := (1/2 : ℝ≥0)^n
  have ht : 0 < (t : ℝ) := by unfold t; positivity
  change (t : ℝ) * W (1 / t) ω < -y * (t : ℝ) at hn
  rw [mul_comm] at hn
  exact ⟨1 / t, ((mul_lt_mul_iff_left₀ ht).mp hn).le⟩

theorem capped_hit (w : (ℝ≥0 → ℝ)) (hw : Continuous w) (y : ℝ)
    (hh : {t : ℝ≥0 | w t ≤ -y}.Nonempty) :
    (fwdHit (unitIntervalPath w hw) y : ℝ) = min (hitBelow w y : ℝ) 1 := by
  by_cases h : (hitBelow w y : ℝ) < 1
  · rw [fwdHit_unitIntervalPath_eq_hitBelow hw y hh h, min_eq_left h.le]
  rw [min_eq_right (le_of_not_gt h)]
  let f := unitIntervalPath w hw
  refine le_antisymm (fwdHit f y).2.2 (le_of_not_gt fun ht => ?_)
  obtain ⟨u, hu, he⟩ := (fwdHit_le_iff_exists_of_lt_one ht).mp (le_refl (fwdHit f y))
  have hl : (hitBelow w y : ℝ) ≤ ((u : ℝ).toNNReal : ℝ) :=
    hitBelow_le_of_mem (w := w) (s := (u : ℝ).toNNReal) he
  rw [Real.coe_toNNReal _ u.2.1] at hl
  exact h (hl.trans_lt ((show (u : ℝ) ≤ (fwdHit f y : ℝ) from hu).trans_lt ht))

theorem independent_eq (w v : (ℝ≥0 → ℝ)) (hw : Continuous w) (hv : Continuous v)
    (y : ℝ) (hh : {t : ℝ≥0 | w t ≤ -y}.Nonempty) (hk : {t : ℝ≥0 | v t ≤ -y}.Nonempty)
    (b : C(I, ℝ)) (G : ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (I → ℝ) → ℝ≥0∞)) :
    independent y G (b, unitIntervalPath w hw, unitIntervalPath v hv) =
      if ((hitBelow w y + hitBelow v y : ℝ≥0) : ℝ) < 1 then
        ENNReal.ofReal ((1 - ((hitBelow w y + hitBelow v y : ℝ≥0) : ℝ)) ^ (-(1 / 2 : ℝ))) *
          G (stopBelow w y, stopBelow v y, ⇑b) else 0 := by
  simp only [independent, capped_hit w hw y hh, capped_hit v hv y hk]
  have ha := (hitBelow w y).coe_nonneg
  have hb := (hitBelow v y).coe_nonneg
  by_cases h : (hitBelow w y : ℝ) + (hitBelow v y : ℝ) < 1
  · have h₁ : (hitBelow w y : ℝ) < 1 := by linarith
    have h₂ : (hitBelow v y : ℝ) < 1 := by linarith
    rw [min_eq_left h₁.le, min_eq_left h₂.le, fwdPiece_unitIntervalPath_eq_stopBelow hw y hh h₁,
      fwdPiece_unitIntervalPath_eq_stopBelow hv y hk h₂]
    rfl
  · have hn : ¬ min (hitBelow w y : ℝ) 1 + min (hitBelow v y : ℝ) 1 < 1 := by
      rcases le_total (hitBelow w y : ℝ) 1 with hw' | hw' <;>
        rcases le_total (hitBelow v y : ℝ) 1 with hv' | hv' <;>
        simp only [min_eq_left, min_eq_right, hw', hv'] <;> linarith
    rw [ite_eq_right hn]
    exact (ite_eq_right (show ¬ ((hitBelow w y + hitBelow v y : ℝ≥0) : ℝ) < 1 from h)).symm

/-- Transfer the canonical independent product law to the three given Brownian motions. -/
theorem transfer (W : Fin 3 → ℝ≥0 → Ω → ℝ)
    (hc : ∀ i ω, Continuous fun t => W i t ω) (hB : ∀ i, IsBrownianReal (W i) P)
    (hind : iIndepFun (fun i ω t => W i t ω) P) (y : ℝ) (hy : 0 < y)
    (G : ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (I → ℝ) → ℝ≥0∞)) (hG : Measurable G) :
    ∫⁻ z, independent y G z ∂(bridgeLaw P (hc 0)).prod
      ((motionLaw P (hc 0)).prod (motionLaw P (hc 0))) =
      ∫⁻ ω, (if ((hitBelow (fun t => W 1 t ω) y + hitBelow (fun t => W 2 t ω) y : ℝ≥0) : ℝ) < 1 then
          ENNReal.ofReal ((1 - ((hitBelow (fun t => W 1 t ω) y +
            hitBelow (fun t => W 2 t ω) y : ℝ≥0) : ℝ)) ^ (-(1 / 2 : ℝ))) *
          G (stopBelow (fun t => W 1 t ω) y, stopBelow (fun t => W 2 t ω) y,
            ⇑(bridgePath (W 0) (hc 0) ω)) else 0) ∂P := by
  have h := lintegral_bridgeAndTwoUnitPaths_eq_canonical_prod W hB hc hind
    _ (measurable_independent y G hG)
  refine h.symm.trans ?_
  apply lintegral_congr_ae
  filter_upwards [ae_hit (hB 1) y hy, ae_hit (hB 2) y hy] with ω hw hv
  simpa using independent_eq _ _ (hc 1 ω) (hc 2 ω) y hw hv (bridgePath (W 0) (hc 0) ω) G

end

end LISPowerLaw.Proofs.BridgeDecomp.HitSplit

end
