module

public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.StoppedSplit
public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.PositiveGapLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp.HitSplit

noncomputable section


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ}


theorem gate_limit {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (y δ : ℝ) (hδ : 0 < δ) (p : X → C(I, ℝ)) (hp : Measurable p)
    (hs : ∀ᵐ x ∂μ, -y < p x 0)
    (F : X → I → ℝ≥0∞)
    (hm : ∀ t : X → I, Measurable t → Measurable fun x => F x (t x))
    (hc : ∀ x (t : I), (t : ℝ) < 1 → ContinuousAt (F x) t)
    (B : ℝ≥0∞) (hB : B ≠ ∞) (hb : ∀ x (t : I), δ < 1 - (t : ℝ) → F x t ≤ B) :
    Tendsto (fun n => ∫⁻ x, gate n y δ (p x) (F x) ∂μ) atTop
      (𝓝 (∫⁻ x, (if δ < 1 - (fwdHit (p x) y : ℝ) then F x (fwdHit (p x) y) else 0) ∂μ)) := by
  apply tendsto_lintegral_of_dominated_convergence (fun _ => B)
  · intro n
    have hg := (measurable_grid n y).comp hp
    exact Measurable.ite ((measurableSet_lt measurable_const
      ((measurable_dyadicFwdHitIndexNat n y).comp hp)).inter
      (measurableSet_lt measurable_const (measurable_const.sub
        (continuous_subtypeVal.measurable.comp hg)))) (hm _ hg) measurable_const
  · intro n
    filter_upwards [] with x
    unfold gate
    split
    · next h => exact hb _ _ h.2
    · exact bot_le
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top hB (measure_ne_top _ _)
  · filter_upwards [hs] with x hx
    have ht := grid_tendsto y (p x)
    split
    next h =>
      have hev := ((continuous_subtypeVal.tendsto _).comp ht).eventually
        (gt_mem_nhds (show (fwdHit (p x) y : ℝ) < 1 - δ by linarith))
      refine ((hc x _ (by linarith : (fwdHit (p x) y : ℝ) < 1)).tendsto.comp ht).congr' ?_
      filter_upwards [hev] with n hn
      change (grid n y (p x) : ℝ) < 1 - δ at hn
      exact (ite_eq_left (And.intro
        (dyadicFwdHitIndexNat_pos_of_fwdHit_pos (n := n) (fwdHit_pos_of_start_above hx))
        (show δ < 1 - (grid n y (p x) : ℝ) by linarith))).symm
    next h =>
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      have hle : (fwdHit (p x) y : ℝ) ≤ (grid n y (p x) : ℝ) :=
        fwdHit_le_dyadicForwardHitTime n y (p x)
      unfold gate
      symm
      apply ite_eq_right
      exact fun hh => h (hh.2.trans_le (sub_le_sub_left hle 1))

theorem density_le (a δ : ℝ) (hδ : 0 < δ) (t : I) (x : ℝ) (ht : δ < 1 - (t : ℝ)) :
    density a t x ≤ ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ)) * Real.exp (a^2 / 2)) := by
  have h : 0 < 1 - (t : ℝ) := hδ.trans ht
  unfold density
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul (Real.rpow_le_rpow_of_nonpos hδ ht.le (by norm_num)) _ (by positivity)
    (by positivity)
  apply Real.exp_le_exp.mpr
  exact add_le_of_nonpos_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity))

def left (a y : ℝ) (f : C(I, ℝ)) : (I × C(I, ℝ) × C(I, ℝ)) :=
  let g := endpointShiftedBridgePath f a
  let t := fwdHit g y
  (t, front t g, residual t f)

def right (y : ℝ) (z : C(I, ℝ) × C(I, ℝ)) : (I × C(I, ℝ) × C(I, ℝ)) :=
  let t := fwdHit z.1 y
  (t, front t z.1, z.2)

def weight (a y : ℝ) (z : C(I, ℝ) × C(I, ℝ)) :=
  density a (fwdHit z.1 y) (z.1 (fwdHit z.1 y))

theorem measurable_left (a y : ℝ) : Measurable (left a y) := by
  have hg := (continuous_shift a).measurable
  have ht := (measurable_fwdHit y).comp hg
  exact ht.prodMk ((continuous_front.measurable.comp (ht.prodMk hg)).prodMk
    (measurable_residual.comp (ht.prodMk measurable_id)))

theorem measurable_right (y : ℝ) : Measurable (right y) := by
  have ht : Measurable (fun z : C(I, ℝ) × C(I, ℝ) => fwdHit z.1 y) := (measurable_fwdHit y).comp measurable_fst
  exact ht.prodMk ((continuous_front.measurable.comp (ht.prodMk measurable_fst)).prodMk
    measurable_snd)

theorem eval_meas : Measurable (fun p : C(I, ℝ) × I => p.1 p.2) :=
  continuous_eval.measurable

theorem measurable_weight (a y : ℝ) : Measurable (weight a y) := by
  have ht : Measurable (fun z : C(I, ℝ) × C(I, ℝ) => fwdHit z.1 y) := (measurable_fwdHit y).comp measurable_fst
  have he : Measurable (fun p : C(I, ℝ) × I => p.1 p.2) := eval_meas
  have hv : Measurable (fun z : C(I, ℝ) × C(I, ℝ) => z.1 (fwdHit z.1 y)) := he.comp (measurable_fst.prodMk ht)
  have h := (measurable_density a).comp (ht.prodMk hv)
  exact h

theorem bridge_prob (hW : IsBrownianReal W P) (hc : ∀ ω, Continuous fun t => W t ω) :
    IsProbabilityMeasure (bridgeLaw P hc) :=
  (Measure.isProbabilityMeasure_map_iff (Regularity.aemeasurable_bridgePath hW hc)).2 inferInstance

theorem motion_prob (hW : IsBrownianReal W P) (hc : ∀ ω, Continuous fun t => W t ω) :
    IsProbabilityMeasure (motionLaw P hc) :=
  (Measure.isProbabilityMeasure_map_iff (aemeasurable_unitIntervalPath hW hc)).2 inferInstance

omit [IsProbabilityMeasure P] in
theorem motion_start (hW : IsBrownianReal W P) (hc : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ f ∂motionLaw P hc, f 0 = 0 := by
  apply (ae_map_iff (aemeasurable_unitIntervalPath hW hc)
    (measurableSet_eq_fun (continuous_eval_const (0 : I)).measurable measurable_const)).mpr
  filter_upwards [hW.eval_zero_ae_eq_zero] with ω h
  simp [unitIntervalPath, h]

omit [IsProbabilityMeasure P] in
theorem bridge_ends (hW : IsBrownianReal W P) (hc : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ f ∂bridgeLaw P hc, f 0 = 0 ∧ f 1 = 0 := by
  apply (ae_map_iff (Regularity.aemeasurable_bridgePath hW hc)
    ((measurableSet_eq_fun (continuous_eval_const (0 : I)).measurable measurable_const).inter
      (measurableSet_eq_fun (continuous_eval_const (1 : I)).measurable measurable_const))).mpr
  filter_upwards [hW.eval_zero_ae_eq_zero] with ω h
  simp [bridgePath, h]

theorem localized (hW : IsBrownianReal W P) (hc : ∀ ω, Continuous fun t => W t ω)
    (a y : ℝ) (hy : 0 < y) (δ : ℝ) (hδ : 0 < δ)
    (H : BoundedContinuousFunction ((I × C(I, ℝ) × C(I, ℝ))) ℝ≥0) :
    ∫⁻ f, (if δ < 1 - ((left a y f).1 : ℝ) then (H (left a y f) : ℝ≥0∞) else 0)
        ∂bridgeLaw P hc =
    ∫⁻ z, (if δ < 1 - ((right y z).1 : ℝ) then weight a y z * H (right y z) else 0)
        ∂(motionLaw P hc).prod (bridgeLaw P hc) := by
  have := bridge_prob hW hc
  have := motion_prob hW hc
  let F : (I × C(I, ℝ) × C(I, ℝ)) → ℝ≥0∞ := fun u => H u
  have hF : Continuous F := ENNReal.continuous_coe.comp H.continuous
  have hB (u : (I × C(I, ℝ) × C(I, ℝ))) : F u ≤ (nnDist H 0 : ℝ≥0∞) := by
    exact ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound H u)
  let p := fun f => endpointShiftedBridgePath f a
  have hp : Measurable p := (continuous_shift a).measurable
  have hs : ∀ᵐ f ∂bridgeLaw P hc, -y < p f 0 := by
    filter_upwards [bridge_ends hW hc] with f hf
    simpa [p, endpointShiftedBridgePath, hf.1] using neg_lt_zero.mpr hy
  have hl := gate_limit (bridgeLaw P hc) y δ hδ p hp hs
    (fun f t => F (t, front t (p f), residual t f))
    (fun t ht => hF.measurable.comp (ht.prodMk
      ((continuous_front.measurable.comp (ht.prodMk hp)).prodMk
        (measurable_residual.comp (ht.prodMk measurable_id)))))
    (fun f t ht => hF.continuousAt.comp
      (continuousAt_id.prodMk ((continuous_front.continuousAt.comp
        (continuousAt_id.prodMk continuousAt_const)).prodMk (continuousAt_residual t ht f))))
    _ ENNReal.coe_ne_top (fun _ _ _ => hB _)
  have hs' : ∀ᵐ z ∂(motionLaw P hc).prod (bridgeLaw P hc), -y < z.1 0 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (motion_start hW hc)] with z hz
    change z.1 0 = 0 at hz
    rw [hz]
    exact neg_lt_zero.mpr hy
  have he : Measurable (fun p : C(I, ℝ) × I => p.1 p.2) := eval_meas
  have hr := gate_limit ((motionLaw P hc).prod (bridgeLaw P hc)) y δ hδ Prod.fst
    measurable_fst hs' (fun z t => density a t (z.1 t) * F (t, front t z.1, z.2))
    (fun t ht => ((measurable_density a).comp
      (ht.prodMk (he.comp (measurable_fst.prodMk ht)))).mul (hF.measurable.comp
        (ht.prodMk ((continuous_front.measurable.comp (ht.prodMk measurable_fst)).prodMk
          measurable_snd))))
    (fun z t ht => ENNReal.Tendsto.mul (continuousAt_density a z.1 t ht).tendsto (Or.inr ENNReal.coe_ne_top)
      (hF.continuousAt.comp (continuousAt_id.prodMk
        ((continuous_front.continuousAt.comp
          (continuousAt_id.prodMk continuousAt_const)).prodMk continuousAt_const))).tendsto
      (Or.inr ENNReal.ofReal_ne_top))
    _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
    (fun z t ht => mul_le_mul' (density_le a δ hδ t (z.1 t) ht) (hB _))
  exact tendsto_nhds_unique (hl.congr' (Eventually.of_forall
    (finite_grid hW hc a y δ hδ F hF.measurable))) hr

theorem weighted_map {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : X → (I × C(I, ℝ) × C(I, ℝ))) (hp : Measurable p) (w : X → ℝ≥0∞) (hw : Measurable w)
    (H : (I × C(I, ℝ) × C(I, ℝ)) → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ d, H d ∂(μ.withDensity w).map p = ∫⁻ x, w x * H (p x) ∂μ := by
  rw [lintegral_map hH hp]
  exact lintegral_withDensity_eq_lintegral_mul μ hw (hH.comp hp)

theorem cutoff_limit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : X → (I × C(I, ℝ) × C(I, ℝ))) (hp : Measurable p) (F : X → ℝ≥0∞) (hF : Measurable F) :
    Tendsto (fun n : ℕ => ∫⁻ x, (if (n+1 : ℝ)⁻¹ < 1 - ((p x).1 : ℝ) then F x else 0) ∂μ)
      atTop (𝓝 (∫⁻ x, (if ((p x).1 : ℝ) < 1 then F x else 0) ∂μ)) := by
  have ht := continuous_subtypeVal.measurable.comp (measurable_fst.comp hp)
  have h := lintegral_event_posGap_cutoff_tendsto μ {x | ((p x).1 : ℝ) < 1}
    (measurableSet_lt ht measurable_const) (fun x => 1 - ((p x).1 : ℝ))
    (measurable_const.sub ht) F hF (ae_of_all _ fun _ hx => sub_pos.mpr hx)
  apply h.congr'
  filter_upwards [] with n
  apply lintegral_congr
  intro x
  simp only [and_iff_right_of_imp
    (show (n+1 : ℝ)⁻¹ < 1 - ((p x).1 : ℝ) → ((p x).1 : ℝ) < 1 from
      fun hh => sub_pos.mp (lt_trans (by positivity) hh))]

/-- Joint law at first passage, for every nonnegative measurable function of the time,
the entire prefix and the reversed normalized remainder. -/
theorem stopped (hW : IsBrownianReal W P) (hc : ∀ ω, Continuous fun t => W t ω)
    (a y : ℝ) (hy : 0 < y) (H : (I × C(I, ℝ) × C(I, ℝ)) → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ f, (if ((left a y f).1 : ℝ) < 1 then H (left a y f) else 0) ∂bridgeLaw P hc =
    ∫⁻ z, (if ((right y z).1 : ℝ) < 1 then weight a y z * H (right y z) else 0)
      ∂(motionLaw P hc).prod (bridgeLaw P hc) := by
  let B := bridgeLaw P hc
  let M := (motionLaw P hc).prod B
  have : IsProbabilityMeasure B := bridge_prob hW hc
  let L := left a y
  let R := right y
  have hl := measurable_left a y
  have hr := measurable_right y
  let E := {f | ((L f).1 : ℝ) < 1}
  have hE : MeasurableSet E := measurableSet_lt
    (continuous_subtypeVal.measurable.comp (measurable_fst.comp hl)) measurable_const
  let w := fun z => if ((R z).1 : ℝ) < 1 then weight a y z else 0
  have hw : Measurable w := Measurable.ite (measurableSet_lt
    (continuous_subtypeVal.measurable.comp (measurable_fst.comp hr)) measurable_const)
      (measurable_weight a y) measurable_const
  have hleft (F : (I × C(I, ℝ) × C(I, ℝ)) → ℝ≥0∞) (hF : Measurable F) :
      ∫⁻ d, F d ∂(B.restrict E).map L =
        ∫⁻ f, (if ((L f).1 : ℝ) < 1 then F (L f) else 0) ∂B := by
    rw [lintegral_map hF hl, ← lintegral_indicator hE]
    rfl
  have hright (F : (I × C(I, ℝ) × C(I, ℝ)) → ℝ≥0∞) (hF : Measurable F) :
      ∫⁻ d, F d ∂(M.withDensity w).map R =
        ∫⁻ z, (if ((R z).1 : ℝ) < 1 then weight a y z * F (R z) else 0) ∂M := by
    rw [weighted_map M R hr w hw F hF]
    simp only [w, ite_mul, zero_mul]
  have he : (B.restrict E).map L = (M.withDensity w).map R := by
    apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
    intro φ
    let F := fun d => (φ d : ℝ≥0∞)
    have hF : Measurable F := (ENNReal.continuous_coe.comp φ.continuous).measurable
    rw [hleft F hF, hright F hF]
    have h₁ := cutoff_limit B L hl (fun f => F (L f)) (hF.comp hl)
    have h₂ := cutoff_limit M R hr (fun z => weight a y z * F (R z))
      ((measurable_weight a y).mul (hF.comp hr))
    exact tendsto_nhds_unique (h₁.congr' (Eventually.of_forall fun n : ℕ =>
      localized hW hc a y hy (n+1 : ℝ)⁻¹ (by positivity) φ)) h₂
  exact (hleft H hH).symm.trans ((congrArg (fun μ : Measure ((I × C(I, ℝ) × C(I, ℝ))) => ∫⁻ d, H d ∂μ) he).trans
    (hright H hH))

end

end LISPowerLaw.Proofs.BridgeDecomp.HitSplit

end
