module

public import LISPowerLaw.Proofs.Paper.PSSMP.ScaledLaw

/-! Recover the tagged history up to a deterministic height from the outside data.
At the cut use the actual endpoints. Below it use the lower view at a rational
index above the desired level. The child scaling formula then gives the future.
Finally extend branching to arbitrary joint tests by identifying the product law. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.PSSMP

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw TagBranching
open scoped unitInterval ENNReal NNReal

theorem exists_outside_length (a h : ℝ) (ha : a ≤ h) :
    ∃ f : OutsideSpace → ℝ≥0, Measurable f ∧
      ∀ (e : C(I, ℝ)) (u : I), u ∈ Set.Ioo (0 : I) 1 → h < e u →
        f (outside e u h) = (taggedFragmentLength e u a).toNNReal := by
  rcases ha.eq_or_lt with rfl | hlt
  · refine ⟨fun o => (o.2.1 - o.1).toNNReal,
      (measurable_snd.fst.sub measurable_fst).real_toNNReal, ?_⟩
    intro e u hu hl
    rw [TaggedLaw.taggedFragmentLength_eq_endpointWidth_of_active e u _ hu hl]
    rfl
  obtain ⟨n, hn⟩ := exists_nat_gt a
  let q : Set.Ici (0 : ℚ) := ⟨n, by simp⟩
  have hq : a ≤ ((q : ℚ) : ℝ) := by simpa [q] using hn.le
  let ends := fun o => (lowerView h a o).2 q
  have hm : Measurable ends := (measurable_pi_apply q).comp (measurable_lowerView h a).snd
  refine ⟨fun o => ((↑(ends o).2 : ℝ) - ↑(ends o).1).toNNReal,
    ((measurable_subtypeVal.comp hm.snd).sub (measurable_subtypeVal.comp hm.fst)).real_toNNReal,
    ?_⟩
  intro e u hu hl
  rw [TaggedLaw.taggedFragmentLength_eq_endpointWidth_of_active e u _ hu (hlt.trans hl)]
  simp only [ends, lowerView_eq hlt hu hl, pastView, min_eq_right hq]
  rfl

theorem exists_outside_history (x s : ℝ≥0) :
    ∃ H : OutsideSpace → Set.Iic s → ℝ≥0, Measurable H ∧
      ∀ (e : C(I, ℝ)) (u : I), u ∈ Set.Ioo (0 : I) 1 → height x s < e u →
        H (outside e u (height x s)) = fun v : Set.Iic s => scaled x (⇑e, u) v := by
  choose F hF hEq using fun v : Set.Iic s =>
    exists_outside_length (height x v) (height x s) (height_mono x v.property)
  refine ⟨fun o v => x * F v o, measurable_pi_iff.mpr fun v =>
    measurable_const.mul (hF v), ?_⟩
  intro e u hu hl
  funext v
  simp only [hEq v e u hu hl, scaled_apply]

theorem height_mul_width (x t : ℝ≥0) (w : ℝ) (hw : 0 ≤ w) :
    height (x * w.toNNReal) t = height x t / Real.sqrt w := by
  rw [height, NNReal.coe_mul, Real.coe_toNNReal _ hw, Real.sqrt_mul x.coe_nonneg,
    ← div_div]
  rfl

theorem scaled_future (x s t : ℝ≥0) (e : C(I, ℝ)) (u : I)
    (hp : ∀ a : I, a ∈ Set.Ioo (0 : I) 1 → 0 < e a)
    (hu : u ∈ Set.Ioo (0 : I) 1) (hl : height x s < e u) :
    scaled x (⇑e, u) (s + t) =
      scaled (scaled x (⇑e, u) s)
        (childPath e u (height x s), childTag e u (height x s)) t := by
  have hc : Continuous (childPath e u (height x s)) := by
    unfold childPath
    fun_prop
  have hw : 0 ≤ taggedFragmentLength e u (height x s) := ENNReal.toReal_nonneg
  rw [scaled_apply, height_add, TaggedLaw.taggedFragmentLength_add_eq_mul_child e hp u hu
    _ (height_nonneg x s) hl _ (height_nonneg x t), Real.toNNReal_mul hw,
    ← mul_assoc, scaled_apply]
  simp only [scaled, decodePath_mk _ hc, height_mul_width x t _ hw]
  rfl

theorem lintegral_joint_child
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (hm : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hi : IndepFun (fun ω t => e ω t) U P)
    (h : ℝ) (hh : 0 < h)
    (F : ChildSpace × OutsideSpace → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω in {ω | h < e ω (U ω)},
      F ((childPath (e ω) (U ω) h, childTag (e ω) (U ω) h),
        outside (e ω) (U ω) h) ∂P) =
    ∫⁻ ω in {ω | h < e ω (U ω)},
      ∫⁻ z, F (z, outside (e ω) (U ω) h) ∂P.map (sample e U) ∂P := by
  let R := P.restrict {ω | h < e ω (U ω)}
  let Y := fun ω => outside (e ω) (U ω) h
  let Z := fun ω => ((childPath (e ω) (U ω) h, childTag (e ω) (U ω) h), Y ω)
  have hX : AEMeasurable (sample e U) P := aemeasurable_rawPathTag_of_uniformTag e U hm hU
  have hY : AEMeasurable Y R := aemeasurable_outside_of_uniformTag e U h hm hU
  have hZ : AEMeasurable Z R := aemeasurable_childOutside_liveTag e U h hm hU
  have hprod : R.map Z = (P.map (sample e U)).prod (R.map Y) := by
    apply child_outside_law_ext
    intro f g hf hg
    have hfg : Measurable (fun z : ChildSpace × OutsideSpace => f z.1 * g z.2) :=
      (hf.meas.comp measurable_fst).mul (hg.meas.comp measurable_snd)
    rw [lintegral_map' hfg.aemeasurable hZ, lintegral_map' hf.meas.aemeasurable hX,
      lintegral_map' hg.meas.aemeasurable hY]
    exact lintegral_child_mul_outside P e U hm he hU hi h hh f hf.meas g hg.meas
  calc
    _ = ∫⁻ z, F z ∂R.map Z := (lintegral_map' hF.aemeasurable hZ).symm
    _ = _ := by
      rw [hprod, lintegral_prod_symm' F hF, lintegral_map' hF.lintegral_prod_left'.aemeasurable hY]

end LISPowerLaw.Proofs.Paper.PSSMP

end
