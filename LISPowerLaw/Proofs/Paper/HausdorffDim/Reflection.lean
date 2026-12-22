module

public import LISPowerLaw.Proofs.BridgeLaw.ContinuousGridLimit

/-! A uniform small-fluctuation estimate on a deterministic forward window. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.HausdorffDim

open LISPowerLaw MeasureTheory ProbabilityTheory Filter Topology Set
open scoped unitInterval ENNReal NNReal

noncomputable section

open BridgeLaw Regularity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ}

theorem gaussian_interval (x : ℝ) (hx : 0 ≤ x) :
    gaussianReal 0 1 (Iic x) - gaussianReal 0 1 (Ici x) ≤
      ENNReal.ofReal ((2 * (Real.sqrt (2 * Real.pi))⁻¹) * x) := by
  have hneg : gaussianReal 0 1 (Ici x) = gaussianReal 0 1 (Iic (-x)) := by
    have h : (gaussianReal 0 1).map (fun z => -z) = gaussianReal 0 1 := by
      simp [gaussianReal_map_neg]
    conv_lhs => rw [← h, Measure.map_apply (by fun_prop) measurableSet_Ici]
    congr 1
    ext z
    simp
  have hs : Iic (-x) ⊆ Iic x := Iic_subset_Iic.mpr (by linarith)
  rw [hneg, ← measure_sdiff hs measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _),
    Iic_sdiff_Iic, gaussianReal_apply _ one_ne_zero]
  calc
    _ ≤ ∫⁻ _ in Ioc (-x) x, ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
      apply lintegral_mono
      intro z
      apply ENNReal.ofReal_le_ofReal
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
      ring_nf

/-- Reflection at the threshold with the same terminal cutoff leaves only
a centered Gaussian interval for paths staying below that threshold. -/
theorem small_max (hW : IsBrownianReal W P) (hc : ∀ ω, Continuous fun t => W t ω)
    (x : ℝ) (hx : 0 ≤ x) :
    P {ω | pathMaximum (centeredBrownianPath W hc ω) < x} ≤
      ENNReal.ofReal ((2 * (Real.sqrt (2 * Real.pi))⁻¹) * x) := by
  let A := {ω | x ≤ pathMaximum (centeredBrownianPath W hc ω) ∧ W 1 ω - W 0 ω ≤ x}
  let B := {ω | W 1 ω - W 0 ω ≤ x}
  have hA : P A = gaussianReal 0 1 (Ici x) := by
    simpa [A, show 2 * x - x = x by ring] using
      measure_brownian_continuous_max_reflection hW hc hx le_rfl
  have hB : P B = gaussianReal 0 1 (Iic x) := by
    have h : HasLaw (W 1 - W 0) (gaussianReal 0 1) P := by
      simpa using hW.hasLaw_sub 1 0
    exact h.measure_eq measurableSet_Iic
  have hm : AEMeasurable (centeredBrownianPath W hc) P :=
    aemeasurable_continuous_path
      (X := fun ω t => W (t : ℝ).toNNReal ω - W 0 ω)
      (fun t => (hW.aemeasurable _).sub (hW.aemeasurable _))
      (fun ω => (centeredBrownianPath W hc ω).continuous)
  have hN : NullMeasurableSet A P :=
    ((pathMaximum_lipschitz.continuous.measurable.comp_aemeasurable hm).nullMeasurable
      measurableSet_Ici).inter
      (((hW.aemeasurable 1).sub (hW.aemeasurable 0)).nullMeasurable measurableSet_Iic)
  have hs : {ω | pathMaximum (centeredBrownianPath W hc ω) < x} ⊆ B \ A := by
    intro ω h
    have ht := le_pathMaximum (centeredBrownianPath W hc ω) 1
    refine ⟨?_, fun ha => not_le.mpr h ha.1⟩
    change W 1 ω - W 0 ω ≤ x
    exact le_trans (by simpa [centeredBrownianPath] using ht) (le_of_lt h)
  refine (measure_mono hs).trans ?_
  rw [measure_sdiff (show A ⊆ B from fun _ h => h.2) hN (measure_ne_top _ _), hA, hB]
  exact gaussian_interval x hx

def smallDrop (u : I) (δ x : ℝ) : Set C(I, ℝ) :=
  {f | (u : ℝ) + δ ≤ 1 ∧ ∀ t : I, u ≤ t → (t : ℝ) ≤ u + δ → f u - f t ≤ x}

theorem measurableSet_smallDrop (u : I) (δ x : ℝ) : MeasurableSet (smallDrop u δ x) := by
  have he : smallDrop u δ x =
      {f : C(I, ℝ) | (u : ℝ) + δ ≤ 1} ∩
      ⋂ t : I, ⋂ (_ : u ≤ t), ⋂ (_ : (t : ℝ) ≤ u + δ), {f : C(I, ℝ) | f u - f t ≤ x} := by
    ext
    simp [smallDrop]
  rw [he]
  refine MeasurableSet.inter (isClosed_le continuous_const continuous_const).measurableSet ?_
  apply IsClosed.measurableSet
  refine isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  exact isClosed_le ((continuous_eval_const u).sub (continuous_eval_const t)) continuous_const

def dropConstant (δ : ℝ) := 2 * (Real.sqrt (2 * Real.pi))⁻¹ * (2 * (Real.sqrt δ)⁻¹)

theorem measure_smallDrop (hW : IsBrownianReal W P) (hc : ∀ ω, Continuous fun t => W t ω)
    (u : I) {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    (P.map (brownianUnitPath W hc)) (smallDrop u δ x) ≤ ENNReal.ofReal (dropConstant δ * x) := by
  let a := (u : ℝ).toNNReal
  let d := δ.toNNReal
  let V := fun t ω => (Real.sqrt (d : ℝ))⁻¹ * (-(W (a + d * t) ω - W a ω))
  have hd : (d : ℝ) = δ := Real.coe_toNNReal _ hδ.le
  have hV : IsBrownianReal V P :=
    ((hW.shift a).neg.smul (show d ≠ 0 by unfold d; positivity))
  have hv : ∀ ω, Continuous fun t => V t ω := by
    intro ω
    unfold V
    have := hc ω
    fun_prop
  have hmeas : AEMeasurable (brownianUnitPath W hc) P :=
    aemeasurable_continuous_path (X := fun ω t => W (t : ℝ).toNNReal ω)
      (fun _ => hW.aemeasurable _) (fun ω => (brownianUnitPath W hc ω).continuous)
  rw [Measure.map_apply_of_aemeasurable hmeas (measurableSet_smallDrop _ _ _)]
  let z := 2 * (Real.sqrt δ)⁻¹ * x
  have hz : 0 < z := by unfold z; positivity
  have hs : brownianUnitPath W hc ⁻¹' smallDrop u δ x ⊆
      {ω | pathMaximum (centeredBrownianPath V hv ω) < z} := by
    intro ω h
    let s := pathMaximumPoint (centeredBrownianPath V hv ω)
    let t : I := ⟨(u : ℝ) + δ * s, add_nonneg u.2.1 (mul_nonneg hδ.le s.2.1),
      (add_le_add_right (mul_le_of_le_one_right hδ.le s.2.2) _).trans h.1⟩
    have ht : (t : ℝ).toNNReal = a + d * (s : ℝ).toNNReal := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ t.2.1, NNReal.coe_add, NNReal.coe_mul, hd,
        Real.coe_toNNReal _ s.2.1, show (a : ℝ) = u from Real.coe_toNNReal _ u.2.1]
    have he := h.2 t (le_add_of_nonneg_right (mul_nonneg hδ.le s.2.1))
      (add_le_add_right (mul_le_of_le_one_right hδ.le s.2.2) _)
    change W a ω - W (t : ℝ).toNNReal ω ≤ x at he
    rw [ht] at he
    change V (s : ℝ).toNNReal ω - V 0 ω < z
    simp only [V, hd, mul_zero, add_zero, sub_self, sub_zero, neg_sub]
    have hh := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (Real.sqrt δ)⁻¹)
    unfold z
    linarith
  refine (measure_mono hs).trans ((small_max hV hv z hz.le).trans ?_)
  unfold z dropConstant
  exact le_of_eq (by ring_nf)

end

end LISPowerLaw.Proofs.Paper.HausdorffDim

end
