module

public import LISPowerLaw.Proofs.Renewal.RenewalMeasureEquation

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace LISPowerLaw.Proofs.Renewal

variable {U μ : Measure ℝ}

theorem cumulative_mono (hfin : ∀ x, U (Iic x) < ⊤) :
    Monotone (fun x => U.real (Iic x)) :=
  fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h) (hfin _).ne

theorem cumulative_difference (hfin : ∀ x, U (Iic x) < ⊤) (x d : ℝ) (hd : 0 ≤ d) :
    U.real (Iic (x + d)) - U.real (Iic x) = U.real (Ioc x (x + d)) := by
  have hs : Iic (x + d) \ Iic x = Ioc x (x + d) := by
    ext t
    simp [and_comm]
  rw [← hs, measureReal_sdiff (Iic_subset_Iic.mpr (le_add_of_nonneg_right hd))
    measurableSet_Iic (hfin _).ne]

/-- Express a cumulative convolution as an average of shifted cumulative masses. -/
theorem conv_Iic [SFinite U] [SFinite μ] (s : ℝ) :
    U.conv μ (Iic s) = ∫⁻ y, U (Iic (s - y)) ∂μ := by
  rw [Measure.conv_comm, Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.prod_apply (measurableSet_Iic.preimage (by fun_prop))]
  apply lintegral_congr
  intro y
  congr 1
  ext t
  simp only [mem_preimage, mem_Iic]
  rw [add_comm, le_sub_iff_add_le]

/-- The initial renewal at zero contributes one unit of expected cumulative
mass between the current level and the level one increment earlier. -/
theorem cumulative_drift [SFinite U] [IsProbabilityMeasure μ]
    (hfin : ∀ x, U (Iic x) < ⊤) (hn : ∀ᵐ y ∂μ, 0 ≤ y)
    (he : U = Measure.dirac 0 + U.conv μ) (s : ℝ) (hs : 0 ≤ s) :
    (∫ y, U.real (Iic s) - U.real (Iic (s - y)) ∂μ) = 1 := by
  have h : U (Iic s) = 1 + ∫⁻ y, U (Iic (s - y)) ∂μ := by
    have h' := congrArg (fun ν : Measure ℝ => ν (Iic s)) he
    simpa [add_apply, conv_Iic, hs] using h'
  have hf : (∫⁻ y, U (Iic (s - y)) ∂μ) < ⊤ := by
    exact lt_of_le_of_lt (le_add_self.trans h.ge) (hfin s)
  have hi : Integrable (fun y => U.real (Iic (s - y))) μ := by
    refine (integrable_const (U.real (Iic s))).mono'
      ((cumulative_mono hfin).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
    filter_upwards [hn] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact cumulative_mono hfin (sub_le_self _ hy)
  have hm : Monotone (fun t => U (Iic t)) := fun _ _ hst =>
    measure_mono (Iic_subset_Iic.mpr hst)
  rw [integral_sub (integrable_const _) hi, integral_const]
  simp only [Measure.real]
  rw [integral_toReal (f := fun y => U (Iic (s - y))) (hm.measurable.comp (measurable_const.sub measurable_id)).aemeasurable
    (.of_forall fun _ => hfin _), h, ENNReal.toReal_add ENNReal.one_ne_top hf.ne]
  simp

/-- Uniform interval bounds in real form for the cumulative renewal function. -/
theorem cumulative_increment_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hnonneg : ∀ i, 0 ≤ᵐ[P] X i)
    (hl : ∀ r : ℝ, 0 < r → P {ω | ∀ k : ℤ, X 0 ω ≠ k * r} ≠ 0)
    (d : ℝ) (hd : 0 < d) :
    ∃ K : ℝ≥0, ∀ x, (renewalMeasure P X).real (Iic (x + d)) -
      (renewalMeasure P X).real (Iic x) ≤ (K : ℝ) := by
  let q := ∫ ω, Real.exp (-X 0 ω) ∂P
  let C := ENNReal.ofReal (Real.exp d) * (1 - ENNReal.ofReal q)⁻¹
  have hq : ENNReal.ofReal q < 1 := ENNReal.ofReal_lt_one.mpr
    (integral_exp_neg_lt_one P (X 0) (hX 0) (hnonneg 0) hl)
  have hC : C < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hq))
  refine ⟨C.toNNReal, fun x => ?_⟩
  rw [cumulative_difference (renewalMeasure_Iic_lt_top P X hX hindep hident hnonneg hl) x d hd.le,
    Measure.real, renewalMeasure_apply P X hX _ measurableSet_Ioc]
  exact ENNReal.toReal_mono hC.ne
    (renewal_Ioc_mass_le_laplace_geometric P X hX hindep hident hnonneg hl x d)

end LISPowerLaw.Proofs.Renewal

end
