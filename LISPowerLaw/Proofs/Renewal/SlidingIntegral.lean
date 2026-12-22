module

public import LISPowerLaw.Proofs.Renewal.Drift

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace LISPowerLaw.Proofs.Renewal

/-- Integral of the cumulative mass over a moving interval. -/
noncomputable def slidingIntegral (F : ℝ → ℝ) (d x : ℝ) : ℝ :=
  ∫ s in x..x + d, F s

variable {F : ℝ → ℝ} {d : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Sliding integrals are Lipschitz whenever the mass of each interval
of the given length is bounded uniformly. -/
theorem lipschitz_slidingIntegral (hF : Monotone F) (hd : 0 < d) {K : ℝ≥0}
    (hb : ∀ x, F (x + d) - F x ≤ (K : ℝ)) : LipschitzWith K (slidingIntegral F d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hi : Monotone (fun s => F (s + d)) := hF.comp (monotone_id.add_const d)
  rw [Real.dist_eq, Real.dist_eq, slidingIntegral, slidingIntegral,
    intervalIntegral.integral_interval_sub_interval_comm' hF.intervalIntegrable
      hF.intervalIntegrable hF.intervalIntegrable,
    ← intervalIntegral.integral_comp_add_right,
    ← intervalIntegral.integral_sub hi.intervalIntegrable hF.intervalIntegrable,
    ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro s _
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hF (le_add_of_nonneg_right hd.le)))]
  exact hb s

theorem slidingIntegral_bounds (hF : Monotone F) (hd : 0 < d) (x : ℝ) :
    d * F x ≤ slidingIntegral F d x ∧ slidingIntegral F d x ≤ d * F (x + d) := by
  have hx := le_add_of_nonneg_right (a := x) hd.le
  constructor
  · have h := intervalIntegral.integral_mono_on (μ := volume) hx
      (intervalIntegrable_const (c := F x)) hF.intervalIntegrable (fun s hs => hF hs.1)
    simpa [slidingIntegral] using h
  · have h := intervalIntegral.integral_mono_on (μ := volume) hx hF.intervalIntegrable
      (intervalIntegrable_const (c := F (x + d))) (fun s hs => hF hs.2)
    simpa [slidingIntegral] using h

/-- Integrate the renewal equation on the moving interval. The initial
unit atom gives a drift equal to the length of the interval. -/
theorem slidingIntegral_drift (hF : Monotone F) (hpos : ∀ s, 0 ≤ F s) (hd : 0 < d)
    (hn : ∀ᵐ y ∂μ, 0 ≤ y) (he : ∀ s, 0 ≤ s → (∫ y, F s - F (s - y) ∂μ) = 1)
    (x : ℝ) (hx : 0 ≤ x) :
    (∫ y, slidingIntegral F d x - slidingIntegral F d (x - y) ∂μ) = d := by
  let ν : Measure ℝ := volume.restrict (Ioc x (x + d))
  let G := fun y s => F s - F (s - y)
  have hxd : x ≤ x + d := le_add_of_nonneg_right hd.le
  have hi : Integrable (Function.uncurry G) (μ.prod ν) := by
    have hm := hF.measurable
    apply (integrable_const (μ := μ.prod ν) (F (x + d))).mono'
    · exact (hm.comp measurable_snd |>.sub
        (hm.comp (measurable_snd.sub measurable_fst))).aestronglyMeasurable
    have hs : ∀ᵐ s ∂ν, s ∈ Ioc x (x + d) := ae_restrict_mem measurableSet_Ioc
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn,
      Measure.quasiMeasurePreserving_snd.ae hs] with p hp hq
    change ‖F p.2 - F (p.2 - p.1)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hF (sub_le_self _ hp)))]
    exact (sub_le_self _ (hpos _)).trans (hF hq.2)
  have heq (y : ℝ) :
      slidingIntegral F d x - slidingIntegral F d (x - y) = ∫ s, G y s ∂ν := by
    have hfy : Monotone (fun s => F (s - y)) := fun _ _ h => hF (sub_le_sub h le_rfl)
    unfold ν G slidingIntegral
    rw [← intervalIntegral.integral_of_le hxd,
        intervalIntegral.integral_sub hF.intervalIntegrable hfy.intervalIntegrable,
        intervalIntegral.integral_comp_sub_right, sub_add_eq_add_sub]
  simp_rw [heq]
  rw [integral_integral_swap (f := G) hi]
  calc
    _ = ∫ _s, (1 : ℝ) ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := x)
        (b := x + d))] with s hs
      exact he s (hx.trans hs.1.le)
    _ = d := by
      unfold ν
      rw [← intervalIntegral.integral_of_le hxd, intervalIntegral.integral_const]
      simp

/-- Bounds by forward and backward averages remove the smoothing, including
at atoms of the original cumulative function. -/
theorem tendsto_difference_of_sliding (hF : Monotone F) {m : ℝ} (hm : 0 < m)
    (ht : ∀ d : ℝ, 0 < d → ∀ a : ℝ, Tendsto
      (fun x => slidingIntegral F d (x + a) - slidingIntegral F d x) atTop
        (𝓝 (a * (d / m)))) (h : ℝ) :
    Tendsto (fun x => F (x + h) - F x) atTop (𝓝 (h / m)) := by
  have hav (d : ℝ) (hd : 0 < d) (a : ℝ) :
      Tendsto (fun x => (slidingIntegral F d (x + a) - slidingIntegral F d x) / d)
        atTop (𝓝 (a / m)) := by
    convert (ht d hd a).div_const d using 2
    field_simp
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hb' := (lt_div_iff₀ hm).mp hb
    let d := (h - b * m) / 2
    have hd : 0 < d := by dsimp [d]; linarith
    have hbd : b < (h - d) / m := (lt_div_iff₀ hm).mpr (by dsimp [d]; linarith)
    filter_upwards [(hav d hd (h - d)).eventually (Ioi_mem_nhds hbd)] with x hx
    apply lt_of_lt_of_le hx
    apply (div_le_iff₀ hd).mpr
    have h₁ := (slidingIntegral_bounds hF hd (x + (h - d))).2
    rw [show x + (h - d) + d = x + h by ring] at h₁
    linarith [(slidingIntegral_bounds hF hd x).1]
  · intro b hb
    have hb' := (div_lt_iff₀ hm).mp hb
    let d := (b * m - h) / 2
    have hd : 0 < d := by dsimp [d]; linarith
    have hbd : (h + d) / m < b := (div_lt_iff₀ hm).mpr (by dsimp [d]; linarith)
    have ht' : Tendsto (fun x : ℝ => x - d) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-d) tendsto_id
    filter_upwards [((hav d hd (h + d)).comp ht').eventually (Iio_mem_nhds hbd)] with x hx
    apply lt_of_le_of_lt _ hx
    dsimp only [Function.comp_apply]
    apply (le_div_iff₀ hd).mpr
    have h₁ := (slidingIntegral_bounds hF hd (x - d)).2
    rw [sub_add_cancel] at h₁
    rw [show x - d + (h + d) = x + h by ring]
    linarith [(slidingIntegral_bounds hF hd (x + h)).1]

/-- A monotone cumulative function with uniformly bounded increments
and unit renewal drift has asymptotically linear increments. -/
theorem tendsto_difference_of_renewal_drift (hF : Monotone F) (hpos : ∀ s, 0 ≤ F s)
    (hb : ∀ d : ℝ, 0 < d → ∃ K : ℝ≥0, ∀ x, F (x + d) - F x ≤ (K : ℝ))
    (hn : ∀ᵐ y ∂μ, 0 ≤ y) (hi : Integrable (fun y => y) μ)
    (hm : 0 < ∫ y, y ∂μ) (hl : ∀ r : ℝ, 0 < r → μ {y | ∀ k : ℤ, y ≠ k * r} ≠ 0)
    (he : ∀ s, 0 ≤ s → (∫ y, F s - F (s - y) ∂μ) = 1) (h : ℝ) :
    Tendsto (fun x => F (x + h) - F x) atTop (𝓝 (h / ∫ y, y ∂μ)) := by
  apply tendsto_difference_of_sliding hF hm _ h
  intro d hd a
  obtain ⟨K, hK⟩ := hb d hd
  exact tendsto_increment_of_drift (lipschitz_slidingIntegral hF hd hK) hi hm hl
    ((eventually_ge_atTop 0).mono (slidingIntegral_drift hF hpos hd hn he)) a

end LISPowerLaw.Proofs.Renewal

end
