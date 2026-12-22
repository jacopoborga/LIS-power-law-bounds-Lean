module

public import LISPowerLaw.Proofs.BridgeLaw.ExcursionDensity

/-! Tail integrals for the Rayleigh density used by the uniform excursion law. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped unitInterval

namespace LISPowerLaw.Proofs.BridgeLaw

/-- The upper tail integral of the excursion density is the Brownian-bridge maximum tail. -/
theorem integral_excursionDensity_tail {x : ℝ} (hx : 0 ≤ x) :
    ∫ a in Ioi x, 4 * a * Real.exp (-2 * a ^ 2) = Real.exp (-2 * x ^ 2) := by
  let g : ℝ → ℝ := fun a => -Real.exp (-2 * a ^ 2)
  let g' : ℝ → ℝ := fun a => 4 * a * Real.exp (-2 * a ^ 2)
  have hderiv (a : ℝ) (_ha : a ∈ Ici x) : HasDerivAt g (g' a) a := by
    have hq : HasDerivAt (fun z : ℝ => -2 * z ^ 2) (-4 * a) a := by
      have h := ((hasDerivAt_id a).pow 2).const_mul (-2)
      convert h using 1
      · funext z
        simp [Function.id_def]
      · simp
        ring
    have he := (Real.hasDerivAt_exp (-2 * a ^ 2)).comp a hq
    have hfun : (fun z : ℝ => -Real.exp (-2 * z ^ 2)) =
        -(Real.exp ∘ fun z : ℝ => -2 * z ^ 2) := by
      funext z
      rfl
    change HasDerivAt (fun z : ℝ => -Real.exp (-2 * z ^ 2))
      (4 * a * Real.exp (-2 * a ^ 2)) a
    rw [hfun]
    have hneg := he.neg
    convert hneg using 1
    · ring
  have hpos (a : ℝ) (ha : a ∈ Ioi x) : 0 ≤ g' a := by
    have ha0 : 0 ≤ a := le_trans hx (le_of_lt ha)
    positivity
  have hsq : Tendsto (fun a : ℝ => a ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have harg : Tendsto (fun a : ℝ => -2 * a ^ 2) atTop atBot := by
    simpa only [Function.comp_def] using
      (tendsto_const_mul_atBot_of_neg (by norm_num : (-2 : ℝ) < 0)).mpr hsq
  have hlim : Tendsto g atTop (𝓝 0) := by
    change Tendsto (fun a : ℝ => -Real.exp (-2 * a ^ 2)) atTop (𝓝 0)
    simpa using (Real.tendsto_exp_atBot.comp harg).neg
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim
  simpa [g, g'] using hint
/-- The Rayleigh density measure has the same upper tails as the bridge maximum. -/
theorem excursionDensityMeasure_tail {x : ℝ} (hx : 0 ≤ x) :
    ((volume : Measure ℝ).withDensity fun a =>
      ENNReal.ofReal (Set.indicator (Set.Ici 0)
        (fun a => 4 * a * Real.exp (-2 * a ^ 2)) a)) (Ioi x) =
      ENNReal.ofReal (Real.exp (-2 * x ^ 2)) := by
  let g : ℝ → ℝ := fun a => -Real.exp (-2 * a ^ 2)
  let g' : ℝ → ℝ := fun a => 4 * a * Real.exp (-2 * a ^ 2)
  have hderiv (a : ℝ) (_ha : a ∈ Ici x) : HasDerivAt g (g' a) a := by
    have hq : HasDerivAt (fun z : ℝ => -2 * z ^ 2) (-4 * a) a := by
      have h := ((hasDerivAt_id a).pow 2).const_mul (-2)
      convert h using 1
      · funext z
        simp [Function.id_def]
      · simp
        ring
    have he := (Real.hasDerivAt_exp (-2 * a ^ 2)).comp a hq
    have hfun : (fun z : ℝ => -Real.exp (-2 * z ^ 2)) =
        -(Real.exp ∘ fun z : ℝ => -2 * z ^ 2) := by
      funext z
      rfl
    change HasDerivAt (fun z : ℝ => -Real.exp (-2 * z ^ 2))
      (4 * a * Real.exp (-2 * a ^ 2)) a
    rw [hfun]
    have hneg := he.neg
    convert hneg using 1
    · ring
  have hpos (a : ℝ) (ha : a ∈ Ioi x) : 0 ≤ g' a := by
    have ha0 : 0 ≤ a := le_trans hx (le_of_lt ha)
    positivity
  have hsq : Tendsto (fun a : ℝ => a ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have harg : Tendsto (fun a : ℝ => -2 * a ^ 2) atTop atBot := by
    simpa only [Function.comp_def] using
      (tendsto_const_mul_atBot_of_neg (by norm_num : (-2 : ℝ) < 0)).mpr hsq
  have hlim : Tendsto g atTop (𝓝 0) := by
    change Tendsto (fun a : ℝ => -Real.exp (-2 * a ^ 2)) atTop (𝓝 0)
    simpa using (Real.tendsto_exp_atBot.comp harg).neg
  have hint : Integrable g' (volume.restrict (Ioi x)) := by
    have hi := integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim
    simpa [IntegrableOn] using hi
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi x)] g' := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ha0 : 0 ≤ a := le_trans hx (le_of_lt ha)
    positivity
  have hmeasure :
      ((volume : Measure ℝ).withDensity fun a =>
        ENNReal.ofReal (Set.indicator (Set.Ici 0) g' a)) (Ioi x) =
        ∫⁻ a in Ioi x, ENNReal.ofReal (g' a) := by
    rw [withDensity_apply _ measurableSet_Ioi]
    have hEq : (fun a : ℝ => ENNReal.ofReal (Set.indicator (Set.Ici 0) g' a)) =ᵐ[
        volume.restrict (Ioi x)] fun a => ENNReal.ofReal (g' a) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      have ha0 : 0 ≤ a := le_trans hx (le_of_lt ha)
      simp [Set.indicator, ha0]
    exact lintegral_congr_ae hEq
  calc
    _ = ∫⁻ a in Ioi x, ENNReal.ofReal (g' a) := by
      simpa [g'] using hmeasure
    _ = ENNReal.ofReal (∫ a in Ioi x, g' a) :=
      (ofReal_integral_eq_lintegral_ofReal hint hnonneg).symm
    _ = ENNReal.ofReal (Real.exp (-2 * x ^ 2)) := by
      rw [integral_excursionDensity_tail hx]

/-- The excursion density defines a probability measure. -/
theorem isProbabilityMeasure_excursionDensity :
    IsProbabilityMeasure ((volume : Measure ℝ).withDensity fun a =>
      ENNReal.ofReal (Set.indicator (Set.Ici 0)
        (fun a => 4 * a * Real.exp (-2 * a ^ 2)) a)) := by
  let μ : Measure ℝ := (volume : Measure ℝ).withDensity fun a =>
    ENNReal.ofReal (Set.indicator (Set.Ici 0)
      (fun a => 4 * a * Real.exp (-2 * a ^ 2)) a)
  have hneg : μ (Iic (0 : ℝ)) = 0 := by
    rw [show μ = (volume : Measure ℝ).withDensity fun a =>
      ENNReal.ofReal (Set.indicator (Set.Ici 0)
        (fun a => 4 * a * Real.exp (-2 * a ^ 2)) a) by rfl]
    rw [withDensity_apply _ measurableSet_Iic]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem measurableSet_Iic] with a ha
    by_cases hzero : a = 0
    · simp [hzero, Set.indicator]
    · have hneg : a < 0 := lt_of_le_of_ne ha hzero
      simp [Set.indicator, not_le_of_gt hneg]
  have hae : (Set.univ : Set ℝ) =ᵐ[μ] Ioi 0 := by
    have hnot : ∀ᵐ a ∂μ, a ∉ Iic (0 : ℝ) :=
      (measure_eq_zero_iff_ae_notMem).mp hneg
    filter_upwards [hnot] with a ha
    simp only [mem_univ, true_iff, mem_Ioi]
    exact lt_of_not_ge ha
  have hmass : μ Set.univ = 1 := by
    have hcongr : μ Set.univ = μ (Ioi (0 : ℝ)) := measure_congr hae
    rw [hcongr, excursionDensityMeasure_tail (x := 0) (by norm_num)]
    norm_num
  change IsProbabilityMeasure μ
  exact ⟨hmass⟩

end LISPowerLaw.Proofs.BridgeLaw

end
