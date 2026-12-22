module

public import LISPowerLaw.Proofs.Lemma25.TiltModel
public import LISPowerLaw.Proofs.Lemma25.InfiniteOccupationIntegral

@[expose] public section

namespace LISPowerLaw.Proofs.Lemma25
open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {η : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))}
  {Q : Measure Ω'} {X : ℝ≥0 → Ω' → ℝ} {a aStar : ℝ}
  (hη : IsSubordinatorLM η P ν) (haStar : 0 < aStar)
  (hext : Integrable (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
  (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a)
  (hX : IsSubordinatorLM X Q (tiltedLevy ν aStar))

include hη haStar hext hval hX in
theorem tilted_sublevel_eq (t : ℝ≥0) (r : ℝ) :
    Q {ω | X t ω ≤ r} = finiteTiltMeasure P η a aStar t {ω | η t ω ≤ r} := by
  have hac : finiteTiltMeasure P η a aStar t ≪ P := withDensity_absolutelyContinuous _ _
  have h := congrArg (fun μ : Measure ℝ => μ (Set.Iic r))
    (tilted_state_law hη haStar hext hval hX t t le_rfl)
  rw [Measure.map_apply_of_aemeasurable
    ((subordinator_time_aemeasurable P η ν hη t).mono_ac hac) measurableSet_Iic,
    Measure.map_apply_of_aemeasurable (subordinator_time_aemeasurable Q X _ hX t)
      measurableSet_Iic] at h
  exact h.symm

include hη haStar hext hval hX in
/-- Exponential decay gives genuine integrability on the whole time axis
for the initial band and every translate. -/
theorem tilted_band_integrable (ha : 0 < a) (r : ℝ) :
    IntegrableOn (fun t : ℝ =>
      (Q {ω | X t.toNNReal ω ∈ Set.Icc r (r+1)}).toReal) (Set.Ioi 0) volume := by
  have := hX.1
  have hg := (integrableOn_exp_mul_Ioi (show -a < 0 by linarith) 0).const_mul
    (Real.exp (aStar * (r+1)))
  have hm := (subordinator_closed_band_probability_toReal_measurable Q X _ hX r).comp
    measurable_real_toNNReal
  apply hg.mono' hm.aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [Function.comp_apply]
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, ← Real.exp_add]
  refine (ENNReal.toReal_mono (measure_ne_top Q {ω | X t.toNNReal ω ≤ r+1})
    (measure_mono (s := {ω | X t.toNNReal ω ∈ Set.Icc r (r+1)}) fun _ h => h.2)).trans ?_
  rw [tilted_sublevel_eq hη haStar hext hval hX]
  have h := finite_tilt_horizon_state_toReal_le_exp_decay P η ν hη haStar hext hval
    t.toNNReal t.toNNReal le_rfl (r+1)
  rw [Real.coe_toNNReal _ (le_of_lt ht)] at h
  exact h.trans_eq (by congr 1; ring)

theorem lintegral_nnreal_time (f : ℝ≥0 → ℝ≥0∞) :
    (∫⁻ t, f t ∂lebesgueNNRealM) = ∫⁻ t in Set.Ioi (0 : ℝ), f t.toNNReal := by
  have he := LISPowerLaw.Proofs.PoissonTime.nnreal_toReal_measurableEmbedding_time
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici, ← NNReal.range_coe, ← he.map_comap,
    he.lintegral_map]
  simp only [Real.toNNReal_coe, lebesgueNNRealM]

include hη haStar hext hval hX in
/-- Closed unit bands have a uniform potential bound, including both endpoints. -/
theorem tilted_band_potential_le (ha : 0 < a) (r : ℝ) :
    (∫⁻ t, Q {ω | X t ω ∈ Set.Icc r (r+1)} ∂lebesgueNNRealM) ≤
      ENNReal.ofReal (Real.exp aStar / a) := by
  have := hX.1
  have hi := tilted_band_integrable hη haStar hext hval hX ha r
  have hi0 := tilted_band_integrable hη haStar hext hval hX ha 0
  rw [zero_add] at hi0
  have hshift := subordinator_shifted_band_integral_Ioi_le Q X _ hX r hi0
  have heq (t : ℝ≥0) : Q {ω | X t ω ∈ Set.Icc (0 : ℝ) 1} =
      finiteTiltMeasure P η a aStar t {ω | η t ω ≤ 1} := by
    rw [← tilted_sublevel_eq hη haStar hext hval hX]
    apply measure_congr
    filter_upwards [hX.2.1] with ω hp
    have h0 : 0 ≤ X t ω := by rw [← hp.1]; exact hp.2.1 bot_le
    simp [h0]
  simp_rw [heq] at hshift
  have hbound := hshift.trans (finite_tilt_initial_unit_potential_le P η ν hη ha haStar hext hval)
  have h := ENNReal.ofReal_le_ofReal hbound
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => ENNReal.toReal_nonneg)] at h
  rw [lintegral_nnreal_time]
  simpa only [ENNReal.ofReal_toReal (measure_ne_top Q _)] using h

end LISPowerLaw.Proofs.Lemma25

end
