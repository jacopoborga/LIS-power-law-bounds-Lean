module

public import LISPowerLaw.Proofs.Lemma25.TiltTransform
public import LISPowerLaw.Proofs.PoissonTime.Subordinator

@[expose] public section

namespace LISPowerLaw.Proofs.Lemma25
open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- The Lévy measure after the exponential change of measure. -/
noncomputable def tiltedLevy (ν : Measure (Set.Ioi (0 : ℝ))) (aStar : ℝ) :=
  ν.withDensity (fun z => ENNReal.ofReal (Real.exp (aStar * (z : ℝ))))

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {η : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))}
  {Q : Measure Ω'} {X : ℝ≥0 → Ω' → ℝ} {a aStar : ℝ}
  (hη : IsSubordinatorLM η P ν) (haStar : 0 < aStar)
  (hext : Integrable (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
  (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a)
  (hX : IsSubordinatorLM X Q (tiltedLevy ν aStar))

theorem tiltedLevy_ne_zero (hν : ν ≠ 0) (aStar : ℝ) : tiltedLevy ν aStar ≠ 0 := by
  intro h
  have : NeZero ν := ⟨hν⟩
  obtain ⟨z, hz⟩ := ((withDensity_eq_zero_iff (by fun_prop)).mp
    (show ν.withDensity (fun z => ENNReal.ofReal (Real.exp (aStar * (z : ℝ)))) = 0
      from h)).exists
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hz

include hη hext hval in
theorem tiltedLevy_integrable_defect :
    Integrable (fun z : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(z : ℝ)))
      (tiltedLevy ν aStar) := by
  unfold tiltedLevy
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simpa only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), neg_one_mul] using
    (tilted_laplace_integral P η ν hη hext hval 1 1 zero_le_one).2.1

include hη haStar hext hval hX in
/-- Each finite tilt agrees on earlier coordinates with the common tilted process. -/
theorem tilted_state_law (t n : ℝ≥0) (ht : t ≤ n) :
    (finiteTiltMeasure P η a aStar n).map (η t) = Q.map (X t) := by
  let R := finiteTiltMeasure P η a aStar n
  have hR : IsProbabilityMeasure R :=
    finite_tilt_measure_isProbabilityMeasure P η ν hη haStar hext hval n
  have hac : R ≪ P := withDensity_absolutelyContinuous _ _
  have hm := (subordinator_time_aemeasurable P η ν hη t).mono_ac hac
  have hm' := subordinator_time_aemeasurable Q X _ hX t
  have : IsProbabilityMeasure (R.map (η t)) :=
    (show HasLaw (η t) (R.map (η t)) R from ⟨hm, rfl⟩).isProbabilityMeasure_iff.mp hR
  have : IsProbabilityMeasure (Q.map (X t)) :=
    (show HasLaw (X t) (Q.map (X t)) Q from ⟨hm', rfl⟩).isProbabilityMeasure_iff.mp hX.1
  change R.map (η t) = _
  apply measure_eq_of_laplace_eq
  · rw [Measure.map_apply_of_aemeasurable hm (show MeasurableSet {x : ℝ | x < 0} from measurableSet_Iio)]
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hac.ae_le hη.2.1] with ω hω
    exact not_lt.mpr (hω.1 ▸ hω.2.1 (show (0 : ℝ≥0) ≤ t from bot_le) : 0 ≤ η t ω)
  · rw [Measure.map_apply_of_aemeasurable hm' (show MeasurableSet {x : ℝ | x < 0} from measurableSet_Iio)]
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hX.2.1] with ω hω
    exact not_lt.mpr (hω.1 ▸ hω.2.1 (show (0 : ℝ≥0) ≤ t from bot_le) : 0 ≤ X t ω)
  · intro q hq
    have hf : Measurable (fun x : ℝ => Real.exp (-q * x)) := by fun_prop
    rw [integral_map hm hf.aestronglyMeasurable, integral_map hm' hf.aestronglyMeasurable,
      finite_tilt_laplace_transform P η ν hη haStar hext hval t n ht q hq,
      (hX.2.2.2.2 t q hq).2.2]
    unfold tiltedLevy
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

private theorem map_density_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : AEMeasurable f μ)
    {d : β → ℝ≥0∞} (hd : Measurable d) :
    (μ.withDensity (d ∘ f)).map f = (μ.map f).withDensity d := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map' hg.aemeasurable (hf.mono_ac (withDensity_absolutelyContinuous _ _)),
    lintegral_withDensity_eq_lintegral_mul₀ (hd.comp_aemeasurable hf) (show AEMeasurable (fun x => g (f x)) μ from hg.comp_aemeasurable hf),
    lintegral_withDensity_eq_lintegral_mul _ hd hg,
    lintegral_map' (hd.mul hg).aemeasurable hf]
  rfl

private theorem state_increment_map {μ : Measure (Set.Ioi (0 : ℝ))}
    (h : IsSubordinatorLM η P μ) (s t : ℝ≥0) :
    P.map (fun ω => (η s ω, η (s + t) ω - η s ω)) =
      (P.map (η s)).prod (P.map (η t)) := by
  have := h.1
  have hl := h.2.2.1 s t
  rw [(subordinator_state_increment_indep P η μ h s t).map_prod_eq_prod_map_map
    (subordinator_time_aemeasurable P η μ h s) hl.aemeasurable, hl.map_eq]

include hη haStar hext hval hX in
/-- The density at the second observation factors over the two increments. -/
theorem tilted_increment_pair_law (s t : ℝ≥0) :
    (finiteTiltMeasure P η a aStar (s + t)).map
      (fun ω => (η s ω, η (s + t) ω - η s ω)) =
    Q.map (fun ω => (X s ω, X (s + t) ω - X s ω)) := by
  have := hη.1
  let d (u : ℝ≥0) (z : ℝ) := ENNReal.ofReal (Real.exp (aStar * z - (u : ℝ) * a))
  have hd (u) : Measurable (d u) := by unfold d; fun_prop
  let f (ω : Ω) := (η s ω, η (s + t) ω - η s ω)
  have hf : AEMeasurable f P := (subordinator_time_aemeasurable P η ν hη s).prodMk
    (hη.2.2.1 s t).aemeasurable
  have heq : finiteTiltMeasure P η a aStar (s + t) =
      P.withDensity ((fun p : ℝ × ℝ => d s p.1 * d t p.2) ∘ f) := by
    unfold finiteTiltMeasure
    congr 1
    funext ω
    simp only [d, f, Function.comp_apply, NNReal.coe_add,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  rw [state_increment_map hX, ← tilted_state_law hη haStar hext hval hX s s le_rfl,
    ← tilted_state_law hη haStar hext hval hX t t le_rfl, heq]
  change (P.withDensity _).map f =
    ((P.withDensity (d s ∘ η s)).map (η s)).prod ((P.withDensity (d t ∘ η t)).map (η t))
  rw [map_density_comp hf (by fun_prop),
    map_density_comp (subordinator_time_aemeasurable P η ν hη s) (hd s),
    map_density_comp (subordinator_time_aemeasurable P η ν hη t) (hd t),
    prod_withDensity (hd s) (hd t)]
  exact congrArg (fun μ : Measure (ℝ × ℝ) => μ.withDensity _) (state_increment_map hη s t)

end LISPowerLaw.Proofs.Lemma25

end
