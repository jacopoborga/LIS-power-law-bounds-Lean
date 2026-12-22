module

public import LISPowerLaw.Proofs.Lemma25.TiltMeanOne

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.Lemma25

/-- The finite-horizon Esscher tilt of the original probability measure. -/
noncomputable def finiteTiltMeasure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (a aStar : ℝ) (n : ℝ≥0) : Measure Ω :=
  P.withDensity (fun ω => ENNReal.ofReal
    (Real.exp (aStar * η n ω - (n : ℝ) * a)))

/-- Weighting by the finite-time Esscher density defines a probability measure. -/
theorem finite_tilt_measure_isProbabilityMeasure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν)
    {a aStar : ℝ} (haStar : 0 < aStar)
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
    (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a)
    (t : ℝ≥0) :
    IsProbabilityMeasure (P.withDensity
      (fun ω => ENNReal.ofReal (Real.exp (aStar * η t ω - (t : ℝ) * a)))) := by
  obtain ⟨hM, hMmean⟩ := tilt_density_integrable_mean_one P η ν hη haStar hext hval t
  refine ⟨?_⟩
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ]
  rw [Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hM
    (Filter.Eventually.of_forall fun ω => (Real.exp_nonneg _))]
  rw [hMmean]
  norm_num

/-- Integrating under a finite-time Esscher tilt is integration against its
exponential density under the original measure. -/
theorem finite_tilt_integral_eq_weighted_integral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν)
    {a aStar : ℝ} (haStar : 0 < aStar)
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
    (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a)
    (n : ℝ≥0) (g : Ω → ℝ) :
    ∫ ω, g ω ∂(finiteTiltMeasure P η a aStar n) =
      ∫ ω, Real.exp (aStar * η n ω - (n : ℝ) * a) * g ω ∂P := by
  have hM := (tilt_density_integrable_mean_one P η ν hη haStar hext hval n).1
  let d : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (Real.exp (aStar * η n ω - (n : ℝ) * a))
  have hd : AEMeasurable d P := by
    have h := hM.aestronglyMeasurable.aemeasurable
    exact ENNReal.measurable_ofReal.comp_aemeasurable h
  have htop : ∀ᵐ ω ∂P, d ω < ∞ := by
    filter_upwards with ω
    exact ENNReal.ofReal_lt_top
  rw [show finiteTiltMeasure P η a aStar n = P.withDensity d by rfl]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hd htop]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [d, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]

end LISPowerLaw.Proofs.Lemma25

end
