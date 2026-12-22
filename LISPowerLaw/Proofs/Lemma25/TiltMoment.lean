module

public import LISPowerLaw.Proofs.Lemma25.LaplaceUniqueness
public import LISPowerLaw.Proofs.Lemma25.LevySigmaFinite
public import LISPowerLaw.Proofs.Lemma25.TiltParameter
public import LISPowerLaw.Proofs.Lemma25.TiltPoissonMoment
public import LISPowerLaw.Proofs.PoissonTime.Stationarity

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.Lemma25

set_option linter.style.haveILetI false in
/-- Exponential moment of a subordinator at a finite time, derived from its
Laplace transform by constructing the Poisson jump-sum model and applying
Laplace-transform uniqueness. -/
theorem exponential_moment_subordinator
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν)
    {a aStar : ℝ} (haStar : 0 < aStar)
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
    (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a)
    (t : ℝ≥0) :
    Integrable (fun ω => Real.exp (aStar * η t ω)) P ∧
      ∫ ω, Real.exp (aStar * η t ω) ∂P = Real.exp ((t : ℝ) * a) := by
  classical
  let hνLap : Integrable
      (fun z : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(z : ℝ))) ν := by
    simpa only [neg_one_mul] using (hη.2.2.2.2 1 1 (by norm_num)).2.1
  have hνsig := sigmaFinite_levyMeasure P η ν hη
  letI : SigmaFinite ν := hνsig
  obtain ⟨Ω', mΩ', P', N, hN, hNm⟩ :=
    LISPowerLaw.Proofs.PoissonRM.exists_isLaplacePRM (lebesgueNNRealM.prod ν)
  letI : MeasurableSpace Ω' := mΩ'
  let Z : Ω' → ℝ := fun ω =>
    (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ t},
      ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal
  have hS : MeasurableSet
      {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ t} :=
    measurableSet_le measurable_fst measurable_const
  have hZmeas : AEMeasurable Z P' := by
    have hsize : Measurable (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) =>
        ENNReal.ofReal (z.2 : ℝ)) :=
      ENNReal.measurable_ofReal.comp measurable_snd.subtypeVal
    let g : ℝ≥0 × Set.Ioi (0 : ℝ) → ℝ≥0∞ :=
      ({z | z.1 ≤ t} : Set (ℝ≥0 × Set.Ioi (0 : ℝ))).indicator
        (fun z => ENNReal.ofReal (z.2 : ℝ))
    have hg : Measurable g := hsize.indicator hS
    have hL : Measurable (fun ω : Ω' => ∫⁻ z, g z ∂N ω) :=
      (Measure.measurable_lintegral hg).comp hNm
    have hEq : (fun ω : Ω' => ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ t},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω) = fun ω => ∫⁻ z, g z ∂N ω := by
      funext ω
      dsimp [g]
      exact (MeasureTheory.lintegral_indicator hS _).symm
    change AEMeasurable (fun ω : Ω' =>
      (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ t},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal) P'
    have hEq' := congrArg (fun f : Ω' → ℝ≥0∞ => fun ω => (f ω).toReal) hEq
    rw [hEq']
    exact ENNReal.measurable_toReal.comp_aemeasurable hL.aemeasurable
  have hZnonneg : ∀ᵐ ω ∂P', 0 ≤ Z ω := by
    filter_upwards with ω
    exact ENNReal.toReal_nonneg
  have hηnonneg : ∀ᵐ ω ∂P, 0 ≤ η t ω := by
    filter_upwards [hη.2.1] with ω hω
    rcases hω with ⟨hzero, hmono, _⟩
    have h := hmono (show (0 : ℝ≥0) ≤ t by exact zero_le)
    simpa [hzero] using h
  have hηexpMeas : AEMeasurable (fun ω => Real.exp (-η t ω)) P := by
    have hηint := (hη.2.2.2.2 t 1 (by norm_num)).1
    have hηint' : Integrable (fun ω => Real.exp (-η t ω)) P := by
      simpa only [neg_one_mul] using hηint
    exact hηint'.aestronglyMeasurable.aemeasurable
  have hExpEmbedding : MeasurableEmbedding (fun x : ℝ => Real.exp (-x)) :=
    Real.isOpenEmbedding_exp.measurableEmbedding.comp measurableEmbedding_neg
  have hηmeas : AEMeasurable (η t) P :=
    hExpEmbedding.aemeasurable_comp_iff.mp hηexpMeas
  let μ : Measure ℝ := P.map (η t)
  let μ' : Measure ℝ := P'.map Z
  have hηLaw : HasLaw (η t) μ P := ⟨hηmeas, rfl⟩
  have hZLaw : HasLaw Z μ' P' := ⟨hZmeas, rfl⟩
  letI : IsProbabilityMeasure μ := hηLaw.isProbabilityMeasure_iff.mp hη.1
  letI : IsProbabilityMeasure μ' := hZLaw.isProbabilityMeasure_iff.mp hN.1
  have hμneg : μ {x : ℝ | x < 0} = 0 := by
    have hmap : μ {x : ℝ | x < 0} =
        P (η t ⁻¹' {x : ℝ | x < 0}) := by
      simpa [μ] using (Measure.map_apply_of_aemeasurable hηmeas
        (measurableSet_lt measurable_id measurable_const))
    rw [hmap]
    apply (measure_eq_zero_iff_ae_notMem).2
    filter_upwards [hηnonneg] with ω hω
    exact fun hx => not_lt_of_ge hω hx
  have hμ'neg : μ' {x : ℝ | x < 0} = 0 := by
    have hmap : μ' {x : ℝ | x < 0} =
        P' (Z ⁻¹' {x : ℝ | x < 0}) := by
      simpa [μ'] using (Measure.map_apply_of_aemeasurable hZmeas
        (measurableSet_lt measurable_id measurable_const))
    rw [hmap]
    apply (measure_eq_zero_iff_ae_notMem).2
    filter_upwards [hZnonneg] with ω hω
    exact fun hx => not_lt_of_ge hω hx
  have hLap : ∀ q : ℝ, 0 ≤ q →
      ∫ x, Real.exp (-q * x) ∂μ = ∫ x, Real.exp (-q * x) ∂μ' := by
    intro q hq
    have hηLap := (hη.2.2.2.2 t q hq).2.2
    have hZLap :=
      LISPowerLaw.Proofs.PoissonTime.IsLaplacePRM.laplace_time_slab
        hN hNm.aemeasurable hνLap t q hq
    have hLapMeas : Measurable (fun x : ℝ => Real.exp (-q * x)) := by fun_prop
    have hηMap := integral_map hηmeas hLapMeas.aestronglyMeasurable
    have hZMap := integral_map hZmeas hLapMeas.aestronglyMeasurable
    calc
      _ = ∫ ω, Real.exp (-q * η t ω) ∂P := hηMap
      _ = Real.exp (-(t : ℝ) * ∫ z, 1 - Real.exp (-q * (z : ℝ)) ∂ν) := hηLap
      _ = ∫ ω, Real.exp (-q * Z ω) ∂P' := hZLap.2.2.symm
      _ = _ := hZMap.symm
  have hLawEq : μ = μ' := measure_eq_of_laplace_eq hμneg hμ'neg hLap
  let g : ℝ → ℝ := fun x => Real.exp (aStar * x)
  have hgmeas : Measurable g := by
    dsimp [g]
    exact Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  have hModel := IsLaplacePRM.integral_exp_lintegral_time_slab hN t haStar hext
  have hModel' : Integrable (g ∘ Z) P' := by
    simpa [g, Function.comp_def] using hModel.1
  have hμ'g : Integrable g μ' :=
    (integrable_map_measure hgmeas.aestronglyMeasurable hZmeas).mpr hModel'
  have hμg : Integrable g μ := by rw [hLawEq]; exact hμ'g
  have hηg : Integrable (g ∘ η t) P :=
    (integrable_map_measure hgmeas.aestronglyMeasurable hηmeas).mp hμg
  refine ⟨?_, ?_⟩
  · simpa [g, Function.comp_def] using hηg
  · calc
      ∫ ω, Real.exp (aStar * η t ω) ∂P = ∫ x, g x ∂μ := by
        simpa [μ, g] using (integral_map hηmeas hgmeas.aestronglyMeasurable).symm
      _ = ∫ x, g x ∂μ' := by rw [hLawEq]
      _ = ∫ ω, Real.exp (aStar * Z ω) ∂P' := by
        simpa [μ', g] using (integral_map hZmeas hgmeas.aestronglyMeasurable)
      _ = Real.exp ((t : ℝ) * a) := by
        rw [hModel.2, (tilt_exponent_eq_a hext hval).2]

end LISPowerLaw.Proofs.Lemma25

end
