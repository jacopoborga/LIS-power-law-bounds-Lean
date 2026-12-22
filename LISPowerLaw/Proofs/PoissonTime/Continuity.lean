module

public import LISPowerLaw.Proofs.PoissonTime.Slab

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonTime

open MeasureTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped ENNReal NNReal

theorem continuousWithinAt_measure_Iic_right (μ : Measure ℝ≥0)
    (hfin : ∀ u : ℝ≥0, μ (Set.Iic u) ≠ ∞) (t : ℝ≥0) :
    ContinuousWithinAt (fun u : ℝ≥0 => μ (Set.Iic u)) (Set.Ici t) t := by
  have hInter : (⋂ r > t, Set.Iic r) = Set.Iic t := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Iic]
    constructor
    · intro hx
      exact le_of_forall_gt_imp_ge_of_dense (fun r hr => hx r hr)
    · intro hxt r hr
      exact hxt.trans hr.le
  have hright : Tendsto (fun u : ℝ≥0 => μ (Set.Iic u)) (𝓝[>] t)
      (𝓝 (μ (Set.Iic t))) := by
    have hmeasure := MeasureTheory.tendsto_measure_biInter_gt
      (μ := μ) (s := fun r : ℝ≥0 => Set.Iic r) (a := t)
      (fun r _ => measurableSet_Iic.nullMeasurableSet)
      (fun i j _ hij x hx => hx.trans hij)
      ⟨t + 1, lt_add_of_pos_right _ zero_lt_one, hfin (t + 1)⟩
    change Tendsto (μ ∘ fun u : ℝ≥0 => Set.Iic u) (𝓝[>] t)
      (𝓝 (μ (Set.Iic t)))
    rw [← hInter]
    exact hmeasure
  change Tendsto (fun u : ℝ≥0 => μ (Set.Iic u)) (𝓝[Set.Ici t] t)
    (𝓝 (μ (Set.Iic t)))
  rw [show Set.Ici t = insert t (Set.Ioi t) by ext x; simp]
  rw [nhdsWithin_insert]
  exact Filter.Tendsto.sup (tendsto_pure_nhds _ t) hright

theorem continuousWithinAt_time_slab_lintegral_toReal {E : Type*} [MeasurableSpace E]
    (μ : Measure (ℝ≥0 × E)) (f : E → ℝ≥0∞)
    (hfin : ∀ u : ℝ≥0,
      ∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ u}, f z.2 ∂μ ≠ ∞) (t : ℝ≥0) :
    ContinuousWithinAt (fun u : ℝ≥0 =>
      (∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ u}, f z.2 ∂μ).toReal) (Set.Ici t) t := by
  let weighted : Measure (ℝ≥0 × E) := μ.withDensity (fun z => f z.2)
  let timeMarginal : Measure ℝ≥0 := weighted.map Prod.fst
  have hmass (u : ℝ≥0) : timeMarginal (Set.Iic u) =
      ∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ u}, f z.2 ∂μ := by
    dsimp [timeMarginal, weighted]
    rw [Measure.map_apply measurable_fst measurableSet_Iic,
      MeasureTheory.withDensity_apply _ (measurable_fst measurableSet_Iic)]
    rw [show Prod.fst ⁻¹' Set.Iic u = {z : ℝ≥0 × E | z.1 ≤ u} by
      ext z
      rfl]
  have htimeFin : ∀ u : ℝ≥0, timeMarginal (Set.Iic u) ≠ ∞ := by
    intro u
    rw [hmass u]
    exact hfin u
  have hcont := continuousWithinAt_measure_Iic_right timeMarginal htimeFin t
  have hrealCont := (ENNReal.continuousAt_toReal (htimeFin t)).tendsto.comp hcont
  change Tendsto (fun u : ℝ≥0 =>
    (∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ u}, f z.2 ∂μ).toReal)
    (𝓝[Set.Ici t] t)
    (𝓝 ((∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ t}, f z.2 ∂μ).toReal))
  simpa only [Function.comp_def, hmass] using hrealCont

theorem IsLaplacePRM.ae_rightContinuous_time_slab_size
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    {N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ))}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod ν))
    (hν : Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ))) ν) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun u : ℝ≥0 =>
        (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ u},
          ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal) (Set.Ici t) t := by
  filter_upwards [IsLaplacePRM.ae_all_time_slab_size_ne_top hN hν] with ω hω t
  exact continuousWithinAt_time_slab_lintegral_toReal (N ω)
    (fun x => ENNReal.ofReal (x : ℝ)) hω t

theorem IsLaplacePRM.ae_pathRegular_time_slab_size
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    {N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ))}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod ν))
    (hNm : AEMeasurable N P)
    (hν : Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ))) ν) :
    ∀ᵐ ω ∂P,
      (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ 0},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal = 0 ∧
      Monotone (fun u : ℝ≥0 =>
        (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ u},
          ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal) ∧
      ∀ t : ℝ≥0, ContinuousWithinAt (fun u : ℝ≥0 =>
        (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ u},
          ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal) (Set.Ici t) t := by
  filter_upwards
    [IsLaplacePRM.ae_zero_time_slab_size hN hNm,
      IsLaplacePRM.ae_monotone_time_slab_size hN hν,
      IsLaplacePRM.ae_rightContinuous_time_slab_size hN hν]
    with ω hzero hmono hcont
  have hzeroReal : (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ 0},
      ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal = 0 := by
    rw [hzero]
    rfl
  exact ⟨hzeroReal, hmono, hcont⟩

end LISPowerLaw.Proofs.PoissonTime

end
