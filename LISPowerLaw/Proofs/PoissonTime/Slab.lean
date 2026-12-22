module

public import LISPowerLaw.Proofs.PoissonRM.All

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonTime

open MeasureTheory LISPowerLaw.Proofs.P2Mirror
open scoped ENNReal NNReal

theorem nnreal_toReal_range_time : Set.range NNReal.toReal = Set.Ici (0 : ℝ) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.val_nonneg
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

theorem nnreal_toReal_measurableEmbedding_time : MeasurableEmbedding NNReal.toReal := by
  change MeasurableEmbedding (Nonneg.val : Nonneg ℝ → ℝ)
  apply Topology.IsEmbedding.measurableEmbedding Nonneg.isEmbedding_val
  change MeasurableSet (Set.range NNReal.toReal)
  rw [nnreal_toReal_range_time]
  exact measurableSet_Ici

theorem lebesgueNNRealM_Iic (u : ℝ≥0) :
    lebesgueNNRealM (Set.Iic u) = ENNReal.ofNNReal u := by
  rw [show lebesgueNNRealM = (volume : Measure ℝ).comap NNReal.toReal by rfl,
    MeasureTheory.Measure.comap_apply NNReal.toReal
      nnreal_toReal_measurableEmbedding_time.injective
      nnreal_toReal_measurableEmbedding_time.measurableSet_image' _ measurableSet_Iic]
  have himage : NNReal.toReal '' (Set.Iic u) = Set.Icc (0 : ℝ) (u : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by positivity, by exact_mod_cast hy⟩
    · rintro ⟨hx, hxu⟩
      exact ⟨⟨x, hx⟩, by exact_mod_cast hxu, rfl⟩
  rw [himage, Real.volume_Icc]
  simp

theorem lebesgueNNRealM_Ioc (a b : ℝ≥0) (hab : a ≤ b) :
    lebesgueNNRealM (Set.Ioc a b) = ENNReal.ofNNReal (b - a) := by
  rw [show lebesgueNNRealM = (volume : Measure ℝ).comap NNReal.toReal by rfl,
    MeasureTheory.Measure.comap_apply NNReal.toReal
      nnreal_toReal_measurableEmbedding_time.injective
      nnreal_toReal_measurableEmbedding_time.measurableSet_image' _ measurableSet_Ioc]
  have himage : NNReal.toReal '' (Set.Ioc a b) =
      Set.Ioc (a : ℝ) (b : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioc]
    constructor
    · rintro ⟨y, ⟨hay, hyb⟩, rfl⟩
      exact ⟨by exact_mod_cast hay, by exact_mod_cast hyb⟩
    · rintro ⟨hax, hxb⟩
      exact ⟨⟨x, (show (0 : ℝ) ≤ (a : ℝ) from a.val_nonneg).trans hax.le⟩,
        ⟨by exact_mod_cast hax,
        by exact_mod_cast hxb⟩, rfl⟩
  rw [himage, Real.volume_Ioc]
  rw [← NNReal.coe_sub hab, ENNReal.ofReal_coe_nnreal]

theorem lebesgueNNRealM_Ico (a b : ℝ≥0) (hab : a ≤ b) :
    lebesgueNNRealM (Set.Ico a b) = ENNReal.ofNNReal (b - a) := by
  rw [show lebesgueNNRealM = (volume : Measure ℝ).comap NNReal.toReal by rfl,
    MeasureTheory.Measure.comap_apply NNReal.toReal
      nnreal_toReal_measurableEmbedding_time.injective
      nnreal_toReal_measurableEmbedding_time.measurableSet_image' _ measurableSet_Ico]
  have himage : NNReal.toReal '' (Set.Ico a b) =
      Set.Ico (a : ℝ) (b : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ico]
    constructor
    · rintro ⟨y, ⟨hay, hyb⟩, rfl⟩
      exact ⟨by exact_mod_cast hay, by exact_mod_cast hyb⟩
    · rintro ⟨hax, hxb⟩
      exact ⟨⟨x, (show (0 : ℝ) ≤ (a : ℝ) from a.val_nonneg).trans hax⟩,
        ⟨by exact_mod_cast hax, by exact_mod_cast hxb⟩, rfl⟩
  rw [himage, Real.volume_Ico]
  rw [← NNReal.coe_sub hab, ENNReal.ofReal_coe_nnreal]

theorem integrable_time_slab_laplace_defect {ν : Measure (Set.Ioi (0 : ℝ))}
    [SigmaFinite ν]
    (hν : Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ))) ν)
    (u : ℝ≥0) :
    Integrable (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) =>
      if z.1 ≤ u then 1 - Real.exp (-(z.2 : ℝ)) else 0)
      (lebesgueNNRealM.prod ν) := by
  let timeWeight : ℝ≥0 → ℝ := (Set.Iic u).indicator (fun _ => (1 : ℝ))
  let markWeight : Set.Ioi (0 : ℝ) → ℝ := fun x => 1 - Real.exp (-(x : ℝ))
  have htime : Integrable timeWeight lebesgueNNRealM := by
    change Integrable ((Set.Iic u).indicator (fun _ => (1 : ℝ))) lebesgueNNRealM
    rw [integrable_indicator_iff measurableSet_Iic]
    exact integrableOn_const
      (by rw [lebesgueNNRealM_Iic]; simp)
      (by finiteness)
  have hprod : Integrable (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) =>
      timeWeight z.1 * markWeight z.2) (lebesgueNNRealM.prod ν) :=
    htime.mul_prod hν
  have hEq : (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) =>
      timeWeight z.1 * markWeight z.2) = fun z =>
        if z.1 ≤ u then 1 - Real.exp (-(z.2 : ℝ)) else 0 := by
    funext z
    by_cases hz : z.1 ≤ u <;> simp [timeWeight, markWeight, hz]
  exact hprod.congr (Filter.Eventually.of_forall fun z => congrFun hEq z)

theorem IsLaplacePRM.ae_lintegral_size_time_slab_ne_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    {N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ))}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod ν))
    (hν : Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ))) ν)
    (u : ℝ≥0) :
    ∀ᵐ ω ∂P,
      ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ u},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω ≠ ∞ := by
  let S : Set (ℝ≥0 × Set.Ioi (0 : ℝ)) := {z | z.1 ≤ u}
  let f : ℝ≥0 × Set.Ioi (0 : ℝ) → ℝ := S.indicator (fun z => (z.2 : ℝ))
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_const
  have hf : Measurable f := measurable_snd.subtypeVal.indicator hS
  have hf0 : ∀ z, 0 ≤ f z := by
    intro z
    by_cases hz : z ∈ S
    · simp [f, hz]
      exact z.2.property.le
    · simp [f, hz]
  have hdef : (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) => 1 - Real.exp (-f z)) =
      fun z => if z.1 ≤ u then 1 - Real.exp (-(z.2 : ℝ)) else 0 := by
    funext z
    by_cases hz : z.1 ≤ u <;> simp [f, S, hz]
  have hfi : Integrable (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) =>
      1 - Real.exp (-f z)) (lebesgueNNRealM.prod ν) := by
    rw [hdef]
    exact integrable_time_slab_laplace_defect hν u
  have hfinite := LISPowerLaw.Proofs.PoissonRM.ae_lintegral_ne_top_of_integrable_laplace_defect
    hN hf hf0 hfi
  filter_upwards [hfinite] with ω hω
  have hEq : (∫⁻ z, ENNReal.ofReal (f z) ∂N ω) =
      ∫⁻ z in S, ENNReal.ofReal (z.2 : ℝ) ∂N ω := by
    rw [← MeasureTheory.lintegral_indicator hS]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ S <;> simp [f, hz]
  rw [← hEq]
  exact hω

theorem IsLaplacePRM.ae_all_time_slab_size_ne_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    {N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ))}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod ν))
    (hν : Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ))) ν) :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0,
      ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ u},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω ≠ ∞ := by
  have hnat : ∀ᵐ ω ∂P, ∀ n : ℕ,
      ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ (n : ℝ≥0)},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω ≠ ∞ := by
    rw [ae_all_iff]
    intro n
    exact IsLaplacePRM.ae_lintegral_size_time_slab_ne_top hN hν n
  filter_upwards [hnat] with ω hω u
  obtain ⟨n, hn⟩ := exists_nat_gt (u : ℝ)
  have hsub : {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ u} ⊆
      {z | z.1 ≤ (n : ℝ≥0)} := by
    intro z hz
    exact hz.trans (by exact_mod_cast hn.le)
  apply ne_of_lt (lt_of_le_of_lt (lintegral_mono_set hsub) ?_)
  exact lt_top_iff_ne_top.mpr (hω n)

theorem monotone_time_slab_lintegral_toReal {E : Type*} [MeasurableSpace E]
    (μ : Measure (ℝ≥0 × E)) (f : E → ℝ≥0∞)
    (hfin : ∀ u : ℝ≥0,
      ∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ u}, f z.2 ∂μ ≠ ∞) :
    Monotone (fun u : ℝ≥0 =>
      (∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ u}, f z.2 ∂μ).toReal) := by
  intro u v huv
  apply ENNReal.toReal_mono (hfin v)
  apply lintegral_mono_set
  intro z hz
  exact hz.trans huv

theorem IsLaplacePRM.ae_monotone_time_slab_size
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    {N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ))}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod ν))
    (hν : Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ))) ν) :
    ∀ᵐ ω ∂P, Monotone (fun u : ℝ≥0 =>
      (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ u},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal) := by
  filter_upwards [IsLaplacePRM.ae_all_time_slab_size_ne_top hN hν] with ω hω
  exact monotone_time_slab_lintegral_toReal (N ω)
    (fun x => ENNReal.ofReal (x : ℝ)) hω

theorem lebesgueNNRealM_singleton_zero_time :
    lebesgueNNRealM ({0} : Set ℝ≥0) = 0 := by
  rw [show ({0} : Set ℝ≥0) = Set.Iic (0 : ℝ≥0) by ext x; simp,
    lebesgueNNRealM_Iic]
  simp

theorem lebesgueNNRealM_singleton_zero (s : ℝ≥0) :
    lebesgueNNRealM ({s} : Set ℝ≥0) = 0 := by
  rw [show lebesgueNNRealM = (volume : Measure ℝ).comap NNReal.toReal by rfl,
    MeasureTheory.Measure.comap_apply NNReal.toReal
      nnreal_toReal_measurableEmbedding_time.injective
      nnreal_toReal_measurableEmbedding_time.measurableSet_image' _
      (measurableSet_singleton s)]
  simp

theorem IsLaplacePRM.ae_lintegral_size_time_singleton_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    {N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ))}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod ν))
    (hNm : AEMeasurable N P) (s : ℝ≥0) :
    ∀ᵐ ω ∂P,
      ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 = s},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω = 0 := by
  let S : Set (ℝ≥0 × Set.Ioi (0 : ℝ)) := ({s} : Set ℝ≥0) ×ˢ Set.univ
  let f : ℝ≥0 × Set.Ioi (0 : ℝ) → ℝ≥0∞ :=
    S.indicator (fun z => ENNReal.ofReal (z.2 : ℝ))
  have hset : {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 = s} = S := by
    ext z
    simp [S]
  have hS : MeasurableSet S :=
    MeasurableSet.prod (measurableSet_singleton s) MeasurableSet.univ
  have hf : Measurable f :=
    (ENNReal.measurable_ofReal.comp measurable_snd.subtypeVal).indicator hS
  have hnull : (lebesgueNNRealM.prod ν) S = 0 := by
    dsimp [S]
    rw [Measure.prod_prod, lebesgueNNRealM_singleton_zero]
    simp
  have hIntensity : ∫⁻ z, f z ∂(lebesgueNNRealM.prod ν) = 0 := by
    have hnot : ∀ᵐ z ∂(lebesgueNNRealM.prod ν), z ∉ S :=
      measure_eq_zero_iff_ae_notMem.mp hnull
    have hzero : f =ᵐ[lebesgueNNRealM.prod ν] 0 :=
      hnot.mono fun z hz => by simp [f, hz]
    exact lintegral_eq_zero_of_ae_eq_zero hzero
  have hOuter : ∫⁻ ω, (∫⁻ z, f z ∂N ω) ∂P = 0 := by
    rw [LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.lintegral_lintegral hN hNm f hf]
    exact hIntensity
  have hOuterMeas : AEMeasurable (fun ω => ∫⁻ z, f z ∂N ω) P :=
    (Measure.measurable_lintegral hf).comp_aemeasurable hNm
  have hAE : (fun ω => ∫⁻ z, f z ∂N ω) =ᵐ[P] 0 :=
    (lintegral_eq_zero_iff' hOuterMeas).mp hOuter
  filter_upwards [hAE] with ω hω
  have hEq : (∫⁻ z, f z ∂N ω) =
      ∫⁻ z in S, ENNReal.ofReal (z.2 : ℝ) ∂N ω := by
    dsimp [f]
    exact MeasureTheory.lintegral_indicator hS _
  rw [hset, ← hEq]
  exact hω

theorem IsLaplacePRM.ae_zero_time_slab_size
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    {N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ))}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod ν))
    (hNm : AEMeasurable N P) :
    ∀ᵐ ω ∂P,
      ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ 0},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω = 0 := by
  let S : Set (ℝ≥0 × Set.Ioi (0 : ℝ)) := ({0} : Set ℝ≥0) ×ˢ Set.univ
  let f : ℝ≥0 × Set.Ioi (0 : ℝ) → ℝ≥0∞ :=
    S.indicator (fun z => ENNReal.ofReal (z.2 : ℝ))
  have hset : {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ 0} = S := by
    ext z
    simp [S]
  have hS : MeasurableSet S :=
    MeasurableSet.prod (measurableSet_singleton 0) MeasurableSet.univ
  have hf : Measurable f :=
    (ENNReal.measurable_ofReal.comp measurable_snd.subtypeVal).indicator hS
  have hnull : (lebesgueNNRealM.prod ν) S = 0 := by
    dsimp [S]
    rw [Measure.prod_prod, lebesgueNNRealM_singleton_zero_time]
    simp
  have hIntensity : ∫⁻ z, f z ∂(lebesgueNNRealM.prod ν) = 0 := by
    have hnot : ∀ᵐ z ∂(lebesgueNNRealM.prod ν), z ∉ S :=
      measure_eq_zero_iff_ae_notMem.mp hnull
    have hzero : f =ᵐ[lebesgueNNRealM.prod ν] 0 :=
      hnot.mono fun z hz => by simp [f, hz]
    exact lintegral_eq_zero_of_ae_eq_zero hzero
  have hOuter : ∫⁻ ω, (∫⁻ z, f z ∂N ω) ∂P = 0 := by
    rw [LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.lintegral_lintegral hN hNm f hf]
    exact hIntensity
  have hOuterMeas : AEMeasurable (fun ω => ∫⁻ z, f z ∂N ω) P :=
    (Measure.measurable_lintegral hf).comp_aemeasurable hNm
  have hAE : (fun ω => ∫⁻ z, f z ∂N ω) =ᵐ[P] 0 :=
    (lintegral_eq_zero_iff' hOuterMeas).mp hOuter
  filter_upwards [hAE] with ω hω
  have hEq : (∫⁻ z, f z ∂N ω) =
      ∫⁻ z in S, ENNReal.ofReal (z.2 : ℝ) ∂N ω := by
    dsimp [f]
    exact MeasureTheory.lintegral_indicator hS _
  rw [hset, ← hEq]
  exact hω

end LISPowerLaw.Proofs.PoissonTime

end
