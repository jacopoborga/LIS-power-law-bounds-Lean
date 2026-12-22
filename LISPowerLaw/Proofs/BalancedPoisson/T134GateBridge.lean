module

public import LISPowerLaw.Proofs.BalancedPoisson.T134DyadicDrift

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

universe u

private theorem nnreal_toReal_range_gateBridge :
    Set.range NNReal.toReal = Set.Ici (0 : ℝ) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.val_nonneg
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

private theorem nnreal_toReal_measurableEmbedding_gateBridge :
    MeasurableEmbedding NNReal.toReal := by
  change MeasurableEmbedding (Nonneg.val : Nonneg ℝ → ℝ)
  apply Topology.IsEmbedding.measurableEmbedding Nonneg.isEmbedding_val
  change MeasurableSet (Set.range NNReal.toReal)
  rw [nnreal_toReal_range_gateBridge]
  exact measurableSet_Ici

private theorem lebesgueNNReal_Iic_zero_gateBridge :
    lebesgueNNReal (Set.Iic (0 : ℝ≥0)) = 0 := by
  rw [show lebesgueNNReal = (volume : Measure ℝ).comap NNReal.toReal by rfl,
    Measure.comap_apply NNReal.toReal
      nnreal_toReal_measurableEmbedding_gateBridge.injective
      nnreal_toReal_measurableEmbedding_gateBridge.measurableSet_image' _ measurableSet_Iic]
  have himage : NNReal.toReal '' Set.Iic (0 : ℝ≥0) = Set.Icc 0 0 := by
    ext x
    simp only [Set.mem_image, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by positivity, by exact_mod_cast hy⟩
    · rintro ⟨hx, hzero⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      exact_mod_cast hzero
  rw [himage, Real.volume_Icc]
  simp

/-- The distribution function of a finite measure is right-continuous. -/
theorem finiteMeasure_Iic_toReal_continuousWithinAt
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (t : ℝ≥0) :
    ContinuousWithinAt (fun u => (μ (Set.Iic u)).toReal) (Set.Ioi t) t := by
  let F : ℝ≥0 → ℝ≥0 → ℝ := fun u => (Set.Iic u).indicator (fun _ => (1 : ℝ))
  have hInt := tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ≥0 => (1 : ℝ))
    (show ∀ᶠ u in 𝓝[>] t, AEStronglyMeasurable (F u) μ from by
      filter_upwards with u
      exact (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable)
    (show ∀ᶠ u in 𝓝[>] t, ∀ᵐ x ∂μ, ‖F u x‖ ≤ (1 : ℝ) from by
      filter_upwards with u
      exact ae_of_all _ (fun x => by
        by_cases hx : x ≤ u <;> simp [F, hx]))
    (integrable_const 1)
    (show ∀ᵐ x ∂μ, Tendsto (fun u => F u x) (𝓝[>] t) (𝓝 (F t x)) from by
      filter_upwards with x
      by_cases hxt : x ≤ t
      · have heq : (fun u => F u x) =ᶠ[𝓝[>] t] fun _ => (1 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with u hu
          have hxu : x ≤ u := hxt.trans hu.le
          simp [F, hxu]
        have hval : F t x = 1 := by simp [F, hxt]
        rw [hval]
        exact tendsto_const_nhds.congr' heq.symm
      · have htx : t < x := lt_of_not_ge hxt
        have heq : (fun u => F u x) =ᶠ[𝓝[>] t] fun _ => (0 : ℝ) := by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htx)] with u hu
          have hux : ¬ x ≤ u := not_le_of_gt hu
          simp [F, hux]
        have hval : F t x = 0 := by simp [F, not_le_of_gt htx]
        rw [hval]
        exact tendsto_const_nhds.congr' heq.symm)
  have hMeasure (u : ℝ≥0) : ∫ x, F u x ∂μ = (μ (Set.Iic u)).toReal := by
    rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul]
    simp [Measure.real_def]
  rw [show (fun u => (μ (Set.Iic u)).toReal) =
      fun u => ∫ x, F u x ∂μ by funext u; exact (hMeasure u).symm]
  exact hInt

/-- A locally finite measure on time-height-mark space induces a right-
continuous band-count process. It is enough to have finite counts on integer
time windows. -/
theorem countProcess_continuousWithinAt_of_localFinite
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : Ω → Measure (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)))
    (A : Set (Set.Ioi (0 : ℝ) × Sign)) (hA : MeasurableSet A)
    (hfinite : ∀ᵐ ω ∂P, ∀ n : ℕ,
      N ω {z | z.1 ≤ n ∧ z.2 ∈ A} ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun u => (N ω {z | z.1 ≤ u ∧ z.2 ∈ A}).toReal)
        (Set.Ici t) t := by
  filter_upwards [hfinite] with ω hω
  let M : Set (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)) := {z | z.2 ∈ A}
  let ν : Measure ℝ≥0 := (N ω).restrict M |>.map Prod.fst
  have hM : MeasurableSet M := hA.preimage measurable_snd
  have hνIic (u : ℝ≥0) : ν (Set.Iic u) =
      N ω {z | z.1 ≤ u ∧ z.2 ∈ A} := by
    dsimp [ν]
    rw [Measure.map_apply measurable_fst measurableSet_Iic,
      Measure.restrict_apply (measurableSet_Iic.preimage measurable_fst)]
    congr 1
  have hνfinite : ∀ n : ℕ, ν (Set.Iic n) ≠ ⊤ := by
    intro n
    rw [hνIic]
    exact hω n
  have hcontinuous : ∀ t : ℝ≥0,
      ContinuousWithinAt (fun u => (ν (Set.Iic u)).toReal) (Set.Ioi t) t := by
    intro t
    obtain ⟨n, hn⟩ : ∃ n : ℕ, t < n := exists_nat_gt t
    let n' : ℝ≥0 := n
    have htn : t < n' := by exact_mod_cast hn
    have hfinRestr : IsFiniteMeasure (ν.restrict (Set.Iic n')) := by
      rw [isFiniteMeasure_restrict]
      exact hνfinite n
    let νn : Measure ℝ≥0 := ν.restrict (Set.Iic n')
    have hcontRestr := finiteMeasure_Iic_toReal_continuousWithinAt νn t
    have heq : (fun u => (ν (Set.Iic u)).toReal) =ᶠ[𝓝[>] t]
        fun u => (νn (Set.Iic u)).toReal := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htn)] with u hu
      have hset : Set.Iic u ∩ Set.Iic n' = Set.Iic u := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic]
        constructor
        · rintro ⟨hxU, _⟩
          exact hxU
        · intro hxU
          exact ⟨hxU, hxU.trans hu.le⟩
      rw [show νn (Set.Iic u) = ν (Set.Iic u) by
        dsimp [νn]
        rw [Measure.restrict_apply measurableSet_Iic, hset]]
    have heqAt : (ν (Set.Iic t)).toReal = (νn (Set.Iic t)).toReal := by
      have hset : Set.Iic t ∩ Set.Iic n' = Set.Iic t := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic]
        constructor
        · rintro ⟨hxT, _⟩
          exact hxT
        · intro hxT
          exact ⟨hxT, hxT.trans htn.le⟩
      dsimp [νn]
      rw [Measure.restrict_apply measurableSet_Iic, hset]
    have hcont := hcontRestr.congr_of_eventuallyEq heq heqAt
    exact hcont
  intro t
  apply (continuousWithinAt_Ioi_iff_Ici).mp
  exact (hcontinuous t).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u => congrArg ENNReal.toReal (hνIic u).symm)
    (congrArg ENNReal.toReal (hνIic t).symm)

/-- The T119 Lamperti coordinate and the T120 band-count coordinate are both
right-continuous on the same probability-one set. -/
theorem ae_taggedBandPair_path_regular_of_T119_T120
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (r : Set.Ioo (1 / 2 : ℝ) 1)
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u}) :
    ∀ᵐ ω ∂P,
      Monotone (fun t : ℝ≥0 => (taggedLampertiXi (e ω) (U ω) t).toReal) ∧
        (∀ t : ℝ≥0, ContinuousWithinAt
          (fun u : ℝ≥0 => (taggedLampertiXi (e ω) (U ω) u).toReal)
          (Set.Ici t) t) ∧
        (∀ t : ℝ≥0, ContinuousWithinAt
          (fun u : ℝ≥0 => (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
            {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
              z.1 ≤ u ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
                (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
                z.2.2 = Sign.minus}).toReal)
          (Set.Ici t) t) := by
  let B : Set (Set.Ioi (0 : ℝ)) := {x |
    -Real.log (r : ℝ) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
  let A : Set (Set.Ioi (0 : ℝ) × Sign) := B ×ˢ {Sign.minus}
  let N : Ω → Measure (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)) := fun ω =>
    taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
  have hfinite : ∀ᵐ ω ∂P, ∀ n : ℕ,
      N ω {z | z.1 ≤ n ∧ z.2 ∈ A} ≠ ⊤ := by
    apply ae_all_iff.2
    intro n
    simpa [N, A, B, and_assoc] using
      ae_taggedBandWindow_count_finite_of_T120 P p hp0 hp1 e s U he_meas he hs hes
        hU hU_ind r n h120
  have hcount := countProcess_continuousWithinAt_of_localFinite P N A
    (by
      have hB : MeasurableSet B := by
        change MeasurableSet
          ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ)} ∩
            {x : Set.Ioi (0 : ℝ) | (x : ℝ) ≤ -Real.log (1 - (r : ℝ))})
        exact (measurableSet_le measurable_const measurable_subtypeVal).inter
          (measurableSet_le measurable_subtypeVal measurable_const)
      exact hB.prod (measurableSet_singleton Sign.minus)) hfinite
  have hsub := (h119 P e U he_meas he hU
    (indepFun_excursion_U_of_excursion_sign_U P e s U hU_ind)).2.1
  have hxi : ∀ᵐ ω ∂P,
      (taggedLampertiXi (e ω) (U ω) 0).toReal = 0 ∧
        Monotone (fun t : ℝ≥0 => (taggedLampertiXi (e ω) (U ω) t).toReal) ∧
        (∀ t : ℝ≥0, ContinuousWithinAt
          (fun u : ℝ≥0 => (taggedLampertiXi (e ω) (U ω) u).toReal)
          (Set.Ici t) t) := by
    filter_upwards [hsub.2.1] with ω hω
    exact hω
  filter_upwards [hxi, hcount] with ω hωx hωc
  rcases hωx with ⟨_hzero, hmono, hright⟩
  refine ⟨hmono, hright, ?_⟩
  intro t
  simpa [N, A, B, and_assoc] using hωc t

/-- The T120 count in a bounded balanced band is exactly the cardinality of
the corresponding source-jump window. -/
theorem taggedBandCount_toReal_eq_windowSource_encard_toReal
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (u : ℝ≥0) :
    (taggedMarkedJumpMeasure e s t
      {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
        z.1 ≤ u ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
          (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
          z.2.2 = Sign.minus}).toReal =
      (((taggedMarkedJumpWindowSource e s t r u).encard : ℝ≥0∞).toReal) := by
  let B : Set (Set.Ioi (0 : ℝ)) := {x |
    -Real.log (r : ℝ) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
  have hset : {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
      z.1 ≤ u ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
        (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
        z.2.2 = Sign.minus} =
      Set.Iic u ×ˢ (B ×ˢ {Sign.minus}) := by
    ext z
    simp [B, and_assoc]
  rw [hset, taggedMarkedJumpMeasure_window_encard]
  rfl

/-- A Poisson random measure assigns zero count almost surely to a measurable
set of zero intensity. The proof uses its indicator Laplace functional. -/
theorem ae_poissonRandomMeasure_count_eq_zero_of_zero_intensity
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure α) [SigmaFinite μ]
    (N : Ω → Measure α) (hN : IsPoissonRandomMeasure N P μ)
    (A : Set α) (hA : MeasurableSet A) (hμA : μ A = 0) :
    ∀ᵐ ω ∂P, N ω A = 0 := by
  let f : α → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hfmeas : Measurable f := measurable_const.indicator hA
  have hfnn : ∀ x, 0 ≤ f x := by
    intro x
    by_cases hx : x ∈ A <;> simp [f, hx]
  have hfint : Integrable f μ := by
    exact (integrableOn_const (C := (1 : ℝ)) (μ := μ) (s := A)
      (by rw [hμA]; simp) (by simp)).integrable_indicator hA
  let hN' := hN
  rcases hN with ⟨_, hLaplace⟩
  have hMean : ∫ ω, Real.exp (-∫ x, f x ∂N ω) ∂P = 1 := by
    have h := poisson_laplace_indicator_eq N P μ hN' A hA
      (by rw [hμA]; simp)
    simpa [f, Measure.real_def, hμA] using h
  obtain ⟨hNint, hFmeas, _hFmean⟩ := hLaplace f hfmeas hfnn hfint
  let F : Ω → ℝ := fun ω => Real.exp (-∫ x, f x ∂N ω)
  have hFle : ∀ ω, F ω ≤ 1 := by
    intro ω
    have hI : 0 ≤ ∫ x, f x ∂N ω :=
      integral_nonneg_of_ae (ae_of_all _ hfnn)
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hFbound : ∀ ω, ‖F ω‖ ≤ 1 := by
    intro ω
    simpa [F, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using hFle ω
  have hFint : Integrable F P :=
    Integrable.of_bound hFmeas.aestronglyMeasurable 1 (ae_of_all _ hFbound)
  have hOne : Integrable (fun _ : Ω => (1 : ℝ)) P := integrable_const 1
  have hGint : Integrable (fun ω => 1 - F ω) P := hOne.sub hFint
  have hGnonneg : 0 ≤ᵐ[P] fun ω => 1 - F ω := by
    filter_upwards with ω
    exact sub_nonneg.mpr (hFle ω)
  have hGmean : ∫ ω, (1 - F ω) ∂P = 0 := by
    rw [integral_sub hOne hFint, integral_const, smul_eq_mul, hMean]
    simp
  have hGzero := (integral_eq_zero_iff_of_nonneg_ae hGnonneg hGint).mp hGmean
  have hFone : F =ᵐ[P] fun _ => (1 : ℝ) := by
    filter_upwards [hGzero] with ω hω
    dsimp at hω ⊢
    linarith
  have hfinite := ae_poissonRandomMeasure_count_ne_top_of_finite_intensity
    P μ N hN' A hA (by rw [hμA]; simp)
  filter_upwards [hNint, hFone, hfinite] with ω hInt hFω hfin
  have hIntegral : ∫ x, f x ∂N ω = ((N ω A).toReal) := by
    dsimp [f]
    rw [integral_indicator_const _ hA, smul_eq_mul, Measure.real_def]
    simp
  have hExp : Real.exp (-(N ω A).toReal) = 1 := by
    rw [← hIntegral]
    exact hFω
  have htoReal : (N ω A).toReal = 0 := by
    have hExp' : Real.exp (-(N ω A).toReal) = Real.exp 0 := by simpa using hExp
    have := Real.exp_injective hExp'
    linarith
  rcases (N ω A).toReal_eq_zero_iff.mp htoReal with hzero | htop
  · exact hzero
  · exact (hfin htop).elim

/-- The T120 Poisson measure has no balanced negative-mark atoms at time zero. -/
theorem ae_taggedBandCount_atZero_eq_zero_of_T120
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (r : Set.Ioo (1 / 2 : ℝ) 1)
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u}) :
    ∀ᵐ ω ∂P,
      taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
        {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
          z.1 ≤ 0 ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
            (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧ z.2.2 = Sign.minus} = 0 := by
  have h120out := h120 P p hp0 hp1 e s U he_meas he hs hes hU hU_ind
  let B : Set (Set.Ioi (0 : ℝ)) := {x |
    -Real.log (r : ℝ) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
  let A : Set (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)) :=
    Set.Iic 0 ×ˢ (B ×ˢ {Sign.minus})
  let μ := lebesgueNNReal.prod
    (levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p))
  have hB : MeasurableSet B := by
    change MeasurableSet
      ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ)} ∩
        {x : Set.Ioi (0 : ℝ) | (x : ℝ) ≤ -Real.log (1 - (r : ℝ))})
    exact (measurableSet_le measurable_const measurable_subtypeVal).inter
      (measurableSet_le measurable_subtypeVal measurable_const)
  have hA : MeasurableSet A := by
    dsimp [A]
    exact measurableSet_Iic.prod (hB.prod (measurableSet_singleton Sign.minus))
  have hμA : μ A = 0 := by
    dsimp [μ, A]
    rw [Measure.prod_prod, lebesgueNNReal_Iic_zero_gateBridge]
    simp
  have hcount := ae_poissonRandomMeasure_count_eq_zero_of_zero_intensity
    P μ (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) h120out.2 A hA hμA
  have hset : A = {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
      z.1 ≤ 0 ∧ z.2.1 ∈ B ∧ z.2.2 = Sign.minus} := by
    ext z
    simp [A]
  filter_upwards [hcount] with ω hω
  have hω' : taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
      {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
        z.1 ≤ 0 ∧ z.2.1 ∈ B ∧ z.2.2 = Sign.minus} = 0 := by
    rw [← hset]
    exact hω
  simpa [B, and_assoc] using hω'

/-- T119 starts the Lamperti process at zero, and the T120 Poisson law has no
atoms at time zero; together the tagged size-count pair starts at zero. -/
theorem ae_taggedBandPair_zero_of_T119_T120
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (r : Set.Ioo (1 / 2 : ℝ) 1)
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u}) :
    ∀ᵐ ω ∂P,
      ((taggedLampertiXi (e ω) (U ω) 0).toReal,
        (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
          {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
            z.1 ≤ 0 ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
              (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
              z.2.2 = Sign.minus}).toReal) = (0, 0) := by
  have h119out := h119 P e U he_meas he hU
    (indepFun_excursion_U_of_excursion_sign_U P e s U hU_ind)
  have hSub : IsSubordinatorWithLevyMeasure
      (fun u ω => (taggedLampertiXi (e ω) (U ω) u).toReal) P levyMeasureTagged :=
    h119out.2.1
  have hxi0 : ∀ᵐ ω ∂P, (taggedLampertiXi (e ω) (U ω) 0).toReal = 0 := by
    filter_upwards [hSub.2.1] with ω hω
    exact hω.1
  have hcount0 := ae_taggedBandCount_atZero_eq_zero_of_T120
    P p hp0 hp1 e s U he_meas he hs hes hU hU_ind r h120
  filter_upwards [hxi0, hcount0] with ω hxi hcount
  rw [hxi, hcount]
  simp

/-- A process with stationary increments that starts at zero almost surely
has an almost surely measurable value at each fixed time. -/
theorem HasStatIndepIncrements.aemeasurable_of_ae_zero
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [AddGroup E]
    (X : ℝ≥0 → Ω → E) (P : Measure Ω)
    (hX : HasStatIndepIncrements X P) (t : ℝ≥0)
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0) :
    AEMeasurable (fun ω => X t ω) P := by
  have hLaw : HasLaw (fun ω => X (0 + t) ω - X 0 ω) (P.map (X t)) P :=
    hX.1 0 t
  have hEq : (fun ω => X t ω) =ᵐ[P]
      (fun ω => X (0 + t) ω - X 0 ω) := by
    filter_upwards [hzero] with ω hω
    simp [hω]
  have hLaw' := hLaw.congr hEq
  simpa using hLaw'.aemeasurable

/-- T124 makes the balanced-size and marked-count pair almost surely
measurable once its zero initial value is known. -/
theorem aeMeasurable_taggedBandPair_of_T124
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (v : ℝ≥0)
    (hzero : ∀ᵐ ω ∂P,
      ((taggedLampertiXi (e ω) (U ω) 0).toReal,
        (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
          {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
            z.1 ≤ 0 ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
              (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
              z.2.2 = Sign.minus}).toReal) = (0, 0))
    (h124 : GateStatements.taggedXi_markedCount_increments.{u}) :
    AEMeasurable (fun ω =>
      ((taggedLampertiXi (e ω) (U ω) v).toReal,
        (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
          {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
            z.1 ≤ v ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
              (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
              z.2.2 = Sign.minus}).toReal)) P := by
  let B : Set (Set.Ioi (0 : ℝ)) := {x |
    -Real.log (r : ℝ) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
  let A : Set (Set.Ioi (0 : ℝ) × Sign) := B ×ˢ {Sign.minus}
  have hA : MeasurableSet A := by
    dsimp [A]
    have hB : MeasurableSet B := by
      change MeasurableSet
        ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ)} ∩
          {x : Set.Ioi (0 : ℝ) | (x : ℝ) ≤ -Real.log (1 - (r : ℝ))})
      exact (measurableSet_le measurable_const measurable_subtypeVal).inter
        (measurableSet_le measurable_subtypeVal measurable_const)
    exact hB.prod (measurableSet_singleton Sign.minus)
  have hAfinite :
      levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p) A ≠ ⊤ := by
    dsimp [A, B]
    rw [Measure.prod_prod, levyMeasureTagged_band]
    have hband : ENNReal.ofReal
        (2 * Real.sqrt (2 / Real.pi) * (2 * (r : ℝ) - 1) /
          Real.sqrt ((r : ℝ) * (1 - (r : ℝ)))) ≠ ⊤ :=
      ENNReal.ofReal_ne_top
    have hmark : bernoulliMeasure Sign.plus Sign.minus p {Sign.minus} ≠ ⊤ :=
      measure_ne_top _ _
    exact ENNReal.mul_ne_top hband hmark
  let X : ℝ≥0 → Ω → ℝ × ℝ := fun t ω =>
    ((taggedLampertiXi (e ω) (U ω) t).toReal,
      (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
        {z | z.1 ≤ t ∧ z.2 ∈ A}).toReal)
  have hX := h124 P p hp0 hp1 e s U he_meas he hs hes hU hU_ind A hA hAfinite
  have hzero' : ∀ᵐ ω ∂P, X 0 ω = 0 := by
    filter_upwards [hzero] with ω hω
    simpa [X, A, B, and_assoc] using hω
  have hmeas := HasStatIndepIncrements.aemeasurable_of_ae_zero X P hX v hzero'
  simpa [X, A, B, and_assoc] using hmeas
/-- The gate hypotheses alone provide the zero-start condition required by
the T124 measurability bridge. -/
theorem aeMeasurable_taggedBandPair_of_gates
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (v : ℝ≥0)
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u})
    (h124 : GateStatements.taggedXi_markedCount_increments.{u}) :
    AEMeasurable (fun ω =>
      ((taggedLampertiXi (e ω) (U ω) v).toReal,
        (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
          {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
            z.1 ≤ v ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
              (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
              z.2.2 = Sign.minus}).toReal)) P := by
  exact aeMeasurable_taggedBandPair_of_T124 P p hp0 hp1 e s U he_meas he hs hes hU hU_ind
    r v (ae_taggedBandPair_zero_of_T119_T120 P p hp0 hp1 e s U he_meas he hs hes hU hU_ind
      r h119 h120) h124

/-- The T125 unit exponential moment transfers through the pathwise
T119/T120 decomposition to the law of the Lamperti size and marked count. -/
theorem kappaStar_pairLawMoment_le_one_of_gates
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (γ : Set.Iio (0 : ℝ)) (v : ℝ≥0)
    (h116 : GateStatements.phiGamma_eq_levyMeasureTagged)
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u})
    (h124 : GateStatements.taggedXi_markedCount_increments.{u})
    (h125 : GateStatements.taggedMarkedJumps_exponential_formula.{u}) :
    ∫ z, Real.exp (kappaStar ⟨p, hp0, hp1⟩ γ r * z.1 +
      (γ : ℝ) * z.2) ∂(P.map (fun ω =>
        ((taggedLampertiXi (e ω) (U ω) v).toReal,
          (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
            {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
              z.1 ≤ v ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
                (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
                z.2.2 = Sign.minus}).toReal))) ≤ 1 := by
  let κ : ℝ := kappaStar ⟨p, hp0, hp1⟩ γ r
  let X : Ω → ℝ := fun ω => (taggedLampertiXi (e ω) (U ω) v).toReal
  let C : Ω → ℝ := fun ω =>
    (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
      {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
        z.1 ≤ v ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
          (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
          z.2.2 = Sign.minus}).toReal
  let H : Ω → ℝ := fun ω =>
    ∫ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign | z.1 ≤ v},
      κ * (z.2.1 : ℝ) + t134MarkedBandCorrection
        {x : Set.Ioi (0 : ℝ) |
          -Real.log (r : ℝ) ≤ (x : ℝ) ∧
            (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
        (γ : ℝ) z.2 ∂taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
  have hXC := aeMeasurable_taggedBandPair_of_gates P p hp0 hp1 e s U
    he_meas he hs hes hU hU_ind r v h119 h120 h124
  have hH : ∫ ω, Real.exp (H ω) ∂P ≤ 1 := by
    simpa [H, κ] using kappaStar_markedExpMoment_le_one_of_gates
      P p hp0 hp1 e s U he_meas he hs hes hU hU_ind r γ v h116 h125
  have hrep : ∀ᵐ ω ∂P, H ω = κ * X ω + (γ : ℝ) * C ω := by
    filter_upwards [ae_t134MarkedIntegral_eq_lamperti_count_of_gates
      P p hp0 hp1 e s U he_meas he hs hes hU hU_ind r v κ (γ : ℝ)
      h119 h120] with ω hω
    exact hω
  simpa [X, C, κ] using expPair_map_integral_le_one_of_ae_representation
    P X C H κ (γ : ℝ) hXC hH hrep


end LISPowerLaw.Proofs.BalancedPoisson

end
