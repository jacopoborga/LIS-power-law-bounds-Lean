module

public import Mathlib
public import LISPowerLaw.Frozen.D92_IsPoissonRandomMeasure
public import LISPowerLaw.Frozen.D94_taggedMarkedJumpMeasure
public import LISPowerLaw.Frozen.D105_nthBalancedNegHeight
public import LISPowerLaw.Frozen.D72_lebesgueNNReal
public import LISPowerLaw.Proofs.BalancedPoisson.Band
public import LISPowerLaw.Proofs.FragmentCells.Core

/-! The indicator-set Laplace transform used to count Poisson atoms in bounded windows. -/

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

private theorem nnreal_toReal_range_poissonBand :
    Set.range NNReal.toReal = Set.Ici (0 : ℝ) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.val_nonneg
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

private theorem nnreal_toReal_measurableEmbedding_poissonBand :
    MeasurableEmbedding NNReal.toReal := by
  change MeasurableEmbedding (Nonneg.val : Nonneg ℝ → ℝ)
  apply Topology.IsEmbedding.measurableEmbedding Nonneg.isEmbedding_val
  change MeasurableSet (Set.range NNReal.toReal)
  rw [nnreal_toReal_range_poissonBand]
  exact measurableSet_Ici

private theorem lebesgueNNReal_Iic_poissonBand (u : ℝ≥0) :
    lebesgueNNReal (Set.Iic u) = ENNReal.ofNNReal u := by
  rw [show lebesgueNNReal = (volume : Measure ℝ).comap NNReal.toReal by rfl,
    MeasureTheory.Measure.comap_apply NNReal.toReal
      nnreal_toReal_measurableEmbedding_poissonBand.injective
      nnreal_toReal_measurableEmbedding_poissonBand.measurableSet_image' _ measurableSet_Iic]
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

theorem poisson_laplace_indicator {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (N : Ω → Measure α) (P : Measure Ω) (μ : Measure α) [SigmaFinite μ]
    (hN : IsPoissonRandomMeasure N P μ) (A : Set α) (hA : MeasurableSet A)
    (hμA : μ A < ∞) :
    ∫ ω, Real.exp (-∫ x, A.indicator (fun _ : α => (1 : ℝ)) x ∂N ω) ∂P =
      Real.exp (-∫ x, 1 - Real.exp (-(A.indicator (fun _ : α => (1 : ℝ)) x)) ∂μ) := by
  have hmeas : Measurable (A.indicator (fun _ : α => (1 : ℝ))) :=
    measurable_const.indicator hA
  have hnonneg : ∀ x, 0 ≤ A.indicator (fun _ : α => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ A <;> simp [Set.indicator, hx]
  have hint : Integrable (A.indicator (fun _ : α => (1 : ℝ))) μ := by
    exact (integrableOn_const (C := (1 : ℝ)) (μ := μ) (s := A)
      hμA.ne (by simp)).integrable_indicator hA
  rcases hN with ⟨_, hLaplace⟩
  exact (hLaplace (A.indicator (fun _ : α => (1 : ℝ))) hmeas hnonneg hint).2.2

theorem poisson_laplace_indicator_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (N : Ω → Measure α) (P : Measure Ω) (μ : Measure α) [SigmaFinite μ]
    (hN : IsPoissonRandomMeasure N P μ) (A : Set α) (hA : MeasurableSet A)
    (hμA : μ A < ∞) :
    ∫ ω, Real.exp (-∫ x, A.indicator (fun _ : α => (1 : ℝ)) x ∂N ω) ∂P =
      Real.exp (-((1 - Real.exp (-1)) * μ.real A)) := by
  rw [poisson_laplace_indicator N P μ hN A hA hμA]
  have hfun : (fun x : α => 1 - Real.exp (-(A.indicator (fun _ : α => (1 : ℝ)) x))) =
      A.indicator (fun _ : α => 1 - Real.exp (-1)) := by
    funext x
    by_cases hx : x ∈ A <;> simp [Set.indicator, hx]
  rw [hfun, integral_indicator_const _ hA]
  simp [smul_eq_mul, mul_comm]

theorem poisson_laplace_indicator_lintegral_eq {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α]
    (N : Ω → Measure α) (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure α) [SigmaFinite μ]
    (hN : IsPoissonRandomMeasure N P μ) (A : Set α) (hA : MeasurableSet A)
    (hμA : μ A < ∞) :
    ∫⁻ ω, ENNReal.ofReal
      (Real.exp (-∫ x, A.indicator (fun _ : α => (1 : ℝ)) x ∂N ω)) ∂P =
      ENNReal.ofReal (Real.exp (-((1 - Real.exp (-1)) * μ.real A))) := by
  let f : α → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hfmeas : Measurable f := measurable_const.indicator hA
  have hfnn : ∀ x, 0 ≤ f x := by
    intro x
    by_cases hx : x ∈ A <;> simp [f, hx]
  have hfint : Integrable f μ := by
    exact (integrableOn_const (C := (1 : ℝ)) (μ := μ) (s := A)
      hμA.ne (by simp)).integrable_indicator hA
  rcases hN with ⟨_, hLaplace⟩
  obtain ⟨hNint, hFae, hmean⟩ := hLaplace f hfmeas hfnn hfint
  let F : Ω → ℝ := fun ω => Real.exp (-∫ x, f x ∂N ω)
  have hFbound : ∀ᵐ ω ∂P, ‖F ω‖ ≤ 1 := by
    filter_upwards [hNint] with ω hω
    have hI : 0 ≤ ∫ x, f x ∂N ω :=
      integral_nonneg_of_ae (ae_of_all _ hfnn)
    have hE : Real.exp (-∫ x, f x ∂N ω) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    simpa [F, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using hE
  have hFint : Integrable F P := Integrable.of_bound hFae.aestronglyMeasurable 1 hFbound
  have hFnn : 0 ≤ᵐ[ P] F := ae_of_all _ (fun ω => Real.exp_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hFint hFnn]
  rw [show (∫ ω, F ω ∂P) =
      ∫ ω, Real.exp (-∫ x, f x ∂N ω) ∂P by rfl, hmean]
  have hfun : (fun x : α => 1 - Real.exp (-f x)) =
      A.indicator (fun _ : α => 1 - Real.exp (-1)) := by
    funext x
    by_cases hx : x ∈ A <;> simp [f, hx]
  rw [hfun, integral_indicator_const _ hA]
  rw [smul_eq_mul]
  congr 2
  ring

/-- Markov's bound for the low-count event, expressed through the exponential count
transform. The preceding Laplace identity evaluates the numerator for Poisson measures. -/
theorem poisson_exp_count_tail {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (N : Ω → Measure α) (P : Measure Ω) (μ : Measure α) [SigmaFinite μ]
    (hN : IsPoissonRandomMeasure N P μ) (A : Set α) (hA : MeasurableSet A)
    (hμA : μ A < ∞) (K : ℝ) :
    P {ω | ENNReal.ofReal (Real.exp (-K)) ≤
        ENNReal.ofReal (Real.exp (-∫ x, A.indicator (fun _ : α => (1 : ℝ)) x ∂N ω))} ≤
      (∫⁻ ω, ENNReal.ofReal
        (Real.exp (-∫ x, A.indicator (fun _ : α => (1 : ℝ)) x ∂N ω)) ∂P) /
        ENNReal.ofReal (Real.exp (-K)) := by
  let L : Ω → ℝ := fun ω =>
    Real.exp (-∫ x, A.indicator (fun _ : α => (1 : ℝ)) x ∂N ω)
  have hL : AEMeasurable L P := by
    rcases hN with ⟨_, hLaplace⟩
    exact (hLaplace (A.indicator (fun _ : α => (1 : ℝ)))
      (measurable_const.indicator hA)
      (by
        intro x
        by_cases hx : x ∈ A <;> simp [Set.indicator, hx])
      ((integrableOn_const (C := (1 : ℝ)) (μ := μ) (s := A)
        hμA.ne (by simp)).integrable_indicator hA)).2.1
  have hY : AEMeasurable (fun ω => ENNReal.ofReal (L ω)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable hL
  have hε0 : ENNReal.ofReal (Real.exp (-K)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hεtop : ENNReal.ofReal (Real.exp (-K)) ≠ ∞ :=
    ENNReal.ofReal_ne_top
  simpa only [L] using
    (MeasureTheory.meas_ge_le_lintegral_div hY hε0 hεtop)

/-- A positive finite-window Poisson rate makes the low-count Markov bound vanish as
the time window increases. -/
theorem poisson_laplace_decay (c K : ℝ) (hc : 0 < c) :
    Tendsto (fun u : ℝ => ENNReal.ofReal (Real.exp (K - c * u))) atTop (𝓝 0) := by
  have harg : Tendsto (fun u : ℝ => K - c * u) atTop atBot := by
    have hmul : Tendsto (fun u : ℝ => c * u) atTop atTop :=
      tendsto_id.const_mul_atTop hc
    have hneg : Tendsto (fun u : ℝ => -(c * u)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hmul
    have heq : (fun u : ℝ => K - c * u) = fun u => -(c * u) + K := by
      funext u
      ring
    rw [heq]
    exact tendsto_atBot_add_const_right atTop K hneg
  have hexp : Tendsto (fun u : ℝ => Real.exp (K - c * u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp harg
  have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hexp
  simpa [Function.comp_def] using hcomp

/-- The intensity of the bounded-time, balanced-size, negative-mark rectangle. -/
theorem taggedBandWindow_intensity (p : I) (r : Set.Ioo (1 / 2 : ℝ) 1) (u : ℝ≥0) :
    (lebesgueNNReal.prod (levyMeasureTagged.prod
      (bernoulliMeasure Sign.plus Sign.minus p)))
        (Set.Iic u ×ˢ
          ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
            (x : ℝ) ≤ -Real.log (1 - (r : ℝ))} ×ˢ {Sign.minus})) =
      ENNReal.ofNNReal u * (levyMeasureTagged
        {x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
          (x : ℝ) ≤ -Real.log (1 - (r : ℝ))} * unitInterval.toNNReal (σ p)) := by
  rw [Measure.prod_prod, Measure.prod_prod, lebesgueNNReal_Iic_poissonBand,
    levyMeasureTagged_band]
  simp
theorem taggedBandWindow_intensity_real (p : I) (r : Set.Ioo (1 / 2 : ℝ) 1)
    (u : ℝ≥0) :
    (lebesgueNNReal.prod (levyMeasureTagged.prod
      (bernoulliMeasure Sign.plus Sign.minus p))).real
        (Set.Iic u ×ˢ
          ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
            (x : ℝ) ≤ -Real.log (1 - (r : ℝ))} ×ˢ {Sign.minus})) =
      (u : ℝ) *
        (levyMeasureTagged
          {x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
            (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}).toReal *
        (unitInterval.toNNReal (σ p) : ℝ) := by
  rw [Measure.real_def, taggedBandWindow_intensity, ENNReal.toReal_mul,
    ENNReal.toReal_mul]
  simp only [ENNReal.coe_toReal]
  ring
theorem taggedBandWindow_laplace {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (p : I) (r : Set.Ioo (1 / 2 : ℝ) 1) (u : ℝ≥0)
    (N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign))
    (hN : IsPoissonRandomMeasure N P
      (lebesgueNNReal.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p)))) :
    ∫ ω, Real.exp (-∫ x,
      (Set.Iic u ×ˢ
        ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
          (x : ℝ) ≤ -Real.log (1 - (r : ℝ))} ×ˢ {Sign.minus})).indicator
            (fun _ => (1 : ℝ)) x ∂N ω) ∂P =
      Real.exp (-((1 - Real.exp (-1)) * ((u : ℝ) *
        (levyMeasureTagged
          {x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
            (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}).toReal *
        (unitInterval.toNNReal (σ p) : ℝ)))) := by
  let B : Set (Set.Ioi (0 : ℝ)) :=
    {x | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
  let A : Set (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign) := Set.Iic u ×ˢ (B ×ˢ {Sign.minus})
  have hA : MeasurableSet A := by
    dsimp [A, B]
    measurability
  have hfinite :
      (lebesgueNNReal.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p))) A < ∞ := by
    rw [taggedBandWindow_intensity]
    apply ENNReal.mul_lt_top
    · simp
    · apply ENNReal.mul_lt_top
      · rw [levyMeasureTagged_band]
        exact ENNReal.ofReal_lt_top
      · simp
  have hformula := poisson_laplace_indicator_eq N P
    (lebesgueNNReal.prod (levyMeasureTagged.prod
      (bernoulliMeasure Sign.plus Sign.minus p))) hN A hA hfinite
  rw [hformula, taggedBandWindow_intensity_real]

theorem taggedBandWindow_laplace_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (r : Set.Ioo (1 / 2 : ℝ) 1) (u : ℝ≥0)
    (N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign))
    (hN : IsPoissonRandomMeasure N P
      (lebesgueNNReal.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p)))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-∫ x,
      (Set.Iic u ×ˢ
        ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
          (x : ℝ) ≤ -Real.log (1 - (r : ℝ))} ×ˢ {Sign.minus})).indicator
            (fun _ => (1 : ℝ)) x ∂N ω)) ∂P =
      ENNReal.ofReal (Real.exp (-((1 - Real.exp (-1)) * ((u : ℝ) *
        (levyMeasureTagged
          {x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
            (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}).toReal *
        (unitInterval.toNNReal (σ p) : ℝ))))) := by
  let B : Set (Set.Ioi (0 : ℝ)) :=
    {x | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
  let A : Set (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign) := Set.Iic u ×ˢ (B ×ˢ {Sign.minus})
  have hA : MeasurableSet A := by
    dsimp [A, B]
    measurability
  have hfinite :
      (lebesgueNNReal.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p))) A < ∞ := by
    rw [taggedBandWindow_intensity]
    apply ENNReal.mul_lt_top
    · simp
    · apply ENNReal.mul_lt_top
      · rw [levyMeasureTagged_band]
        exact ENNReal.ofReal_lt_top
      · simp
  have hformula := poisson_laplace_indicator_lintegral_eq N P
    (lebesgueNNReal.prod (levyMeasureTagged.prod
      (bernoulliMeasure Sign.plus Sign.minus p))) hN A hA hfinite
  rw [taggedBandWindow_intensity_real] at hformula
  simpa [A, B] using hformula
theorem taggedBandWindow_counts_unbounded_of_prm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp1 : (p : ℝ) < 1) (r : Set.Ioo (1 / 2 : ℝ) 1)
    (N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign))
    (hN : IsPoissonRandomMeasure N P
      (lebesgueNNReal.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p)))) (K : ℝ) :
    P {ω | ∀ u : ℝ≥0,
      (N ω).real (Set.Iic u ×ˢ
        ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
          (x : ℝ) ≤ -Real.log (1 - (r : ℝ))} ×ˢ {Sign.minus})) ≤ K} = 0 := by
  let B : Set (Set.Ioi (0 : ℝ)) :=
    {x | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
  let A (u : ℝ≥0) : Set (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign) :=
    Set.Iic u ×ˢ (B ×ˢ {Sign.minus})
  let E (u : ℝ≥0) : Set Ω := {ω | ENNReal.ofReal (Real.exp (-K)) ≤
    ENNReal.ofReal (Real.exp (-∫ x,
      (A u).indicator (fun _ => (1 : ℝ)) x ∂N ω))}
  let c : ℝ := (1 - Real.exp (-1)) *
    (levyMeasureTagged B).toReal * (unitInterval.toNNReal (σ p) : ℝ)
  have hband : 0 < (levyMeasureTagged B).toReal := by
    apply ENNReal.toReal_pos (levyMeasureTagged_band_pos r).ne'
    rw [levyMeasureTagged_band]
    exact ENNReal.ofReal_ne_top
  have hmark : 0 < (unitInterval.toNNReal (σ p) : ℝ) := by
    rw [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    linarith [hp1]
  have hc : 0 < c := by
    dsimp [c]
    apply mul_pos
    · apply mul_pos
      · apply sub_pos.mpr
        simp
      · exact hband
    · exact hmark
  have htime : Tendsto (fun u : ℝ≥0 => (u : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hdecay : Tendsto (fun u : ℝ≥0 => ENNReal.ofReal
      (Real.exp (K - c * (u : ℝ)))) atTop (𝓝 0) :=
    (poisson_laplace_decay c K hc).comp htime
  apply le_antisymm
  · apply ge_of_tendsto hdecay
    filter_upwards with u
    have hfinite :
        (lebesgueNNReal.prod (levyMeasureTagged.prod
          (bernoulliMeasure Sign.plus Sign.minus p))) (A u) < ∞ := by
      rw [show A u = Set.Iic u ×ˢ (B ×ˢ {Sign.minus}) by rfl,
        taggedBandWindow_intensity]
      apply ENNReal.mul_lt_top
      · simp
      · apply ENNReal.mul_lt_top
        · rw [levyMeasureTagged_band]
          exact ENNReal.ofReal_lt_top
        · simp
    have htail := poisson_exp_count_tail N P
      (lebesgueNNReal.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p))) hN (A u) (by
          dsimp [A, B]
          measurability) hfinite K
    rw [show A u = Set.Iic u ×ˢ (B ×ˢ {Sign.minus}) by rfl,
      taggedBandWindow_laplace_lintegral P p r u N hN] at htail
    have hquot :
        ENNReal.ofReal (Real.exp (-c * (u : ℝ))) / ENNReal.ofReal (Real.exp (-K)) =
          ENNReal.ofReal (Real.exp (K - c * (u : ℝ))) := by
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
      congr 1
      calc
        Real.exp (-c * (u : ℝ)) / Real.exp (-K) =
            Real.exp ((-c * (u : ℝ)) - (-K)) := by rw [← Real.exp_sub]
        _ = Real.exp (K - c * (u : ℝ)) := by congr 1; ring
    have hrate : Real.exp
        (-((1 - Real.exp (-1)) * ((u : ℝ) *
          (levyMeasureTagged B).toReal * (unitInterval.toNNReal (σ p) : ℝ)))) =
        Real.exp (-c * (u : ℝ)) := by
      congr 1
      dsimp [c]
      ring
    rw [hrate, hquot] at htail
    have hsubset : {ω | ∀ v : ℝ≥0, (N ω).real (A v) ≤ K} ⊆ E u := by
      intro ω hω
      change ENNReal.ofReal (Real.exp (-K)) ≤
        ENNReal.ofReal (Real.exp (-∫ x, (A u).indicator (fun _ => (1 : ℝ)) x ∂N ω))
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hcount : ∫ x, (A u).indicator (fun _ => (1 : ℝ)) x ∂N ω =
          (N ω).real (A u) := integral_indicator_one (by
        dsimp [A, B]
        measurability)
      rw [hcount]
      exact neg_le_neg (hω u)
    exact (measure_mono hsubset).trans htail
  · exact bot_le

theorem ae_taggedBandWindow_counts_unbounded {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp1 : (p : ℝ) < 1) (r : Set.Ioo (1 / 2 : ℝ) 1)
    (N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign))
    (hN : IsPoissonRandomMeasure N P
      (lebesgueNNReal.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p)))) :
    ∀ᵐ ω ∂P, ∀ K : ℕ, ∃ u : ℝ≥0,
      (K : ℝ) < (N ω).real (Set.Iic u ×ˢ
        ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
          (x : ℝ) ≤ -Real.log (1 - (r : ℝ))} ×ˢ {Sign.minus})) := by
  let B : Set (Set.Ioi (0 : ℝ)) :=
    {x | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
  let A (u : ℝ≥0) : Set (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign) :=
    Set.Iic u ×ˢ (B ×ˢ {Sign.minus})
  let E (K : ℕ) : Set Ω := {ω | ∀ u : ℝ≥0, (N ω).real (A u) ≤ (K : ℝ)}
  have hzero : ∀ K : ℕ, P (E K) = 0 := by
    intro K
    have hzero := taggedBandWindow_counts_unbounded_of_prm P p hp1 r N hN (K : ℝ)
    simpa [E, A, B] using hzero
  have hUnion : P (⋃ K : ℕ, E K) = 0 := (measure_iUnion_null_iff).2 hzero
  have hAE : ∀ᵐ ω ∂P, ω ∉ ⋃ K : ℕ, E K := by
    rw [ae_iff]
    have hset : {ω : Ω | ¬ω ∉ ⋃ K : ℕ, E K} = ⋃ K : ℕ, E K := by
      ext ω
      simp
    rw [hset]
    exact hUnion
  filter_upwards [hAE] with ω hω
  intro K
  by_contra hnot
  apply hω
  refine Set.mem_iUnion.2 ⟨K, ?_⟩
  intro u
  exact le_of_not_gt (fun hlt => hnot ⟨u, hlt⟩)
theorem nthBalancedNegHeight_lt_top_of_encard_bound (e : C(I, ℝ)) (s : ℕ → Sign)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (t : I) (k : ℕ) (b : ℝ)
    (hb : (k : ℕ∞) ≤
      (balancedNegHeights e s r t ∩ Set.Iic b).encard) :
    nthBalancedNegHeight e s r t k < ⊤ := by
  have hle : nthBalancedNegHeight e s r t k ≤ (b : EReal) := by
    unfold nthBalancedNegHeight
    exact iInf_le_of_le b (iInf_le _ hb)
  exact lt_of_le_of_lt hle (EReal.coe_lt_top b)

theorem measure_sum_dirac_map_apply_encard {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : ι → α) (A : Set α) (hA : MeasurableSet A) :
    (Measure.sum fun i => Measure.dirac (f i)) A = (f ⁻¹' A).encard := by
  classical
  rw [Measure.sum_apply _ hA]
  calc
    (∑' i, Measure.dirac (f i) A) =
        ∑' i, (f ⁻¹' A).indicator (fun _ : ι => (1 : ℝ≥0∞)) i := by
      congr 1
      funext i
      simp [Set.indicator]
    _ = ∑' i : f ⁻¹' A, (1 : ℝ≥0∞) := (tsum_subtype _ _).symm
    _ = (f ⁻¹' A).encard := by simp

theorem taggedMarkedJumpMeasure_window_encard (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (u : ℝ≥0) :
    taggedMarkedJumpMeasure e s t
        (Set.Iic u ×ˢ
          ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
            (x : ℝ) ≤ -Real.log (1 - (r : ℝ))} ×ˢ {Sign.minus})) =
      ((fun x : {x : ℝ × Sign // 0 < x.1 ∧ x.1 ∈ branchingHeights e s x.2 ∧
        0 < taggedFragmentLength e t x.1 ∧
        taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1} =>
          ((taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩).toNNReal,
            (⟨Real.log (taggedFragmentLengthLeft e t x.1.1) -
              Real.log (taggedFragmentLength e t x.1.1),
              sub_pos.mpr (Real.log_lt_log x.2.2.2.1 x.2.2.2.2)⟩ : Set.Ioi (0 : ℝ)),
            x.1.2)) ⁻¹' (Set.Iic u ×ˢ
              ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
                (x : ℝ) ≤ -Real.log (1 - (r : ℝ))} ×ˢ {Sign.minus}))).encard := by
  classical
  have hA : MeasurableSet
      (Set.Iic u ×ˢ
        ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
          (x : ℝ) ≤ -Real.log (1 - (r : ℝ))} ×ˢ {Sign.minus})) := by
    measurability
  rw [taggedMarkedJumpMeasure]
  exact measure_sum_dirac_map_apply_encard _ _ hA

theorem nat_lt_enat_of_real_enat_cast_lt {n : ℕ∞} {K : ℕ}
    (h : (K : ℝ) < ((n : ℝ≥0∞).toReal)) : (K : ℕ∞) < n := by
  by_contra hnot
  have hle : n ≤ (K : ℕ∞) := le_of_not_gt hnot
  have hcast : (n : ℝ≥0∞) ≤ (K : ℝ≥0∞) := ENat.toENNReal_mono hle
  have hreal : (n : ℝ≥0∞).toReal ≤ (K : ℝ) := by
    calc
      (n : ℝ≥0∞).toReal ≤ (K : ℝ≥0∞).toReal :=
        ENNReal.toReal_mono (by simp) hcast
      _ = (K : ℝ) := by simp
  linarith

theorem taggedMarkedJumpMeasure_window_real_eq_encard (e : C(I, ℝ)) (s : ℕ → Sign)
    (t : I) (r : Set.Ioo (1 / 2 : ℝ) 1) (u : ℝ≥0) :
    Measure.real (taggedMarkedJumpMeasure e s t)
      (Set.Iic u ×ˢ
        ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
          (x : ℝ) ≤ -Real.log (1 - (r : ℝ))} ×ˢ {Sign.minus})) =
      (((fun x : {x : ℝ × Sign // 0 < x.1 ∧ x.1 ∈ branchingHeights e s x.2 ∧
        0 < taggedFragmentLength e t x.1 ∧
        taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1} =>
          ((taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩).toNNReal,
            (⟨Real.log (taggedFragmentLengthLeft e t x.1.1) -
              Real.log (taggedFragmentLength e t x.1.1),
              sub_pos.mpr (Real.log_lt_log x.2.2.2.1 x.2.2.2.2)⟩ : Set.Ioi (0 : ℝ)),
            x.1.2)) ⁻¹' (Set.Iic u ×ˢ
              ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
                (x : ℝ) ≤ -Real.log (1 - (r : ℝ))} ×ˢ {Sign.minus}))).encard : ℝ≥0∞).toReal := by
  rw [measureReal_def, taggedMarkedJumpMeasure_window_encard]

theorem taggedMarkedJumpMeasure_window_encard_gt_of_real_gt (e : C(I, ℝ))
    (s : ℕ → Sign) (t : I) (r : Set.Ioo (1 / 2 : ℝ) 1) (u : ℝ≥0) (K : ℕ)
    (h : (K : ℝ) < Measure.real (taggedMarkedJumpMeasure e s t)
      (Set.Iic u ×ˢ
        ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
          (x : ℝ) ≤ -Real.log (1 - (r : ℝ))} ×ˢ {Sign.minus}))) :
    (K : ℕ∞) < ((fun x : {x : ℝ × Sign // 0 < x.1 ∧
      x.1 ∈ branchingHeights e s x.2 ∧ 0 < taggedFragmentLength e t x.1 ∧
      taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1} =>
        ((taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩).toNNReal,
          (⟨Real.log (taggedFragmentLengthLeft e t x.1.1) -
            Real.log (taggedFragmentLength e t x.1.1),
            sub_pos.mpr (Real.log_lt_log x.2.2.2.1 x.2.2.2.2)⟩ : Set.Ioi (0 : ℝ)),
          x.1.2)) ⁻¹' (Set.Iic u ×ˢ
            ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
              (x : ℝ) ≤ -Real.log (1 - (r : ℝ))} ×ˢ {Sign.minus}))).encard := by
  apply nat_lt_enat_of_real_enat_cast_lt
  rw [← taggedMarkedJumpMeasure_window_real_eq_encard]
  exact h

theorem ae_taggedMarkedJumpMeasure_window_encard_unbounded
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp1 : (p : ℝ) < 1) (r : Set.Ioo (1 / 2 : ℝ) 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (hN : IsPoissonRandomMeasure (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) P
      (lebesgueNNReal.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p)))) :
    ∀ᵐ ω ∂P, ∀ K : ℕ, ∃ u : ℝ≥0,
      (K : ℕ∞) < ((fun x : {x : ℝ × Sign // 0 < x.1 ∧
        x.1 ∈ branchingHeights (e ω) (s ω) x.2 ∧
        0 < taggedFragmentLength (e ω) (U ω) x.1 ∧
        taggedFragmentLength (e ω) (U ω) x.1 <
          taggedFragmentLengthLeft (e ω) (U ω) x.1} =>
          ((taggedLampertiClock (e ω) (U ω)
              ⟨x.1.1, le_of_lt x.2.1⟩).toNNReal,
            (⟨Real.log (taggedFragmentLengthLeft (e ω) (U ω) x.1.1) -
              Real.log (taggedFragmentLength (e ω) (U ω) x.1.1),
              sub_pos.mpr (Real.log_lt_log x.2.2.2.1 x.2.2.2.2)⟩ : Set.Ioi (0 : ℝ)),
            x.1.2)) ⁻¹' (Set.Iic u ×ˢ
              ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
                (x : ℝ) ≤ -Real.log (1 - (r : ℝ))} ×ˢ {Sign.minus}))).encard := by
  have hcounts := ae_taggedBandWindow_counts_unbounded P p hp1 r
    (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) hN
  filter_upwards [hcounts] with ω hω
  intro K
  obtain ⟨u, hu⟩ := hω K
  exact ⟨u, taggedMarkedJumpMeasure_window_encard_gt_of_real_gt
    (e ω) (s ω) (U ω) r u K hu⟩

theorem taggedMarkedJumpMeasure_window_height_injOn (e : C(I, ℝ)) (s : ℕ → Sign)
    (t : I) (r : Set.Ioo (1 / 2 : ℝ) 1) (u : ℝ≥0) :
    Set.InjOn (fun x : {x : ℝ × Sign // 0 < x.1 ∧
      x.1 ∈ branchingHeights e s x.2 ∧ 0 < taggedFragmentLength e t x.1 ∧
      taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1} => x.1.1)
      ((fun x : {x : ℝ × Sign // 0 < x.1 ∧ x.1 ∈ branchingHeights e s x.2 ∧
        0 < taggedFragmentLength e t x.1 ∧
        taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1} =>
          ((taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩).toNNReal,
            (⟨Real.log (taggedFragmentLengthLeft e t x.1.1) -
              Real.log (taggedFragmentLength e t x.1.1),
              sub_pos.mpr (Real.log_lt_log x.2.2.2.1 x.2.2.2.2)⟩ : Set.Ioi (0 : ℝ)),
            x.1.2)) ⁻¹' (Set.Iic u ×ˢ
              ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
                (x : ℝ) ≤ -Real.log (1 - (r : ℝ))} ×ˢ {Sign.minus}))) := by
  intro x hx y hy hheight
  apply Subtype.ext
  apply Prod.ext
  · exact hheight
  · have hx' := hx
    have hy' := hy
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Iic, Set.mem_ofPred_eq,
      Set.mem_singleton_iff] at hx' hy'
    exact hx'.2.2.trans hy'.2.2.symm

theorem taggedFragmentLength_pos_height_lt_value (e : C(I, ℝ)) (t : I) (b : ℝ)
    (hpos : 0 < taggedFragmentLength e t b) : b < e t := by
  have hvol : 0 < (volume (taggedCell e t b)).toReal := hpos
  have hcellpos : 0 < volume (taggedCell e t b) :=
    ENNReal.toReal_pos_iff.mp hvol |>.1
  have hcell : (taggedCell e t b).Nonempty := by
    by_contra hne
    have hempty : taggedCell e t b = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp [hempty] at hcellpos
  obtain ⟨v, hv⟩ := hcell
  have htseg := (LISPowerLaw.Proofs.FragmentCells.mem_taggedCell_iff e t v b).mp hv
  have htfrag : t ∈ excursionFragment e b :=
    htseg Set.left_mem_uIcc
  exact htfrag.2

theorem taggedBand_log_ratio_bounds (r : Set.Ioo (1 / 2 : ℝ) 1)
    {Fleft F : ℝ} (hFleft : 0 < Fleft) (hF : 0 < F)
    (hlo : -Real.log (r : ℝ) ≤ Real.log Fleft - Real.log F)
    (hhi : Real.log Fleft - Real.log F ≤ -Real.log (1 - (r : ℝ))) :
    (1 - (r : ℝ)) * Fleft ≤ F ∧ F ≤ (r : ℝ) * Fleft := by
  have hratio : Real.log Fleft - Real.log F = Real.log (Fleft / F) := by
    rw [Real.log_div (ne_of_gt hFleft) (ne_of_gt hF)]
  rw [hratio] at hlo hhi
  have hrpos : 0 < (r : ℝ) := by linarith [r.2.1]
  have hlowExp := Real.exp_le_exp.mpr hlo
  have hlow : 1 / (r : ℝ) ≤ Fleft / F := by
    simpa [Real.exp_neg, Real.exp_log hrpos,
      Real.exp_log (div_pos hFleft hF)] using hlowExp
  have hhighExp := Real.exp_le_exp.mpr hhi
  have hhigh : Fleft / F ≤ 1 / (1 - (r : ℝ)) := by
    simpa [Real.exp_neg, Real.exp_log (sub_pos.mpr r.2.2),
      Real.exp_log (div_pos hFleft hF)] using hhighExp
  constructor
  · have hmul : (1 - (r : ℝ)) * Fleft ≤ F := by
      have hmul := (div_le_iff₀ hF).mp hhigh
      have hbound : Fleft ≤ F / (1 - (r : ℝ)) := by
        simpa [div_eq_mul_inv, mul_comm] using hmul
      simpa [mul_comm] using (le_div_iff₀ (sub_pos.mpr r.2.2)).mp hbound
    exact hmul
  · have hmul : F ≤ (r : ℝ) * Fleft := by
      have hfinal := (div_le_div_iff₀ hrpos hF).mp hlow
      simpa [mul_comm] using hfinal
    exact hmul

private theorem volume_splitCell_eq_side_sum_BPO {f : C(I, ℝ)} {m : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x) :
    volume (splitCell f m hm) =
      volume (splitCell f m hm ∩ Set.Iio m) +
        volume (splitCell f m hm ∩ Set.Ioi m) := by
  let S := splitCell f m hm
  let L := S ∩ Set.Iio m
  let R := S ∩ Set.Ioi m
  have hdecomp : S = L ∪ R ∪ (S ∩ {m}) := by
    ext x
    simp only [L, R, Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      rcases lt_trichotomy x m with hxm | hxm | hmx
      · exact Or.inl (Or.inl ⟨hx, hxm⟩)
      · exact Or.inr ⟨hx, hxm⟩
      · exact Or.inl (Or.inr ⟨hx, hmx⟩)
    · intro hx
      rcases hx with hx | hx
      · rcases hx with hx | hx
        · exact hx.1
        · exact hx.1
      · exact hx.1
  have hdisjLR : Disjoint L R := by
    rw [Set.disjoint_left]
    intro x hxL hxR
    exact (not_lt_of_ge hxL.2.le) hxR.2
  have hdisjPoint : Disjoint (L ∪ R) (S ∩ {m}) := by
    rw [Set.disjoint_left]
    intro x hx hxP
    rcases hx with hxL | hxR
    · have hxm : x = m := hxP.2
      rw [hxm] at hxL
      exact (lt_irrefl m) hxL.2
    · have hxm : x = m := hxP.2
      rw [hxm] at hxR
      exact (lt_irrefl m) hxR.2
  have hmeasS : MeasurableSet S := by
    dsimp [S]
    exact isOpen_interior.measurableSet
  have hmeasR : MeasurableSet R := hmeasS.inter measurableSet_Ioi
  have hmeasPoint : MeasurableSet (S ∩ {m}) :=
    hmeasS.inter (measurableSet_singleton m)
  have hsubset : S ∩ ({m} : Set I) ⊆ ({m} : Set I) :=
    fun _ hx => hx.2
  have hzero : volume (S ∩ {m}) = 0 :=
    measure_mono_null hsubset (measure_singleton (μ := (volume : Measure I)) m)
  calc
    volume S = volume ((L ∪ R) ∪ (S ∩ {m})) := by rw [← hdecomp]
    _ = volume (L ∪ R) + volume (S ∩ {m}) := measure_union hdisjPoint hmeasPoint
    _ = volume L + volume R := by rw [measure_union hdisjLR hmeasR, hzero]; simp

theorem balancedNegHeights_of_splitCell_logBand (f : C(I, ℝ)) (w : ℕ → Sign)
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (r : Set.Ioo (1 / 2 : ℝ) 1) {m : I}
    (hm : m ∈ Set.Ioo (0 : I) 1) (hsg : MinSign f w m Sign.minus)
    {t : I} (htsplit : t ∈ splitCell f m (minSign_splitCellWitness f w m Sign.minus hm hsg))
    (htm : t ≠ m) (hFpos : 0 < taggedFragmentLength f t (f m))
    (hlo : -Real.log (r : ℝ) ≤
      Real.log (taggedFragmentLengthLeft f t (f m)) -
        Real.log (taggedFragmentLength f t (f m)))
    (hhi : Real.log (taggedFragmentLengthLeft f t (f m)) -
        Real.log (taggedFragmentLength f t (f m)) ≤ -Real.log (1 - (r : ℝ))) :
    f m ∈ balancedNegHeights f w r t := by
  let hmLocal := minSign_splitCellWitness f w m Sign.minus hm hsg
  have hFleft : 0 < taggedFragmentLengthLeft f t (f m) :=
    lt_of_lt_of_le hFpos (LISPowerLaw.Proofs.FragmentCells.taggedFragmentLength_le_left
      f t (f m))
  have hbounds := taggedBand_log_ratio_bounds r hFleft hFpos hlo hhi
  let Vleft := (volume (splitCell f m hmLocal ∩ Set.Iio m)).toReal
  let Vright := (volume (splitCell f m hmLocal ∩ Set.Ioi m)).toReal
  have hparent : taggedFragmentLengthLeft f t (f m) = Vleft + Vright := by
    rw [LISPowerLaw.Proofs.FragmentCells.taggedFragmentLengthLeft_of_mem_splitCell
      hmLocal htsplit]
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← volume_splitCell_eq_side_sum_BPO hmLocal]
  have hside :
      max Vleft Vright ≤ (r : ℝ) * (Vleft + Vright) := by
    rcases lt_or_gt_of_ne htm with htm | hmt
    · have hcell := LISPowerLaw.Proofs.FragmentCells.taggedCell_eq_splitCell_inter_Iio
        hmLocal hf htsplit htm
      have hFside : taggedFragmentLength f t (f m) = Vleft := by
        change (volume (taggedCell f t (f m))).toReal = Vleft
        rw [hcell]
      rcases hbounds with ⟨hlo', hhi'⟩
      rw [hFside, hparent] at hlo' hhi'
      apply max_le_iff.mpr
      constructor
      · exact hhi'
      · nlinarith [hlo']
    · have hcell := LISPowerLaw.Proofs.FragmentCells.taggedCell_eq_splitCell_inter_Ioi
        hmLocal hf htsplit hmt
      have hFside : taggedFragmentLength f t (f m) = Vright := by
        change (volume (taggedCell f t (f m))).toReal = Vright
        rw [hcell]
      rcases hbounds with ⟨hlo', hhi'⟩
      rw [hFside, hparent] at hlo' hhi'
      apply max_le_iff.mpr
      constructor
      · nlinarith [hlo']
      · exact hhi'
  unfold balancedNegHeights
  simp only [Set.mem_ofPred_eq]
  exact ⟨m, hm, hsg, rfl, htsplit, hside⟩

theorem taggedMarkedJumpMeasure_window_encard_le_balancedInter (e : C(I, ℝ))
    (s : ℕ → Sign) (t : I) (r : Set.Ioo (1 / 2 : ℝ) 1) (b : ℝ)
    (uNN : ℝ≥0)
    (S : Set {x : ℝ × Sign // 0 < x.1 ∧ x.1 ∈ branchingHeights e s x.2 ∧
      0 < taggedFragmentLength e t x.1 ∧
      taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1})
    (hS : S =
      (fun x : {x : ℝ × Sign // 0 < x.1 ∧ x.1 ∈ branchingHeights e s x.2 ∧
        0 < taggedFragmentLength e t x.1 ∧
        taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1} =>
          ((taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩).toNNReal,
            (⟨Real.log (taggedFragmentLengthLeft e t x.1.1) -
              Real.log (taggedFragmentLength e t x.1.1),
              sub_pos.mpr (Real.log_lt_log x.2.2.2.1 x.2.2.2.2)⟩ : Set.Ioi (0 : ℝ)),
            x.1.2)) ⁻¹' (Set.Iic uNN ×ˢ
              ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
                (x : ℝ) ≤ -Real.log (1 - (r : ℝ))} ×ˢ {Sign.minus})))
    (hBalanced : ∀ x ∈ S, x.1.1 ∈ balancedNegHeights e s r t)
  (hBound : ∀ x ∈ S, x.1.1 ≤ b) :
  S.encard ≤ (balancedNegHeights e s r t ∩ Set.Iic b).encard := by
  apply Set.encard_le_encard_of_injOn
    (f := fun x : {x : ℝ × Sign // 0 < x.1 ∧ x.1 ∈ branchingHeights e s x.2 ∧
      0 < taggedFragmentLength e t x.1 ∧
      taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1} => x.1.1)
  · intro x hx
    exact ⟨hBalanced x hx, hBound x hx⟩
  · rw [hS]
    exact taggedMarkedJumpMeasure_window_height_injOn e s t r uNN

noncomputable def taggedMarkedJumpWindowSource (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (u : ℝ≥0) :
    Set {x : ℝ × Sign // 0 < x.1 ∧ x.1 ∈ branchingHeights e s x.2 ∧
      0 < taggedFragmentLength e t x.1 ∧
      taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1} :=
  (fun x : {x : ℝ × Sign // 0 < x.1 ∧ x.1 ∈ branchingHeights e s x.2 ∧
      0 < taggedFragmentLength e t x.1 ∧
      taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1} =>
        ((taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩).toNNReal,
          (⟨Real.log (taggedFragmentLengthLeft e t x.1.1) -
            Real.log (taggedFragmentLength e t x.1.1),
            sub_pos.mpr (Real.log_lt_log x.2.2.2.1 x.2.2.2.2)⟩ : Set.Ioi (0 : ℝ)),
          x.1.2)) ⁻¹' (Set.Iic u ×ˢ
            ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
              (x : ℝ) ≤ -Real.log (1 - (r : ℝ))} ×ˢ {Sign.minus}))

theorem ae_nthBalancedNegHeight_lt_top_of_window_transfer
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp1 : (p : ℝ) < 1) (r : Set.Ioo (1 / 2 : ℝ) 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (hN : IsPoissonRandomMeasure (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) P
      (lebesgueNNReal.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p))))
    (hBalanced : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, ∀ x ∈
      taggedMarkedJumpWindowSource (e ω) (s ω) (U ω) r u,
        x.1.1 ∈ balancedNegHeights (e ω) (s ω) r (U ω)) (k : ℕ) :
    ∀ᵐ ω ∂P, nthBalancedNegHeight (e ω) (s ω) r (U ω) k < ⊤ := by
  have hcount := ae_taggedMarkedJumpMeasure_window_encard_unbounded P p hp1 r e s U hN
  filter_upwards [hcount, hBalanced] with ω hcount hBalanced
  have ⟨u, hu⟩ := hcount k
  have hle :
      (taggedMarkedJumpWindowSource (e ω) (s ω) (U ω) r u).encard ≤
        (balancedNegHeights (e ω) (s ω) r (U ω) ∩
          Set.Iic ((e ω) (U ω))).encard := by
    apply taggedMarkedJumpMeasure_window_encard_le_balancedInter
      (e ω) (s ω) (U ω) r ((e ω) (U ω)) u
      (S := taggedMarkedJumpWindowSource (e ω) (s ω) (U ω) r u)
    · rfl
    · exact hBalanced u
    · intro x hx
      exact (taggedFragmentLength_pos_height_lt_value (e ω) (U ω) x.1.1
        x.2.2.2.1).le
  exact nthBalancedNegHeight_lt_top_of_encard_bound (e ω) (s ω) r (U ω) k
    ((e ω) (U ω))
    ((le_of_lt (hu.trans_le hle)))

end LISPowerLaw.Proofs.BalancedPoisson

end
