module

public import LISPowerLaw.Proofs.PoissonRM.ConstructionBlocks

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-!
Proof plan for the Laplace-functional Poisson random measure infrastructure:
1. Prove compact moment uniqueness on `[0,1]` and finite products by polynomial density.
2. Construct the random measure blockwise from Poisson counts and `infinitePi` samples.
3. Derive first moment, pushforward, restriction, count-law, and independence results from
   the Laplace functional and compact moment uniqueness.
4. Prove the nonnegative Laplace identity and the signed exponential formula by truncation.

The current file records the requested public API while those four proof layers are developed.
-/

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {N : Ω → Measure α} {P : Measure Ω} {μ : Measure α} [SigmaFinite μ]

theorem IsLaplacePRM.laplaceLevelCutoff (hN : IsLaplacePRM N P μ)
    {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfi : Integrable (fun x => 1 - Real.exp (-f x)) μ) (n : ℕ) :
    (∀ᵐ ω ∂P, Integrable (LISPowerLaw.Proofs.PoissonRM.laplaceLevelCutoff f n) (N ω)) ∧
    AEMeasurable (fun ω => Real.exp
      (-∫ x, LISPowerLaw.Proofs.PoissonRM.laplaceLevelCutoff f n x ∂N ω)) P ∧
    ∫ ω, Real.exp
      (-∫ x, LISPowerLaw.Proofs.PoissonRM.laplaceLevelCutoff f n x ∂N ω) ∂P =
      Real.exp (-∫ x, 1 - Real.exp
        (-LISPowerLaw.Proofs.PoissonRM.laplaceLevelCutoff f n x) ∂μ) := by
  rcases hN with ⟨_, hLap⟩
  have hcutm : Measurable (LISPowerLaw.Proofs.PoissonRM.laplaceLevelCutoff f n) :=
    (Measurable.min hf measurable_const).indicator (measurableSet_le measurable_const hf)
  have hcut0 : ∀ x, 0 ≤ LISPowerLaw.Proofs.PoissonRM.laplaceLevelCutoff f n x :=
    fun x => (laplaceLevelCutoff_nonneg_le hf0 n x).1
  have hcuti : Integrable (LISPowerLaw.Proofs.PoissonRM.laplaceLevelCutoff f n) μ :=
    integrable_laplaceLevelCutoff hf hf0 hfi n
  exact hLap (LISPowerLaw.Proofs.PoissonRM.laplaceLevelCutoff f n)
    hcutm hcut0 hcuti

theorem IsLaplacePRM.aemeasurable_laplaceIntegral (hN : IsLaplacePRM N P μ)
    {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfi : Integrable (fun x => 1 - Real.exp (-f x)) μ) :
    AEMeasurable (fun ω => if ∫⁻ x, ENNReal.ofReal (f x) ∂N ω = ∞ then 0
      else Real.exp (-((∫⁻ x, ENNReal.ofReal (f x) ∂N ω).toReal))) P := by
  let F : ℕ → Ω → ℝ := fun n ω =>
    Real.exp (-∫ x, LISPowerLaw.Proofs.PoissonRM.laplaceLevelCutoff f n x ∂N ω)
  let G : Ω → ℝ := fun ω =>
    if ∫⁻ x, ENNReal.ofReal (f x) ∂N ω = ∞ then 0
    else Real.exp (-((∫⁻ x, ENNReal.ofReal (f x) ∂N ω).toReal))
  have hFmeas : ∀ n, AEMeasurable (F n) P := by
    intro n
    exact IsLaplacePRM.laplaceLevelCutoff hN hf hf0 hfi n |>.2.1
  have hAll : ∀ᵐ ω ∂P, ∀ n, Integrable
      (LISPowerLaw.Proofs.PoissonRM.laplaceLevelCutoff f n) (N ω) := by
    rw [ae_all_iff]
    intro n
    exact IsLaplacePRM.laplaceLevelCutoff hN hf hf0 hfi n |>.1
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (G ω)) := by
    filter_upwards [hAll] with ω hω
    simpa only [F, G] using tendsto_exp_neg_integral_laplaceLevelCutoff hf hf0 hω
  have hGmeas : AEMeasurable G P :=
    aemeasurable_of_tendsto_metrizable_ae atTop hFmeas hlim
  simpa only [G] using hGmeas

theorem IsLaplacePRM.laplace_of_integrable_extended (hN : IsLaplacePRM N P μ)
    {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfi : Integrable (fun x => 1 - Real.exp (-f x)) μ) :
    ∫ ω, (if ∫⁻ x, ENNReal.ofReal (f x) ∂N ω = ∞ then 0
      else Real.exp (-((∫⁻ x, ENNReal.ofReal (f x) ∂N ω).toReal))) ∂P =
      Real.exp (-∫ x, 1 - Real.exp (-f x) ∂μ) := by
  let F : ℕ → Ω → ℝ := fun n ω =>
    Real.exp (-∫ x, LISPowerLaw.Proofs.PoissonRM.laplaceLevelCutoff f n x ∂N ω)
  let G : Ω → ℝ := fun ω =>
    if ∫⁻ x, ENNReal.ofReal (f x) ∂N ω = ∞ then 0
    else Real.exp (-((∫⁻ x, ENNReal.ofReal (f x) ∂N ω).toReal))
  have hP : IsProbabilityMeasure P := hN.1
  have hFmeas : ∀ n, AEMeasurable (F n) P := by
    intro n
    exact IsLaplacePRM.laplaceLevelCutoff hN hf hf0 hfi n |>.2.1
  have hGmeas : AEMeasurable G P := by
    simpa only [G] using IsLaplacePRM.aemeasurable_laplaceIntegral
      hN hf hf0 hfi
  have hAll : ∀ᵐ ω ∂P, ∀ n, Integrable
      (LISPowerLaw.Proofs.PoissonRM.laplaceLevelCutoff f n) (N ω) := by
    rw [ae_all_iff]
    intro n
    exact IsLaplacePRM.laplaceLevelCutoff hN hf hf0 hfi n |>.1
  have hlimit : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (G ω)) := by
    filter_upwards [hAll] with ω hω
    simpa only [F, G] using tendsto_exp_neg_integral_laplaceLevelCutoff hf hf0 hω
  have hFbound : ∀ n, ∀ᵐ ω ∂P, ‖F n ω‖ ≤ 1 := by
    intro n
    filter_upwards [IsLaplacePRM.laplaceLevelCutoff hN hf hf0 hfi n |>.1] with ω hω
    have hnonneg : 0 ≤ ∫ x, LISPowerLaw.Proofs.PoissonRM.laplaceLevelCutoff f n x ∂N ω :=
      integral_nonneg (fun x => (laplaceLevelCutoff_nonneg_le hf0 n x).1)
    change ‖Real.exp (-∫ x,
      LISPowerLaw.Proofs.PoissonRM.laplaceLevelCutoff f n x ∂N ω)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnonneg)
  have hOne : Integrable (fun _ : Ω => (1 : ℝ)) P :=
    @integrable_bounded_probability_aux Ω _ P hP (fun _ => 1) measurable_const
      (Filter.Eventually.of_forall fun _ => by simp)
  have hDCT := tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ))
    (fun n => (hFmeas n).aestronglyMeasurable) hOne hFbound hlimit
  have hFn : ∀ n, ∫ ω, F n ω ∂P = Real.exp
      (-∫ x, 1 - Real.exp (-LISPowerLaw.Proofs.PoissonRM.laplaceLevelCutoff f n x) ∂μ) := by
    intro n
    simpa only [F] using
      (IsLaplacePRM.laplaceLevelCutoff hN hf hf0 hfi n).2.2
  have hsource : Tendsto (fun n => Real.exp
      (-∫ x, 1 - Real.exp (-LISPowerLaw.Proofs.PoissonRM.laplaceLevelCutoff f n x) ∂μ)) atTop
      (𝓝 (Real.exp (-∫ x, 1 - Real.exp (-f x) ∂μ))) := by
    have hdef := tendsto_integral_laplaceLevelCutoff_defect hf hf0 hfi
    exact Real.continuous_exp.continuousAt.tendsto.comp hdef.neg
  have hlimInt : Tendsto (fun n => ∫ ω, F n ω ∂P) atTop
      (𝓝 (∫ ω, G ω ∂P)) := hDCT
  apply tendsto_nhds_unique hlimInt
  convert hsource using 1
  funext n
  exact hFn n

/-- A positive rescaling preserves integrability of the Laplace defect. -/
theorem integrable_scaled_laplace_defect {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfi : Integrable (fun x => 1 - Real.exp (-f x)) μ) (n : ℕ) :
    Integrable (fun x => 1 - Real.exp (-(f x / (n + 1 : ℝ)))) μ := by
  let d : α → ℝ := fun x => 1 - Real.exp (-(f x / (n + 1 : ℝ)))
  let g : α → ℝ := fun x => 1 - Real.exp (-f x)
  have hdmeas : Measurable d := by
    dsimp [d]
    exact measurable_const.sub (Real.continuous_exp.measurable.comp
      (measurable_neg.comp (hf.div_const _)))
  have hg0 : ∀ x, 0 ≤ g x := by
    intro x
    dsimp [g]
    have he : Real.exp (-f x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [hf0 x])
    linarith
  have hd0 : ∀ x, 0 ≤ d x := by
    intro x
    dsimp [d]
    have hscale : 0 ≤ f x / (n + 1 : ℝ) := div_nonneg (hf0 x) (by positivity)
    have he : Real.exp (-(f x / (n + 1 : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hbound : ∀ x, ‖d x‖ ≤ g x := by
    intro x
    have hscale : 0 ≤ f x / (n + 1 : ℝ) := div_nonneg (hf0 x) (by positivity)
    have hle : f x / (n + 1 : ℝ) ≤ f x := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hf0 x]
    have hExp : Real.exp (-f x) ≤ Real.exp (-(f x / (n + 1 : ℝ))) :=
      Real.exp_le_exp.mpr (neg_le_neg hle)
    rw [Real.norm_eq_abs, abs_of_nonneg (hd0 x)]
    dsimp [d, g]
    linarith
  have hdom : Integrable d μ := hfi.mono' hdmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)
  simpa only [d] using hdom

/-- Scaling a nonnegative integrand scales its extended integral, including infinite values. -/
theorem lintegral_ofReal_div {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : Measurable f) (_hf0 : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x, ENNReal.ofReal (f x / c) ∂ν =
      (∫⁻ x, ENNReal.ofReal (f x) ∂ν) * ENNReal.ofReal (c⁻¹) := by
  have hpoint (x : α) : ENNReal.ofReal (f x / c) =
      ENNReal.ofReal (f x) * ENNReal.ofReal (c⁻¹) := by
    rw [ENNReal.ofReal_div_of_pos hc, div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hc]
  rw [show (fun x => ENNReal.ofReal (f x / c)) =
      fun x => ENNReal.ofReal (f x) * ENNReal.ofReal (c⁻¹) from funext hpoint]
  exact lintegral_mul_const (ENNReal.ofReal (c⁻¹))
    (ENNReal.measurable_ofReal.comp hf)

/-- The Laplace transform of a fixed extended mass under vanishing positive rescaling tends to
one for finite mass and to zero for infinite mass. -/
theorem tendsto_exp_neg_scaled_lintegral (a : ℝ≥0∞) :
    Tendsto (fun n : ℕ => if a * ENNReal.ofReal ((n + 1 : ℝ)⁻¹) = ∞ then 0
      else Real.exp (-((a * ENNReal.ofReal ((n + 1 : ℝ)⁻¹)).toReal))) atTop
      (𝓝 (if a = ∞ then 0 else 1)) := by
  by_cases ha : a = ∞
  · have hseq : (fun n : ℕ => if a * ENNReal.ofReal ((n + 1 : ℝ)⁻¹) = ∞ then 0
        else Real.exp (-((a * ENNReal.ofReal ((n + 1 : ℝ)⁻¹)).toReal))) =
        fun _ => (0 : ℝ) := by
      funext n
      have hc : ENNReal.ofReal ((n + 1 : ℝ)⁻¹) ≠ 0 :=
        ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
      simp [ha, hc]
    rw [hseq]
    simp [ha]
  · have hrecip0 := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
      (tendsto_add_atTop_nat 1)
    have hrecip : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
      convert hrecip0 using 1
      · ext n
        simp [div_eq_mul_inv, Nat.cast_add]
    have hreal : (fun n : ℕ => if a * ENNReal.ofReal ((n + 1 : ℝ)⁻¹) = ∞ then 0
        else Real.exp (-((a * ENNReal.ofReal ((n + 1 : ℝ)⁻¹)).toReal))) =
        fun n => Real.exp (-(a.toReal * ((n + 1 : ℕ) : ℝ)⁻¹)) := by
      funext n
      have hfactor : ENNReal.ofReal ((n + 1 : ℝ)⁻¹) ≠ ∞ := ENNReal.ofReal_ne_top
      have hprod : a * ENNReal.ofReal ((n + 1 : ℝ)⁻¹) ≠ ∞ :=
        ENNReal.mul_ne_top ha hfactor
      rw [ite_eq_right hprod, ENNReal.toReal_mul, ENNReal.toReal_ofReal]
      · congr 2
        norm_num [Nat.cast_add]
      · positivity
    rw [hreal]
    have harg : Tendsto (fun n : ℕ => -(a.toReal * ((n + 1 : ℕ) : ℝ)⁻¹)) atTop
        (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hrecip).neg
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp harg
    convert hexp using 1
    · ext n
      simp
    · simp [ha]

/-- The first-order Laplace defect quotient converges to its argument. -/
theorem tendsto_nat_mul_one_sub_exp_neg_div (x : ℝ) :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) *
      (1 - Real.exp (-x / ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 x) := by
  let t : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)⁻¹
  let φ : ℝ → ℝ := Real.exp ∘ (HMul.hMul (-x))
  have hrecip0 := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
    (tendsto_add_atTop_nat 1)
  have hrecip : Tendsto t atTop (𝓝 0) := by
    convert hrecip0 using 1
    · ext n
      simp [t, div_eq_mul_inv, Nat.cast_add]
  have htPos : ∀ᶠ n : ℕ in atTop, t n ∈ Set.Ioi (0 : ℝ) :=
    Filter.Eventually.of_forall fun n => by
      exact inv_pos.mpr (by positivity)
  have htWithin : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hrecip, htPos⟩
  have hφ : HasDerivAt φ (-x) 0 := by
    have hinner : HasDerivAt (fun y : ℝ => (-x) * y) (-x) 0 :=
      hasDerivAt_const_mul (-x)
    have hcomp := (Real.hasDerivAt_exp ((-x) * 0)).comp 0 hinner
    simpa [φ] using hcomp
  have hslope := hφ.tendsto_slope_zero_right.comp htWithin
  have hseq : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) *
      (1 - Real.exp (-x / ((n + 1 : ℕ) : ℝ)))) = fun n => -(slope φ 0 (t n)) := by
    funext n
    dsimp [slope, φ, t]
    simp only [sub_zero, mul_zero, Real.exp_zero, inv_inv, div_eq_mul_inv]
    ring
  rw [hseq]
  convert hslope.neg using 1
  · ext n
    simp [slope]
  · simp

/-- Integrating the rescaled Laplace defect recovers the integral of a nonnegative integrable
function. -/
theorem tendsto_integral_nat_mul_laplace_defect {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfi : Integrable f μ) :
    Tendsto (fun n : ℕ => ∫ x,
      ((n + 1 : ℕ) : ℝ) * (1 - Real.exp (-(f x / ((n + 1 : ℕ) : ℝ)))) ∂μ)
      atTop (𝓝 (∫ x, f x ∂μ)) := by
  let d : ℕ → α → ℝ := fun n x =>
    ((n + 1 : ℕ) : ℝ) * (1 - Real.exp (-(f x / ((n + 1 : ℕ) : ℝ))))
  have hdm : ∀ n, Measurable (d n) := by
    intro n
    dsimp [d]
    exact measurable_const.mul (measurable_const.sub
      (Real.continuous_exp.measurable.comp
        (measurable_neg.comp (hf.div_const _))))
  have hd0 : ∀ n x, 0 ≤ d n x := by
    intro n x
    dsimp [d]
    have hu : 0 ≤ f x / ((n + 1 : ℕ) : ℝ) := div_nonneg (hf0 x) (by positivity)
    have he : Real.exp (- (f x / ((n + 1 : ℕ) : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    positivity
  have hbound : ∀ n x, ‖d n x‖ ≤ f x := by
    intro n x
    have hc : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hu : 0 ≤ f x / ((n + 1 : ℕ) : ℝ) := div_nonneg (hf0 x) hc.le
    have hdef : 1 - Real.exp (-(f x / ((n + 1 : ℕ) : ℝ))) ≤
        f x / ((n + 1 : ℕ) : ℝ) := by
      have h := Real.add_one_le_exp (-(f x / ((n + 1 : ℕ) : ℝ)))
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (hd0 n x)]
    dsimp [d]
    calc
      _ ≤ ((n + 1 : ℕ) : ℝ) *
          (f x / ((n + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hdef hc.le
      _ = f x := by field_simp
  have hpoint : ∀ x, Tendsto (fun n => d n x) atTop (𝓝 (f x)) := by
    intro x
    simpa only [d, neg_div] using tendsto_nat_mul_one_sub_exp_neg_div (f x)
  have hDCT := tendsto_integral_of_dominated_convergence f
    (fun n => (hdm n).aestronglyMeasurable) hfi
    (by intro n; exact Filter.Eventually.of_forall (hbound n))
    (Filter.Eventually.of_forall hpoint)
  simpa only [d] using hDCT

/-- If nonnegative exponents converge, the corresponding rescaled exponential defect has the same
limit. -/
theorem tendsto_nat_mul_one_sub_exp_neg_div_of_tendsto {a : ℕ → ℝ} {L : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) (ha0 : ∀ n, 0 ≤ a n) :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) *
      (1 - Real.exp (-a n / ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 L) := by
  let c : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)
  let q : ℕ → ℝ := fun n => a n / c n
  have hrecip0 := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
    (tendsto_add_atTop_nat 1)
  have hrecip : Tendsto (fun n : ℕ => (c n)⁻¹) atTop (𝓝 0) := by
    convert hrecip0 using 1
    · ext n
      simp [c, div_eq_mul_inv, Nat.cast_add]
  have hq : Tendsto q atTop (𝓝 0) := by
    simpa [q, div_eq_mul_inv] using ha.mul hrecip
  have hqSmall : ∀ᶠ n : ℕ in atTop, q n < 1 :=
    hq.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hmul (n : ℕ) : c n * q n = a n := by
    dsimp [q]
    have hc : c n ≠ 0 := by positivity
    field_simp [hc]
  have hTaylor : ∀ᶠ n : ℕ in atTop,
      |(1 - Real.exp (-q n)) - q n| ≤ q n ^ 2 := by
    filter_upwards [hqSmall] with n hn
    have hq0 : 0 ≤ q n := div_nonneg (ha0 n) (by positivity)
    have hqabs : |(-q n)| ≤ 1 := by
      rw [abs_of_nonpos (neg_nonpos.mpr hq0)]
      linarith
    have ht := Real.abs_exp_sub_one_sub_id_le hqabs
    have heq : |(1 - Real.exp (-q n)) - q n| =
        |Real.exp (-q n) - 1 - (-q n)| := by
      have harg : (1 - Real.exp (-q n)) - q n =
          -(Real.exp (-q n) - 1 - (-q n)) := by ring
      rw [harg, abs_neg]
    rw [heq]
    simpa only [neg_sq] using ht
  have hupper : Tendsto (fun n : ℕ => c n * q n ^ 2) atTop (𝓝 0) := by
    have heq : (fun n : ℕ => c n * q n ^ 2) = fun n => a n * q n := by
      funext n
      rw [← hmul n]
      ring
    rw [heq]
    simpa using ha.mul hq
  have hdiff : ∀ᶠ n : ℕ in atTop,
      |c n * (1 - Real.exp (-q n)) - a n| ≤ c n * q n ^ 2 := by
    filter_upwards [hTaylor] with n hn
    rw [← hmul n, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < c n)]
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  have habs : Tendsto (fun n : ℕ => |c n * (1 - Real.exp (-q n)) - a n|)
      atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) hdiff hupper
  have hsub : Tendsto (fun n : ℕ => c n * (1 - Real.exp (-q n)) - a n)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using habs
  have hsum := ha.add hsub
  convert hsum using 1
  · ext n
    simp only [c, q]
    rw [neg_div]
    ring
  · simp
theorem ae_lintegral_ne_top_of_integrable_laplace_defect (hN : IsLaplacePRM N P μ)
    {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfi : Integrable (fun x => 1 - Real.exp (-f x)) μ) :
    ∀ᵐ ω ∂P, ∫⁻ x, ENNReal.ofReal (f x) ∂N ω ≠ ∞ := by
  let H : ℕ → Ω → ℝ := fun n ω =>
    if ∫⁻ x, ENNReal.ofReal (f x / (n + 1 : ℝ)) ∂N ω = ∞ then 0
    else Real.exp (-((∫⁻ x, ENNReal.ofReal (f x / (n + 1 : ℝ)) ∂N ω).toReal))
  let G : Ω → ℝ := fun ω =>
    if ∫⁻ x, ENNReal.ofReal (f x) ∂N ω = ∞ then 0 else 1
  have hP : IsProbabilityMeasure P := hN.1
  have hscaleInt : ∀ n : ℕ, Integrable
      (fun x => 1 - Real.exp (-(f x / (n + 1 : ℝ)))) μ := by
    intro n
    exact integrable_scaled_laplace_defect hf hf0 hfi n
  have hHmeas : ∀ n, AEMeasurable (H n) P := by
    intro n
    have hscaledm : Measurable (fun x => f x / (n + 1 : ℝ)) := hf.div_const _
    have hscaled0 : ∀ x, 0 ≤ f x / (n + 1 : ℝ) := by
      intro x
      exact div_nonneg (hf0 x) (by positivity)
    simpa only [H] using IsLaplacePRM.aemeasurable_laplaceIntegral hN
      hscaledm hscaled0 (hscaleInt n)
  have hlimit : ∀ᵐ ω ∂P, Tendsto (fun n => H n ω) atTop (𝓝 (G ω)) := by
    filter_upwards with ω
    have hscale (n : ℕ) :
        ∫⁻ x, ENNReal.ofReal (f x / (n + 1 : ℝ)) ∂N ω =
          (∫⁻ x, ENNReal.ofReal (f x) ∂N ω) *
            ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
      exact lintegral_ofReal_div hf hf0 (by positivity)
    simpa only [H, G, hscale] using
      tendsto_exp_neg_scaled_lintegral (∫⁻ x, ENNReal.ofReal (f x) ∂N ω)
  have hGmeas : AEMeasurable G P :=
    aemeasurable_of_tendsto_metrizable_ae atTop hHmeas hlimit
  have hHbound : ∀ n, ∀ᵐ ω ∂P, ‖H n ω‖ ≤ 1 := by
    intro n
    filter_upwards with ω
    by_cases htop : ∫⁻ x, ENNReal.ofReal (f x / (n + 1 : ℝ)) ∂N ω = ∞
    · simp [H, htop]
    · simp only [H, htop, ite_false, Real.norm_eq_abs,
        abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
  have hOne : Integrable (fun _ : Ω => (1 : ℝ)) P :=
    @integrable_bounded_probability_aux Ω _ P hP (fun _ => 1) measurable_const
      (Filter.Eventually.of_forall fun _ => by simp)
  have hDCT := tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ))
    (fun n => (hHmeas n).aestronglyMeasurable) hOne hHbound hlimit
  have hHformula : ∀ n, ∫ ω, H n ω ∂P =
      Real.exp (-∫ x, 1 - Real.exp (-(f x / (n + 1 : ℝ))) ∂μ) := by
    intro n
    have hscaledm : Measurable (fun x => f x / (n + 1 : ℝ)) := hf.div_const _
    have hscaled0 : ∀ x, 0 ≤ f x / (n + 1 : ℝ) := by
      intro x
      exact div_nonneg (hf0 x) (by positivity)
    simpa only [H] using IsLaplacePRM.laplace_of_integrable_extended hN
      hscaledm hscaled0 (hscaleInt n)
  have hsource : Tendsto (fun n : ℕ => Real.exp
      (-∫ x, 1 - Real.exp (-(f x / (n + 1 : ℝ))) ∂μ)) atTop (𝓝 1) := by
    have hdef := tendsto_integral_scaled_laplace_defect hf hf0 hfi
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hdef.neg
    convert hexp using 1
    · ext n
      rfl
    · norm_num
  have hlimInt : Tendsto (fun n => ∫ ω, H n ω ∂P) atTop (𝓝 (∫ ω, G ω ∂P)) := hDCT
  have hGint : ∫ ω, G ω ∂P = 1 := by
    apply tendsto_nhds_unique hlimInt
    convert hsource using 1
    funext n
    exact hHformula n
  have hGint' : Integrable G P := by
    apply (MemLp.of_bound hGmeas.aestronglyMeasurable 1 ?_).integrable le_rfl
    filter_upwards with ω
    by_cases htop : ∫⁻ x, ENNReal.ofReal (f x) ∂N ω = ∞ <;> simp [G, htop]
  have hsub : Integrable (fun ω => 1 - G ω) P := hOne.sub hGint'
  have hzero : ∫ ω, (1 - G ω) ∂P = 0 := by
    rw [integral_sub hOne hGint']
    simp [hGint]
  have hnonneg : 0 ≤ᵐ[P] fun ω => 1 - G ω := by
    filter_upwards with ω
    by_cases htop : ∫⁻ x, ENNReal.ofReal (f x) ∂N ω = ∞ <;> simp [G, htop]
  have hae : (fun ω => 1 - G ω) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hsub).mp hzero
  filter_upwards [hae] with ω hω
  by_contra htop
  have hGzero : G ω = 0 := by simp [G, htop]
  simp only [Pi.zero_apply] at hω
  linarith

/-- The first-moment formula for nonnegative real integrable test functions, obtained by
differentiating the Laplace functional at zero. -/
theorem IsLaplacePRM.lintegral_lintegral_ofReal_integrable (hN : IsLaplacePRM N P μ)
    (_hNm : AEMeasurable N P) {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfi : Integrable f μ) :
    ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (f x) ∂N ω ∂P =
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  rcases hN with ⟨hP, hLap⟩
  let X : Ω → ℝ≥0∞ := fun ω => ∫⁻ x, ENNReal.ofReal (f x) ∂N ω
  let c : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)
  let g : ℕ → α → ℝ := fun n x => f x / c n
  let F : ℕ → Ω → ℝ := fun n ω => Real.exp (-∫ x, g n x ∂N ω)
  let Y : ℕ → Ω → ℝ := fun n ω => c n * (1 - F n ω)
  let V : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (Y n ω)
  have hI : ∀ᵐ ω ∂P, Integrable f (N ω) := (hLap f hf hf0 hfi).1
  have hOne : Integrable (fun _ : Ω => (1 : ℝ)) P :=
    @integrable_bounded_probability_aux Ω _ P hP (fun _ => 1) measurable_const
      (Filter.Eventually.of_forall fun _ => by simp)
  have htest : ∀ n, Integrable (g n) μ := by
    intro n
    dsimp [g]
    exact hfi.div_const (c n)
  have hFmeas : ∀ n, AEMeasurable (F n) P := by
    intro n
    exact (hLap (g n) (hf.div_const _) (fun x => div_nonneg (hf0 x) (by positivity))
      (htest n)).2.1
  have hFleOne : ∀ n ω, 0 ≤ F n ω ∧ F n ω ≤ 1 := by
    intro n ω
    have hnonneg : 0 ≤ ∫ x, g n x ∂N ω := integral_nonneg fun x =>
      div_nonneg (hf0 x) (by positivity)
    constructor
    · exact Real.exp_nonneg _
    · exact Real.exp_le_one_iff.mpr (by linarith)
  have hYmeas : ∀ n, AEMeasurable (Y n) P := by
    intro n
    have hψ : Measurable (fun x : ℝ => c n * (1 - x)) := by fun_prop
    exact (hψ.comp_aemeasurable (hFmeas n)).congr (Filter.Eventually.of_forall fun ω => rfl)
  have hYnonneg : ∀ n ω, 0 ≤ Y n ω := by
    intro n ω
    dsimp [Y]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hFleOne n ω).2)
  have hYle : ∀ n ω, Y n ω ≤ c n := by
    intro n ω
    calc
      Y n ω = c n * (1 - F n ω) := rfl
      _ ≤ c n * 1 := mul_le_mul_of_nonneg_left
        (sub_le_self 1 (hFleOne n ω).1) (by positivity)
      _ = c n := by ring
  have hYint : ∀ n, Integrable (Y n) P := by
    intro n
    apply (MemLp.of_bound (hYmeas n).aestronglyMeasurable (c n) ?_).integrable le_rfl
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hYnonneg n ω)]
    exact hYle n ω
  have hYformula : ∀ n, ∫ ω, Y n ω ∂P =
      c n * (1 - Real.exp (-∫ x, 1 - Real.exp (-g n x) ∂μ)) := by
    intro n
    have htestLap := hLap (g n) (hf.div_const _) (fun x => div_nonneg (hf0 x) (by positivity))
      (htest n)
    have hFint : Integrable (F n) P := by
      apply (MemLp.of_bound (hFmeas n).aestronglyMeasurable 1 ?_).integrable le_rfl
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hFleOne n ω).1]
      exact (hFleOne n ω).2
    calc
      _ = c n * ∫ ω, 1 - F n ω ∂P := by
        dsimp [Y]
        rw [integral_const_mul]
      _ = c n * (1 - ∫ ω, F n ω ∂P) := by
        rw [integral_sub hOne hFint]
        simp
      _ = _ := by rw [htestLap.2.2]
  have hSource : Tendsto (fun n : ℕ => c n *
      ∫ x, 1 - Real.exp (-g n x) ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    convert tendsto_integral_nat_mul_laplace_defect hf hf0 hfi using 1
    funext n
    rw [integral_const_mul]
  have hSource0 : ∀ n, 0 ≤ c n * ∫ x, 1 - Real.exp (-g n x) ∂μ := by
    intro n
    apply mul_nonneg (by positivity)
    apply integral_nonneg
    intro x
    have hg0 : 0 ≤ g n x := div_nonneg (hf0 x) (by positivity)
    have he : Real.exp (-g n x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact sub_nonneg.mpr he
  have hYlimit : Tendsto (fun n => ∫ ω, Y n ω ∂P) atTop (𝓝 (∫ x, f x ∂μ)) := by
    have hExp := tendsto_nat_mul_one_sub_exp_neg_div_of_tendsto hSource hSource0
    have hEq : (fun n => ∫ ω, Y n ω ∂P) = fun n => c n *
        (1 - Real.exp (-(c n * ∫ x, 1 - Real.exp (-g n x) ∂μ) / c n)) := by
      funext n
      rw [hYformula n]
      have hc : c n ≠ 0 := by dsimp [c]; positivity
      congr 2
      field_simp [hc]
    rw [hEq]
    simpa only [c, g, neg_div] using hExp
  have hVmeas : ∀ n, AEMeasurable (V n) P := by
    intro n
    exact (ENNReal.measurable_ofReal.comp_aemeasurable (hYmeas n)).congr
      (Filter.Eventually.of_forall fun ω => rfl)
  have hVintegral : ∀ n, ∫⁻ ω, V n ω ∂P = ENNReal.ofReal (∫ ω, Y n ω ∂P) := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hYint n)
      (Filter.Eventually.of_forall (hYnonneg n))]
  have hVlimit : Tendsto (fun n => ∫⁻ ω, V n ω ∂P) atTop
      (𝓝 (ENNReal.ofReal (∫ x, f x ∂μ))) := by
    have hcoerce := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hYlimit
    rw [show (fun n => ∫⁻ ω, V n ω ∂P) =
      (fun n => ENNReal.ofReal (∫ ω, Y n ω ∂P)) from funext hVintegral]
    exact hcoerce
  have hpoint : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 (X ω)) := by
    filter_upwards [hI] with ω hω
    have hXeq : X ω = ENNReal.ofReal (∫ x, f x ∂N ω) :=
      (ofReal_integral_eq_lintegral_ofReal hω (Filter.Eventually.of_forall hf0)).symm
    have hR0 : 0 ≤ ∫ x, f x ∂N ω := integral_nonneg fun x => hf0 x
    have hYeq (n : ℕ) : Y n ω = c n *
        (1 - Real.exp (-(∫ x, f x ∂N ω) / c n)) := by
      dsimp [Y, F, g]
      congr 2
      rw [integral_div]
      ring_nf
    have hscalar := tendsto_nat_mul_one_sub_exp_neg_div (∫ x, f x ∂N ω)
    have hReal : Tendsto (fun n => Y n ω) atTop (𝓝 (∫ x, f x ∂N ω)) := by
      convert hscalar using 1
      funext n
      exact hYeq n
    have hcoerce := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hReal
    change Tendsto (fun n => ENNReal.ofReal (Y n ω)) atTop (𝓝 (X ω))
    rw [hXeq]
    exact hcoerce
  have hFatou : ∫⁻ ω, Filter.liminf (fun n => V n ω) atTop ∂P ≤
      Filter.liminf (fun n => ∫⁻ ω, V n ω ∂P) atTop := by
    exact lintegral_liminf_le' (u := atTop) (f := fun n ω => V n ω) hVmeas
  have hliminfEq : (fun ω => Filter.liminf (fun n => V n ω) atTop) =ᵐ[P] X := by
    filter_upwards [hpoint] with ω hω
    exact hω.liminf_eq
  have hupper : ∫⁻ ω, X ω ∂P ≤ ENNReal.ofReal (∫ x, f x ∂μ) := by
    calc
      _ = ∫⁻ ω, Filter.liminf (fun n => V n ω) atTop ∂P :=
        lintegral_congr_ae hliminfEq.symm
      _ ≤ Filter.liminf (fun n => ∫⁻ ω, V n ω ∂P) atTop := hFatou
      _ = ENNReal.ofReal (∫ x, f x ∂μ) := hVlimit.liminf_eq
  have hVleX : ∀ n, ∀ᵐ ω ∂P, V n ω ≤ X ω := by
    intro n
    filter_upwards [hI] with ω hω
    have hR0 : 0 ≤ ∫ x, f x ∂N ω := integral_nonneg fun x => hf0 x
    have hXeq : X ω = ENNReal.ofReal (∫ x, f x ∂N ω) :=
      (ofReal_integral_eq_lintegral_ofReal hω (Filter.Eventually.of_forall hf0)).symm
    have hscale : ∫ x, g n x ∂N ω = (∫ x, f x ∂N ω) / c n := by
      dsimp [g]
      rw [integral_div]
    rw [hXeq]
    dsimp [V, Y, F]
    rw [hscale]
    apply ENNReal.ofReal_le_ofReal
    have hc : 0 < c n := by dsimp [c]; positivity
    have hq : 0 ≤ (∫ x, f x ∂N ω) / c n := div_nonneg hR0 hc.le
    have hExp : 1 - Real.exp (-((∫ x, f x ∂N ω) / c n)) ≤
        (∫ x, f x ∂N ω) / c n := by
      have h := Real.add_one_le_exp (-((∫ x, f x ∂N ω) / c n))
      linarith
    calc
      c n * (1 - Real.exp (-((∫ x, f x ∂N ω) / c n))) ≤
          c n * ((∫ x, f x ∂N ω) / c n) := mul_le_mul_of_nonneg_left hExp hc.le
      _ = ∫ x, f x ∂N ω := by field_simp
  have hlower : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ ω, X ω ∂P := by
    apply le_of_tendsto_of_tendsto' hVlimit (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => ∫⁻ ω, X ω ∂P) atTop (𝓝 (∫⁻ ω, X ω ∂P)))
    intro n
    exact lintegral_mono_ae (hVleX n)
  have hSourceLin : ENNReal.ofReal (∫ x, f x ∂μ) =
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hf0)
  change ∫⁻ ω, X ω ∂P = ∫⁻ x, ENNReal.ofReal (f x) ∂μ
  rw [← hSourceLin]
  exact le_antisymm hupper hlower

/-- Expected mass on every measurable set of finite intensity. -/
theorem IsLaplacePRM.integral_measure_apply_of_lt_top (hN : IsLaplacePRM N P μ)
    (hNm : AEMeasurable N P) {B : Set α} (hB : MeasurableSet B) (hμB : μ B < ∞) :
    ∫⁻ ω, N ω B ∂P = μ B := by
  have hfi : Integrable (B.indicator fun _ : α => (1 : ℝ)) μ := by
    rw [integrable_indicator_iff hB, integrableOn_const_iff]
    exact Or.inr hμB
  have hmain := IsLaplacePRM.lintegral_lintegral_ofReal_integrable hN hNm
    ((measurable_const.indicator hB)) (fun x => by by_cases hx : x ∈ B <;> simp [hx]) hfi
  have hfun : (fun x => ENNReal.ofReal (B.indicator (fun _ : α => (1 : ℝ)) x)) =
      B.indicator (fun _ : α => (1 : ℝ≥0∞)) := by
    funext x
    by_cases hx : x ∈ B <;> simp [Set.indicator, hx]
  rw [hfun] at hmain
  change ∫⁻ ω, ∫⁻ x, B.indicator (fun _ : α => (1 : ℝ≥0∞)) x ∂N ω ∂P =
    ∫⁻ x, B.indicator (fun _ : α => (1 : ℝ≥0∞)) x ∂μ at hmain
  have hInner : (fun ω => ∫⁻ x, B.indicator (fun _ : α => (1 : ℝ≥0∞)) x ∂N ω) =
      fun ω => N ω B := funext fun ω => lintegral_indicator_one hB
  rw [hInner] at hmain
  rw [show (∫⁻ x, B.indicator (fun _ : α => (1 : ℝ≥0∞)) x ∂μ) = μ B from
    lintegral_indicator_one hB] at hmain
  exact hmain

/-- The mean measure of a Laplace Poisson random measure agrees with its intensity on all
measurable sets. -/
theorem IsLaplacePRM.integral_measure_apply (hN : IsLaplacePRM N P μ)
    (hNm : AEMeasurable N P) {B : Set α} (hB : MeasurableSet B) :
    ∫⁻ ω, N ω B ∂P = μ B := by
  let C : ℕ → Set α := fun n => B ∩ spanningSets μ n
  have hCmeas : ∀ n, MeasurableSet (C n) := by
    intro n
    exact hB.inter (measurableSet_spanningSets μ n)
  have hCfinite : ∀ n, μ (C n) < ∞ := by
    intro n
    have hsubset : C n ⊆ spanningSets μ n := fun _ hx => hx.2
    exact (measure_mono hsubset).trans_lt (measure_spanningSets_lt_top μ n)
  have hCmono : Monotone C := by
    intro n m hnm x hx
    exact ⟨hx.1, spanningSets_mono hnm hx.2⟩
  have hCunion : (⋃ n, C n) = B := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hx⟩
      exact hx.1
    · intro hxB
      have hxcover : ∃ n, x ∈ spanningSets μ n := by
        have : x ∈ Set.univ := Set.mem_univ x
        rw [← iUnion_spanningSets μ] at this
        exact Set.mem_iUnion.mp this
      obtain ⟨n, hxn⟩ := hxcover
      exact ⟨n, ⟨hxB, hxn⟩⟩
  have hpoint : ∀ ω, (⨆ n, N ω (C n)) = N ω B := by
    intro ω
    rw [← hCmono.measure_iUnion (μ := N ω)]
    rw [hCunion]
  have hGmeas : ∀ n, AEMeasurable (fun ω => N ω (C n)) P := by
    intro n
    exact (Measure.measurable_coe (hCmeas n)).comp_aemeasurable hNm
  have hGmono : ∀ ω, Monotone (fun n => N ω (C n)) := by
    intro ω n m hnm
    exact measure_mono (hCmono hnm)
  calc
    _ = ∫⁻ ω, ⨆ n, N ω (C n) ∂P := by
      apply lintegral_congr_ae
      exact Filter.Eventually.of_forall fun ω => (hpoint ω).symm
    _ = ⨆ n, ∫⁻ ω, N ω (C n) ∂P :=
      lintegral_iSup' hGmeas (Filter.Eventually.of_forall hGmono)
    _ = ⨆ n, μ (C n) := by
      congr 1
      funext n
      exact IsLaplacePRM.integral_measure_apply_of_lt_top hN hNm (hCmeas n) (hCfinite n)
    _ = μ B := by
      rw [← hCmono.measure_iUnion (μ := μ), hCunion]

/-- Tonelli for the intensity measure of a Poisson random measure. -/
theorem IsLaplacePRM.lintegral_lintegral (hN : IsLaplacePRM N P μ)
    (hNm : AEMeasurable N P)
    (f : α → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f x ∂N ω ∂P = ∫⁻ x, f x ∂μ := by
  let law : Measure (Measure α) := P.map N
  have hmean : law.join = μ := by
    ext B hB
    rw [Measure.join_apply hB]
    rw [lintegral_map' (Measure.measurable_coe hB).aemeasurable hNm]
    exact IsLaplacePRM.integral_measure_apply hN hNm hB
  have hmeas : Measurable (fun ν : Measure α => ∫⁻ x, f x ∂ν) :=
    Measure.measurable_lintegral hf
  calc
    _ = ∫⁻ ν, ∫⁻ x, f x ∂ν ∂law :=
      (lintegral_map' hmeas.aemeasurable hNm).symm
    _ = ∫⁻ x, f x ∂law.join := (Measure.lintegral_join (hmean ▸ hf.aemeasurable)).symm
    _ = ∫⁻ x, f x ∂μ := by rw [hmean]

theorem IsLaplacePRM.of_map_eq (hN : IsLaplacePRM N P μ) (hNm : AEMeasurable N P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {N' : Ω' → Measure α}
    (hN'm : AEMeasurable N' P') (hlaw : P'.map N' = P.map N) :
    IsLaplacePRM N' P' μ := by
  rcases hN with ⟨hP, hLap⟩
  have hLaw : HasLaw N (P.map N) P := ⟨hNm, rfl⟩
  have hLaw' : HasLaw N' (P.map N) P' := ⟨hN'm, hlaw⟩
  have hMapP : IsProbabilityMeasure (P.map N) :=
    hLaw.isProbabilityMeasure_iff.mp hP
  have hP' : IsProbabilityMeasure P' := hLaw'.isProbabilityMeasure_iff.mpr hMapP
  refine ⟨hP', ?_⟩
  intro f hf hf0 hfi
  rcases hLap f hf hf0 hfi with ⟨hI, hA, hE⟩
  let L : Measure α → ℝ≥0∞ := fun ν => ∫⁻ x, ENNReal.ofReal (f x) ∂ν
  let F : Measure α → ℝ := fun ν => Real.exp (-(L ν).toReal)
  have hLm : Measurable L := Measure.measurable_lintegral
    (ENNReal.measurable_ofReal.comp hf)
  have hLpSet : MeasurableSet {ν : Measure α | L ν ≠ ∞} := by
    change MeasurableSet (L ⁻¹' {∞}ᶜ)
    exact hLm (MeasurableSet.compl (measurableSet_singleton ∞))
  have hLp : Measurable (fun ν => L ν ≠ ∞) := measurableSet_setOfPred.mp hLpSet
  have hLfinite : ∀ᵐ ω ∂P, L (N ω) ≠ ∞ := by
    filter_upwards [hI] with ω hω
    have hlt := (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf0)).mp hω.2
    exact ne_of_lt hlt
  have hLmap : ∀ᵐ ν ∂P.map N, L ν ≠ ∞ := (hLaw.ae_iff hLp).1 hLfinite
  have hLtarget : ∀ᵐ ω ∂P', L (N' ω) ≠ ∞ := (hLaw'.ae_iff hLp).2 hLmap
  have hItarget : ∀ᵐ ω ∂P', Integrable f (N' ω) := by
    filter_upwards [hLtarget] with ω hω
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf0)).2
    exact lt_top_iff_ne_top.mpr hω
  have hFmeas : Measurable F := by
    dsimp [F, L]
    exact Real.continuous_exp.measurable.comp (measurable_neg.comp
      (ENNReal.measurable_toReal.comp
        (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf))))
  have hEqTarget : (fun ω => Real.exp (-∫ x, f x ∂N' ω)) =ᵐ[P']
      fun ω => F (N' ω) := by
    filter_upwards [hItarget] with ω hω
    dsimp [F, L]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hω.1]
  have hEqSource : (fun ω => Real.exp (-∫ x, f x ∂N ω)) =ᵐ[P]
      fun ω => F (N ω) := by
    filter_upwards [hI] with ω hω
    dsimp [F, L]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hω.1]
  have hAtarget : AEMeasurable (fun ω => Real.exp (-∫ x, f x ∂N' ω)) P' :=
    (hFmeas.comp_aemeasurable hN'm).congr hEqTarget.symm
  have hE' : ∫ ω, Real.exp (-∫ x, f x ∂N' ω) ∂P' =
      Real.exp (-∫ x, 1 - Real.exp (-f x) ∂μ) := by
    calc
      _ = ∫ ω, F (N' ω) ∂P' := integral_congr_ae hEqTarget
      _ = ∫ ν, F ν ∂P'.map N' :=
        (integral_map hN'm hFmeas.aestronglyMeasurable).symm
      _ = ∫ ν, F ν ∂P.map N := by rw [hlaw]
      _ = ∫ ω, F (N ω) ∂P := integral_map hNm hFmeas.aestronglyMeasurable
      _ = ∫ ω, Real.exp (-∫ x, f x ∂N ω) ∂P := integral_congr_ae hEqSource.symm
      _ = _ := hE
  exact ⟨hItarget, hAtarget, hE'⟩

theorem IsLaplacePRM.laplace_of_integrable (hN : IsLaplacePRM N P μ)
    (f : α → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfi : Integrable (fun x => 1 - Real.exp (-f x)) μ) :
    (∀ᵐ ω ∂P, ∫⁻ x, ENNReal.ofReal (f x) ∂N ω ≠ ⊤) ∧
    ∫ ω, Real.exp (-(∫⁻ x, ENNReal.ofReal (f x) ∂N ω).toReal) ∂P =
      Real.exp (-∫ x, 1 - Real.exp (-f x) ∂μ) := by
  have hfinite := ae_lintegral_ne_top_of_integrable_laplace_defect hN hf hf0 hfi
  refine ⟨hfinite, ?_⟩
  calc
    _ = ∫ ω, (if ∫⁻ x, ENNReal.ofReal (f x) ∂N ω = ∞ then 0
        else Real.exp (-((∫⁻ x, ENNReal.ofReal (f x) ∂N ω).toReal))) ∂P := by
      apply integral_congr_ae
      filter_upwards [hfinite] with ω hω
      simp [hω]
    _ = Real.exp (-∫ x, 1 - Real.exp (-f x) ∂μ) :=
      IsLaplacePRM.laplace_of_integrable_extended hN hf hf0 hfi

/-- The Laplace transform of the count on a finite-intensity set. -/
theorem IsLaplacePRM.integral_exp_neg_measure_apply (hN : IsLaplacePRM N P μ)
    {B : Set α} (hB : MeasurableSet B) (hμB : μ B < ∞)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Real.exp (-t * (N ω B).toReal) ∂P =
      Real.exp (-(μ.real B) * (1 - Real.exp (-t))) := by
  let g : α → ℝ := B.indicator (fun _ => t)
  have hgm : Measurable g := measurable_const.indicator hB
  have hg0 : ∀ x, 0 ≤ g x := by
    intro x
    by_cases hx : x ∈ B <;> simp [g, hx, ht]
  have hgi : Integrable g μ := by
    rw [integrable_indicator_iff hB, integrableOn_const_iff]
    exact Or.inr hμB
  rcases hN with ⟨_, hLap⟩
  rcases hLap g hgm hg0 hgi with ⟨hI, hA, hE⟩
  have hInt : ∀ ω, ∫ x, g x ∂N ω = t * (N ω).real B := by
    intro ω
    calc
      _ = ∫ x, B.indicator (fun _ => t) x ∂N ω := rfl
      _ = (N ω).real B • t := integral_indicator_const t hB
      _ = t * (N ω).real B := by simp [smul_eq_mul, mul_comm]
  have hDef : (fun x => 1 - Real.exp (-g x)) =
      B.indicator (fun _ => 1 - Real.exp (-t)) := by
    funext x
    by_cases hx : x ∈ B <;> simp [g, hx]
  calc
    _ = ∫ ω, Real.exp (-∫ x, g x ∂N ω) ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      rw [hInt ω, Measure.real_def]
      ring_nf
    _ = Real.exp (-∫ x, 1 - Real.exp (-g x) ∂μ) := hE
    _ = _ := by rw [hDef, integral_indicator_const _ hB]; simp [smul_eq_mul]

/-- The matching exponential moments of the Poisson count distribution. -/
theorem integral_exp_neg_poissonMeasure (r : ℝ≥0) (k : ℕ) :
    ∫ n, Real.exp (-(k : ℝ) * (n : ℝ)) ∂poissonMeasure r =
      Real.exp (-(r : ℝ) * (1 - Real.exp (-(k : ℝ)))) := by
  have hsum := (NormedSpace.expSeries_div_hasSum_exp
    ((r : ℝ) * Real.exp (-(k : ℝ)))).mul_left (Real.exp (-(r : ℝ)))
  have hsum' : HasSum
      (fun n : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n) *
        Real.exp (-((k : ℝ) * (n : ℝ))))
      (Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * Real.exp (-(k : ℝ)))) := by
    convert hsum using 1
    · funext n
      simp only [mul_pow, ← Real.exp_natCast_mul]
      ring
    · simp [← Real.exp_eq_exp_ℝ]
  calc
    _ = ∑' n : ℕ, Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n) *
        Real.exp (-((k : ℝ) * (n : ℝ))) := by
      rw [integral_poissonMeasure r]
      simp only [smul_eq_mul]
      apply tsum_congr
      intro n
      congr 2
      ring
    _ = Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * Real.exp (-(k : ℝ))) := by
      calc
        _ = ∑' n : ℕ, Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n) *
            Real.exp (-((k : ℝ) * (n : ℝ))) := by
          apply tsum_congr
          intro n
          congr 2
        _ = _ := hsum'.tsum_eq
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- Moments of the exponential transform of a finite PRM count. -/
theorem IsLaplacePRM.integral_pow_exp_neg_measure_apply (hN : IsLaplacePRM N P μ)
    {B : Set α} (hB : MeasurableSet B) (hμB : μ B < ∞)
    (k : ℕ) :
    ∫ ω, (Real.exp (-(N ω B).toReal)) ^ k ∂P =
      Real.exp (-(μ.real B) * (1 - Real.exp (-(k : ℝ)))) := by
  calc
    _ = ∫ ω, Real.exp (-((k : ℝ) * (N ω B).toReal)) ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    _ = _ := by
      simpa only [neg_mul] using
        IsLaplacePRM.integral_exp_neg_measure_apply hN hB hμB (Nat.cast_nonneg k)

end LISPowerLaw.Proofs.PoissonRM

end
