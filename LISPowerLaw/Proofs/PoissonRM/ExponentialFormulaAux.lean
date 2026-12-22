module

public import LISPowerLaw.Proofs.PoissonRM.RestrictionSigma
public import LISPowerLaw.Proofs.PoissonRM.CountLaw

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {N : Ω → Measure α} {P : Measure Ω} {μ : Measure α} [SigmaFinite μ]

omit [SigmaFinite μ] in
/-- Monotone convergence for real integrals, expressed through the ENNReal monotone convergence
theorem. -/
theorem tendsto_integral_of_nonneg_monotone {F : ℕ → α → ℝ} {f : α → ℝ}
    (hFm : ∀ n, Measurable (F n))
    (hF0 : ∀ n x, 0 ≤ F n x) (hf0 : ∀ x, 0 ≤ f x)
    (hmono : ∀ x, Monotone (fun n => F n x))
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hFi : ∀ n, Integrable (F n) μ) (hfi : Integrable f μ) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hpoint (x : α) : (⨆ n, ENNReal.ofReal (F n x)) = ENNReal.ofReal (f x) := by
    apply tendsto_nhds_unique
      (tendsto_atTop_iSup fun n m hnm => ENNReal.ofReal_le_ofReal (hmono x hnm))
    exact ENNReal.tendsto_ofReal (hlim x)
  have hlin : ∫⁻ x, ENNReal.ofReal (f x) ∂μ =
      ⨆ n, ∫⁻ x, ENNReal.ofReal (F n x) ∂μ := by
    calc
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ =
          ∫⁻ x, ⨆ n, ENNReal.ofReal (F n x) ∂μ := by
            congr 1
            funext x
            exact (hpoint x).symm
      _ = ⨆ n, ∫⁻ x, ENNReal.ofReal (F n x) ∂μ := by
        apply lintegral_iSup'
        · intro n
          exact (ENNReal.measurable_ofReal.comp (hFm n)).aemeasurable
        · filter_upwards with x
          intro n m hnm
          exact ENNReal.ofReal_le_ofReal (hmono x hnm)
  have hlinTendsto : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (F n x) ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂μ)) := by
    rw [hlin]
    exact tendsto_atTop_iSup fun n m hnm => by
      apply lintegral_mono
      intro x
      exact ENNReal.ofReal_le_ofReal (hmono x hnm)
  have hFof (n : ℕ) : ENNReal.ofReal (∫ x, F n x ∂μ) =
      ∫⁻ x, ENNReal.ofReal (F n x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (hFi n) (Eventually.of_forall (hF0 n))
  have hfof : ENNReal.ofReal (∫ x, f x ∂μ) =
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hf0)
  have hreal : Tendsto (fun n => ENNReal.ofReal (∫ x, F n x ∂μ)) atTop
      (𝓝 (ENNReal.ofReal (∫ x, f x ∂μ))) := by
    simpa only [hFof, hfof] using hlinTendsto
  have hlimit_nonneg : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf0
  have hreal' := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp hreal
  have hval (n : ℕ) : ENNReal.toReal (ENNReal.ofReal (∫ x, F n x ∂μ)) =
      ∫ x, F n x ∂μ := ENNReal.toReal_ofReal (integral_nonneg (hF0 n))
  have hseq : (fun n => ENNReal.toReal (ENNReal.ofReal (∫ x, F n x ∂μ))) =
      fun n => ∫ x, F n x ∂μ := funext hval
  have hlimit_val : ENNReal.toReal (ENNReal.ofReal (∫ x, f x ∂μ)) =
      ∫ x, f x ∂μ := ENNReal.toReal_ofReal hlimit_nonneg
  change Tendsto (fun n => ENNReal.toReal (ENNReal.ofReal (∫ x, F n x ∂μ))) atTop
    (𝓝 (ENNReal.toReal (ENNReal.ofReal (∫ x, f x ∂μ)))) at hreal'
  rw [hseq, hlimit_val] at hreal'
  exact hreal'

omit [SigmaFinite μ] in
/-- A finite-range function with finite-measure support is integrable. -/
theorem integrable_simpleFunc_of_support_lt_top (q : SimpleFunc α ℝ)
    (hsupp : μ (Function.support q) < ∞) : Integrable q μ := by
  have hnormFinite : (Set.range fun x => ‖q x‖).Finite := by
    have hrange : Set.range (fun x => ‖q x‖) =
        (fun y : ℝ => ‖y‖) '' Set.range q := by
      ext z
      simp
    rw [hrange]
    exact q.finite_range.image (fun y : ℝ => ‖y‖)
  obtain ⟨C, hC⟩ := hnormFinite.bddAbove
  have hbound : ∀ x, ‖q x‖ ≤ max C 0 := by
    intro x
    exact (hC ⟨x, rfl⟩).trans (le_max_left _ _)
  have hOn : IntegrableOn q (Function.support q) μ :=
    Measure.integrableOn_of_bounded (ne_of_lt hsupp)
      q.measurable.aestronglyMeasurable (M := max C 0)
      (Eventually.of_forall hbound)
  have hEq : (fun x => q x) = (Function.support q).indicator q := by
    funext x
    by_cases hx : q x = 0 <;> simp [Function.support, Set.indicator, hx]
  change Integrable (fun x => q x) μ
  rw [hEq, integrable_indicator_iff q.measurableSet_support]
  exact hOn

omit [SigmaFinite μ] in
/-- A nonnegative function is integrable whenever its exponential defect is integrable. -/
theorem integrable_of_nonneg_exp_sub_one {f : α → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x)
    (hfi : Integrable (fun x => Real.exp (f x) - 1) μ) : Integrable f μ := by
  refine hfi.mono' hf.aestronglyMeasurable ?_
  filter_upwards with x
  have hbound : f x ≤ Real.exp (f x) - 1 := by
    have h := Real.add_one_le_exp (f x)
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
  exact hbound
omit [SigmaFinite μ] in
/-- The exponential defect splits into integrable positive and negative contributions on the sign
regions of the exponent. -/
theorem integrable_exp_posPart_and_negPart_defects {f : α → ℝ} (hf : Measurable f)
    (hfi : Integrable (fun x => Real.exp (f x) - 1) μ) :
    Integrable (fun x => Real.exp (max (f x) 0) - 1) μ ∧
      Integrable (fun x => 1 - Real.exp (-max (-f x) 0)) μ := by
  let A : Set α := {x | 0 < f x}
  let B : Set α := {x | f x < 0}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hf
  have hB : MeasurableSet B := measurableSet_lt hf measurable_const
  have hEqA : (fun x => Real.exp (max (f x) 0) - 1) =
      A.indicator (fun x => Real.exp (f x) - 1) := by
    funext x
    by_cases hx : 0 < f x
    · simp [A, Set.indicator, hx, max_eq_left (le_of_lt hx)]
    · have hxle : f x ≤ 0 := le_of_not_gt hx
      simp [A, Set.indicator, hx, max_eq_right hxle]
  have hNeg : Integrable (fun x => 1 - Real.exp (f x)) μ := by
    have hEq : (fun x => 1 - Real.exp (f x)) =
        fun x => -(Real.exp (f x) - 1) := by
      funext x
      ring
    rw [hEq]
    exact hfi.neg
  have hEqB : (fun x => 1 - Real.exp (-max (-f x) 0)) =
      B.indicator (fun x => 1 - Real.exp (f x)) := by
    funext x
    by_cases hx : f x < 0
    · simp [B, Set.indicator, hx, max_eq_left (by linarith : 0 ≤ -f x)]
    · have hxge : 0 ≤ f x := le_of_not_gt hx
      simp [B, Set.indicator, hx, max_eq_right (by linarith : -f x ≤ 0)]
  exact ⟨hEqA ▸ hfi.indicator hA, hEqB ▸ hNeg.indicator hB⟩
/-- A nonpositive integrand with integrable exponential defect is integrable against the random
measure almost surely. -/
theorem IsLaplacePRM.ae_integrable_nonpos_exp_sub_one
    (hN : IsLaplacePRM N P μ) {f : α → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, f x ≤ 0)
    (hfi : Integrable (fun x => Real.exp (f x) - 1) μ) :
    ∀ᵐ ω ∂P, Integrable f (N ω) := by
  have hdef : Integrable (fun x => 1 - Real.exp (-(-f x))) μ := by
    have heq : (fun x => 1 - Real.exp (-(-f x))) =
        fun x => -(Real.exp (f x) - 1) := by
      funext x
      ring
    rw [heq]
    exact hfi.neg
  have hfinite := IsLaplacePRM.laplace_of_integrable hN (fun x => -f x)
    hf.neg (fun x => neg_nonneg.mpr (hf0 x)) hdef |>.1
  filter_upwards [hfinite] with ω hω
  have hneg : Integrable (fun x => -f x) (N ω) := by
    refine ⟨hf.neg.aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun x => neg_nonneg.mpr (hf0 x))).2
    exact lt_top_iff_ne_top.mpr hω
  simpa using hneg.neg

/-- The exponential formula for a nonpositive integrand follows directly from the Laplace
functional. -/
theorem IsLaplacePRM.exponential_formula_nonpos
    (hN : IsLaplacePRM N P μ) {f : α → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, f x ≤ 0)
    (hfi : Integrable (fun x => Real.exp (f x) - 1) μ) :
    (∀ᵐ ω ∂P, Integrable f (N ω)) ∧
      Integrable (fun ω => Real.exp (∫ x, f x ∂N ω)) P ∧
      ∫ ω, Real.exp (∫ x, f x ∂N ω) ∂P =
        Real.exp (∫ x, Real.exp (f x) - 1 ∂μ) := by
  have hsample := IsLaplacePRM.ae_integrable_nonpos_exp_sub_one hN hf hf0 hfi
  have hdef : Integrable (fun x => 1 - Real.exp (-(-f x))) μ := by
    have heq : (fun x => 1 - Real.exp (-(-f x))) =
        fun x => -(Real.exp (f x) - 1) := by
      funext x
      ring
    rw [heq]
    exact hfi.neg
  have hLap := IsLaplacePRM.laplace_of_integrable hN (fun x => -f x) hf.neg
    (fun x => neg_nonneg.mpr (hf0 x)) hdef
  have hfinite := hLap.1
  have hE := hLap.2
  have hA0 := IsLaplacePRM.aemeasurable_laplaceIntegral hN hf.neg
    (fun x => neg_nonneg.mpr (hf0 x)) hdef
  have hNegSample : ∀ᵐ ω ∂P, Integrable (fun x => -f x) (N ω) := by
    filter_upwards [hfinite] with ω hω
    refine ⟨hf.neg.aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun x => neg_nonneg.mpr (hf0 x))).2
    exact lt_top_iff_ne_top.mpr hω
  have hG : (fun ω => if ∫⁻ x, ENNReal.ofReal (-f x) ∂N ω = ∞ then 0
      else Real.exp (-((∫⁻ x, ENNReal.ofReal (-f x) ∂N ω).toReal))) =ᵐ[P]
      fun ω => Real.exp (-∫ x, -f x ∂N ω) := by
    filter_upwards [hNegSample, hfinite] with ω hω hωfinite
    have hEq := integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => neg_nonneg.mpr (hf0 x)) hω.aestronglyMeasurable
    simp [hωfinite, hEq]
  have hA : AEMeasurable (fun ω => Real.exp (-∫ x, -f x ∂N ω)) P :=
    hA0.congr hG
  have hExpEq : (fun ω => Real.exp (∫ x, f x ∂N ω)) =ᵐ[P]
      fun ω => Real.exp (-∫ x, -f x ∂N ω) := by
    filter_upwards [hsample] with ω hω
    rw [integral_neg]
    congr 1
    ring
  have hExpMeas : AEMeasurable
      (fun ω => Real.exp (∫ x, f x ∂N ω)) P := hA.congr hExpEq.symm
  have hExpInt : Integrable (fun ω => Real.exp (∫ x, f x ∂N ω)) P := by
    have hPfinite : IsFiniteMeasure P :=
      ⟨by rw [hN.1.measure_univ]; exact ENNReal.one_lt_top⟩
    have hConst : Integrable (fun _ : Ω => (1 : ℝ)) P :=
      (integrable_const_iff_isFiniteMeasure (by norm_num : (1 : ℝ) ≠ 0)).2 hPfinite
    refine Integrable.mono hConst hExpMeas.aestronglyMeasurable ?_
    filter_upwards [hsample] with ω hω
    have hnonpos : ∫ x, f x ∂N ω ≤ 0 :=
      integral_nonpos hf0
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    exact Real.exp_le_one_iff.mpr hnonpos
  refine ⟨hsample, hExpInt, ?_⟩
  have hGToReal : (fun ω => if ∫⁻ x, ENNReal.ofReal (-f x) ∂N ω = ∞ then 0
      else Real.exp (-((∫⁻ x, ENNReal.ofReal (-f x) ∂N ω).toReal))) =ᵐ[P]
      fun ω => Real.exp (-((∫⁻ x, ENNReal.ofReal (-f x) ∂N ω).toReal)) := by
    filter_upwards [hfinite] with ω hω
    simp [hω]
  calc
    ∫ ω, Real.exp (∫ x, f x ∂N ω) ∂P =
        ∫ ω, Real.exp (-∫ x, -f x ∂N ω) ∂P := integral_congr_ae hExpEq
    _ = ∫ ω, Real.exp (-((∫⁻ x, ENNReal.ofReal (-f x) ∂N ω).toReal)) ∂P := by
      exact (integral_congr_ae hG.symm).trans (integral_congr_ae hGToReal)
    _ = Real.exp (-∫ x, 1 - Real.exp (-(-f x)) ∂μ) := hE
    _ = Real.exp (∫ x, Real.exp (f x) - 1 ∂μ) := by
      congr 1
      have hpoint : (fun x => 1 - Real.exp (-(-f x))) =
          fun x => -(Real.exp (f x) - 1) := by
        funext x
        ring
      rw [hpoint, integral_neg]
      ring

/-- The Laplace functional supplies almost sure integrability of a nonnegative integrand whose
exponential defect has finite intensity integral. -/
theorem IsLaplacePRM.ae_integrable_of_nonneg_exp_sub_one
    (hN : IsLaplacePRM N P μ) {f : α → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x)
    (hfi : Integrable (fun x => Real.exp (f x) - 1) μ) :
    ∀ᵐ ω ∂P, Integrable f (N ω) := by
  have hfi' := integrable_of_nonneg_exp_sub_one hf hf0 hfi
  exact (hN.2 f hf hf0 hfi').1

/-- The exponential moment of a Poisson count, in the form used for indicator integrands. -/
theorem integral_exp_mul_poissonMeasure (r : ℝ≥0) (c : ℝ) :
    ∫ n : ℕ, Real.exp (c * n) ∂poissonMeasure r =
      Real.exp ((r : ℝ) * (Real.exp c - 1)) := by
  rw [integral_poissonMeasure]
  calc
    ∑' n, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / Nat.factorial n) * Real.exp (c * n) =
        Real.exp (-(r : ℝ)) * ∑' n, ((r : ℝ) * Real.exp c) ^ n / Nat.factorial n := by
      rw [← tsum_mul_left]
      congr 1
      congr with n
      rw [mul_pow, ← Real.exp_natCast_mul]
      ring
    _ = Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * Real.exp c) := by
      rw [(NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * Real.exp c)).tsum_eq]
      rw [Real.exp_eq_exp_ℝ]
    _ = Real.exp ((r : ℝ) * (Real.exp c - 1)) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- Exponential moments of the count of a finite-intensity set, transferred from its Poisson law. -/
theorem IsLaplacePRM.integral_exp_count_toReal
    (hN : IsLaplacePRM N P μ) {B : Set α} (hB : MeasurableSet B)
    (hμB : μ B < ∞) (c : ℝ) :
    Integrable (fun ω => Real.exp (c * (N ω B).toReal)) P ∧
      ∫ ω, Real.exp (c * (N ω B).toReal) ∂P =
        Real.exp ((μ B).toReal * (Real.exp c - 1)) := by
  let X : Ω → ℝ≥0∞ := fun ω => N ω B
  let g : ℝ≥0∞ → ℝ := fun x => Real.exp (c * x.toReal)
  have hCount := IsLaplacePRM.hasLaw_count hN hB (ne_of_lt hμB)
  have hCast : ((μ B).toNNReal : ℝ) = (μ B).toReal := by
    exact ENNReal.coe_toNNReal_eq_toReal (μ B)
  have hIntegral : ∫ ω, g (X ω) ∂P =
      Real.exp (((μ B).toReal) * (Real.exp c - 1)) := by
    calc
      ∫ ω, g (X ω) ∂P =
          ∫ x, g x ∂((poissonMeasure (μ B).toNNReal).map fun n : ℕ => (n : ℝ≥0∞)) :=
        by
          simpa [X] using hCount.integral_comp (f := g) (by dsimp [g]; fun_prop)
      _ = ∫ n, Real.exp (c * n) ∂poissonMeasure (μ B).toNNReal := by
        rw [integral_map (by fun_prop) (by dsimp [g]; fun_prop)]
        simp [g]
      _ = Real.exp ((μ B).toReal * (Real.exp c - 1)) := by
        rw [integral_exp_mul_poissonMeasure, hCast]
  have hScaled : ∫ ω, g (X ω) / Real.exp ((μ B).toReal * (Real.exp c - 1)) ∂P = 1 := by
    rw [integral_div _, hIntegral]
    exact div_self (Real.exp_ne_zero _)
  have hIntScaled : Integrable
      (fun ω => g (X ω) / Real.exp ((μ B).toReal * (Real.exp c - 1))) P :=
    integrable_of_integral_eq_one hScaled
  have hIntegrable : Integrable (fun ω => g (X ω)) P := by
    have hEq : (fun ω => g (X ω)) = fun ω =>
        Real.exp ((μ B).toReal * (Real.exp c - 1)) *
          (g (X ω) / Real.exp ((μ B).toReal * (Real.exp c - 1))) := by
      funext ω
      field_simp
    rw [hEq]
    exact hIntScaled.const_mul _
  exact ⟨by simpa [g, X] using hIntegrable, by simpa [g, X] using hIntegral⟩

/-- A count on a finite-intensity set is finite almost surely. -/
theorem IsLaplacePRM.ae_measure_apply_ne_top_of_lt
    (hN : IsLaplacePRM N P μ) {B : Set α} (hB : MeasurableSet B)
    (hμB : μ B < ∞) : ∀ᵐ ω ∂P, N ω B ≠ ∞ := by
  have hCount := IsLaplacePRM.hasLaw_count hN hB (ne_of_lt hμB)
  have hzero : P {ω | N ω B = ∞} = 0 := by
    calc
      P {ω | N ω B = ∞} = (P.map (fun ω => N ω B)) {∞} := by
        rw [Measure.map_apply_of_aemeasurable hCount.aemeasurable
          (measurableSet_singleton (∞ : ℝ≥0∞))]
        rfl
      _ = ((poissonMeasure (μ B).toNNReal).map fun n : ℕ => (n : ℝ≥0∞)) {∞} := by
        rw [hCount.map_eq]
      _ = 0 := by
        rw [Measure.map_apply_of_aemeasurable (by fun_prop)
          (measurableSet_singleton (∞ : ℝ≥0∞))]
        have hpre : (fun n : ℕ => (n : ℝ≥0∞)) ⁻¹' {∞} = ∅ := by
          ext n
          simp
        rw [hpre, measure_empty]
  exact (measure_eq_zero_iff_ae_notMem).mp hzero
/-- The exponential formula factors over a finite disjoint simple family, by independence of its
Poisson counts. -/
theorem IsLaplacePRM.integral_prod_exp_count_toReal
    (hN : IsLaplacePRM N P μ) {m : ℕ} (B : Fin m → Set α)
    (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B))
    (hμB : ∀ i, μ (B i) < ∞) (c : Fin m → ℝ) :
    ∫ ω, ∏ i, Real.exp (c i * (N ω (B i)).toReal) ∂P =
      ∏ i, Real.exp ((μ (B i)).toReal * (Real.exp (c i) - 1)) := by
  let X : Fin m → Ω → ℝ≥0∞ := fun i ω => N ω (B i)
  let G : Fin m → ℝ≥0∞ → ℝ := fun i x => Real.exp (c i * x.toReal)
  have hCounts := IsLaplacePRM.iIndepFun_count_fin hN B hB hdisj hμB
  have hGmeas : ∀ i, Measurable (G i) := by
    intro i
    dsimp [G]
    fun_prop
  have hXmeas : ∀ i, AEMeasurable (X i) P := by
    intro i
    exact (IsLaplacePRM.hasLaw_count hN (hB i) (ne_of_lt (hμB i))).aemeasurable
  have hY : iIndepFun (fun i ω => G i (X i ω)) P :=
    hCounts.comp G hGmeas
  have hYmeas : ∀ i, AEStronglyMeasurable (fun ω => G i (X i ω)) P := by
    intro i
    exact ((hGmeas i).aemeasurable.comp_aemeasurable (hXmeas i)).aestronglyMeasurable
  have hFactor := hY.integral_fun_prod_eq_prod_integral hYmeas
  calc
    ∫ ω, ∏ i, Real.exp (c i * (N ω (B i)).toReal) ∂P =
        ∏ i, ∫ ω, Real.exp (c i * (N ω (B i)).toReal) ∂P := by
          simpa [G, X] using hFactor
    _ = ∏ i, Real.exp ((μ (B i)).toReal * (Real.exp (c i) - 1)) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact (IsLaplacePRM.integral_exp_count_toReal hN (hB i) (hμB i) (c i)).2

/-- Integrals of finite simple functions supported on finite-intensity sets reduce to the
corresponding weighted Poisson counts. -/
theorem IsLaplacePRM.ae_integral_finset_indicator_sum
    (hN : IsLaplacePRM N P μ) {m : ℕ} (B : Fin m → Set α)
    (hB : ∀ i, MeasurableSet (B i)) (hμB : ∀ i, μ (B i) < ∞)
    (c : Fin m → ℝ) :
    ∀ᵐ ω ∂P,
      Integrable (fun x => ∑ i, (B i).indicator (fun _ => c i) x) (N ω) ∧
        ∫ x, ∑ i, (B i).indicator (fun _ => c i) x ∂N ω =
          ∑ i, c i * (N ω (B i)).toReal := by
  have hfinite : ∀ᵐ ω ∂P, ∀ i, N ω (B i) ≠ ∞ := by
    rw [ae_all_iff]
    intro i
    exact IsLaplacePRM.ae_measure_apply_ne_top_of_lt hN (hB i) (hμB i)
  filter_upwards [hfinite] with ω hω
  have hterms : ∀ i ∈ Finset.univ,
      Integrable (fun x => (B i).indicator (fun _ => c i) x) (N ω) := by
    intro i hi
    rw [integrable_indicator_iff (hB i), integrableOn_const_iff]
    by_cases hc : c i = 0
    · simp [hc]
    · exact Or.inr (lt_top_iff_ne_top.mpr (hω i))
  have hsum : Integrable (fun x => ∑ i, (B i).indicator (fun _ => c i) x) (N ω) :=
    integrable_finsetSum Finset.univ hterms
  refine ⟨hsum, ?_⟩
  rw [integral_finsetSum Finset.univ hterms]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_indicator_const (c i) (hB i), smul_eq_mul, measureReal_def]
  ring

omit [SigmaFinite μ] in
/-- For disjoint simple pieces, the exponential integrand minus one is the sum of the
individual exponential contributions. -/
theorem integral_exp_finset_indicator_sum_sub_one
    {m : ℕ} (B : Fin m → Set α) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B))
    (hμB : ∀ i, μ (B i) < ∞) (c : Fin m → ℝ) :
    ∫ x, Real.exp (∑ i, (B i).indicator (fun _ => c i) x) - 1 ∂μ =
      ∑ i, (μ (B i)).toReal * (Real.exp (c i) - 1) := by
  have hterm : ∀ i ∈ Finset.univ,
      Integrable (fun x => (B i).indicator (fun _ => Real.exp (c i) - 1) x) μ := by
    intro i hi
    rw [integrable_indicator_iff (hB i), integrableOn_const_iff]
    by_cases hc : Real.exp (c i) - 1 = 0
    · simp [hc]
    · exact Or.inr (lt_top_iff_ne_top.mpr (ne_of_lt (hμB i)))
  have hpoint (x : α) :
      Real.exp (∑ i, (B i).indicator (fun _ => c i) x) - 1 =
        ∑ i, (B i).indicator (fun _ => Real.exp (c i) - 1) x := by
    classical
    by_cases hx : ∃ i, x ∈ B i
    · obtain ⟨i, hi⟩ := hx
      have hsum : ∑ j : Fin m, (B j).indicator (fun _ => c j) x = c i := by
        rw [Finset.sum_eq_single i]
        · simp [Set.indicator, hi]
        · intro j hj hji
          have hnot : x ∉ B j := by
            intro hxj
            exact Set.disjoint_left.mp (hdisj (Ne.symm hji)) hi hxj
          simp [Set.indicator, hnot]
        · simp
      have hsumExp :
          ∑ j : Fin m, (B j).indicator (fun _ => Real.exp (c j) - 1) x =
            Real.exp (c i) - 1 := by
        rw [Finset.sum_eq_single i]
        · simp [Set.indicator, hi]
        · intro j hj hji
          have hnot : x ∉ B j := by
            intro hxj
            exact Set.disjoint_left.mp (hdisj (Ne.symm hji)) hi hxj
          simp [Set.indicator, hnot]
        · simp
      rw [hsum, hsumExp]
    · have hsum : ∑ j : Fin m, (B j).indicator (fun _ => c j) x = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hnot : x ∉ B j := fun hxj => hx ⟨j, hxj⟩
        simp [Set.indicator, hnot]
      have hsumExp :
          ∑ j : Fin m, (B j).indicator (fun _ => Real.exp (c j) - 1) x = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hnot : x ∉ B j := fun hxj => hx ⟨j, hxj⟩
        simp [Set.indicator, hnot]
      rw [hsum, hsumExp]
      simp
  calc
    ∫ x, Real.exp (∑ i, (B i).indicator (fun _ => c i) x) - 1 ∂μ =
        ∫ x, ∑ i, (B i).indicator (fun _ => Real.exp (c i) - 1) x ∂μ := by
          apply integral_congr_ae
          filter_upwards with x
          exact hpoint x
    _ = ∑ i, ∫ x, (B i).indicator (fun _ => Real.exp (c i) - 1) x ∂μ :=
        integral_finsetSum Finset.univ hterm
    _ = ∑ i, (μ (B i)).toReal * (Real.exp (c i) - 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_indicator_const, smul_eq_mul, measureReal_def]
      exact hB i

/-- The exponential formula for a finite simple function on disjoint sets of finite intensity. -/
theorem IsLaplacePRM.exponential_formula_finset_indicator_sum
    (hN : IsLaplacePRM N P μ) {m : ℕ} (B : Fin m → Set α)
    (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B))
    (hμB : ∀ i, μ (B i) < ∞) (c : Fin m → ℝ) :
    (∀ᵐ ω ∂P, Integrable (fun x => ∑ i, (B i).indicator (fun _ => c i) x) (N ω)) ∧
      Integrable (fun ω => Real.exp
        (∫ x, ∑ i, (B i).indicator (fun _ => c i) x ∂N ω)) P ∧
      ∫ ω, Real.exp
          (∫ x, ∑ i, (B i).indicator (fun _ => c i) x ∂N ω) ∂P =
        Real.exp (∫ x, Real.exp
          (∑ i, (B i).indicator (fun _ => c i) x) - 1 ∂μ) := by
  let f : α → ℝ := fun x => ∑ i, (B i).indicator (fun _ => c i) x
  let C : ℝ := Real.exp (∑ i, (μ (B i)).toReal * (Real.exp (c i) - 1))
  have hCount := IsLaplacePRM.ae_integral_finset_indicator_sum hN B hB hμB c
  have hfint : ∀ᵐ ω ∂P, Integrable f (N ω) := hCount.mono fun ω hω => hω.1
  have hExpEq : (fun ω => Real.exp (∫ x, f x ∂N ω)) =ᵐ[P]
      (fun ω => ∏ i, Real.exp (c i * (N ω (B i)).toReal)) := by
    filter_upwards [hCount] with ω hω
    rw [hω.2]
    simp only [Real.exp_sum]
  have hProdInt := IsLaplacePRM.integral_prod_exp_count_toReal hN B hB hdisj hμB c
  have hSource := integral_exp_finset_indicator_sum_sub_one B hB hdisj hμB c
  have hProdMean : ∫ ω, ∏ i, Real.exp (c i * (N ω (B i)).toReal) ∂P = C := by
    calc
      _ = ∏ i, Real.exp ((μ (B i)).toReal * (Real.exp (c i) - 1)) := hProdInt
      _ = C := by simp [C, ← Real.exp_sum]
  have hCne : C ≠ 0 := by simp [C]
  have hScaled : ∫ ω,
      (∏ i, Real.exp (c i * (N ω (B i)).toReal)) / C ∂P = 1 := by
    rw [integral_div _, hProdMean]
    exact div_self hCne
  have hScaledInt : Integrable
      (fun ω => (∏ i, Real.exp (c i * (N ω (B i)).toReal)) / C) P :=
    integrable_of_integral_eq_one hScaled
  have hProdIntegrable : Integrable
      (fun ω => ∏ i, Real.exp (c i * (N ω (B i)).toReal)) P := by
    have hEq : (fun ω => ∏ i, Real.exp (c i * (N ω (B i)).toReal)) =
        fun ω => C * ((∏ i, Real.exp (c i * (N ω (B i)).toReal)) / C) := by
      funext ω
      field_simp
    rw [hEq]
    exact hScaledInt.const_mul C
  have hExpIntegrable : Integrable (fun ω => Real.exp (∫ x, f x ∂N ω)) P :=
    hProdIntegrable.congr hExpEq.symm
  refine ⟨hfint, hExpIntegrable, ?_⟩
  calc
    ∫ ω, Real.exp (∫ x, f x ∂N ω) ∂P =
        ∫ ω, ∏ i, Real.exp (c i * (N ω (B i)).toReal) ∂P := integral_congr_ae hExpEq
    _ = C := hProdMean
    _ = Real.exp (∫ x, Real.exp (f x) - 1 ∂μ) := by
      rw [hSource]

/-- The exponential formula for a finite-range measurable function whose nonzero fibers have
finite intensity. -/
theorem IsLaplacePRM.exponential_formula_simpleFunc
    (hN : IsLaplacePRM N P μ) (f : SimpleFunc α ℝ)
    (hfinite : ∀ y ∈ f.range, y ≠ 0 → μ (f ⁻¹' {y}) < ∞) :
    (∀ᵐ ω ∂P, Integrable f (N ω)) ∧
      Integrable (fun ω => Real.exp (∫ x, f x ∂N ω)) P ∧
      ∫ ω, Real.exp (∫ x, f x ∂N ω) ∂P =
        Real.exp (∫ x, Real.exp (f x) - 1 ∂μ) := by
  classical
  let R : Finset ℝ := f.range.erase 0
  let V := {y : ℝ // y ∈ R}
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let B : Fin (Fintype.card V) → Set α := fun i => f ⁻¹' {(e i).val}
  let c : Fin (Fintype.card V) → ℝ := fun i => (e i).val
  have hreprV (x : α) :
      f x = ∑ y : V, (f ⁻¹' {y.val}).indicator (fun _ => y.val) x := by
    by_cases hx : f x = 0
    · rw [hx]
      symm
      apply Finset.sum_eq_zero
      intro y hy
      have hyne : y.val ≠ 0 := (Finset.mem_erase.mp y.property).1
      have hnot : x ∉ f ⁻¹' {y.val} := by
        intro hmem
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hmem
        exact hyne (hmem.symm.trans hx)
      simp [Set.indicator, hnot]
    · let y : V := ⟨f x, Finset.mem_erase.mpr ⟨hx, SimpleFunc.mem_range_self f x⟩⟩
      rw [Finset.sum_eq_single y]
      · simp [Set.indicator, y]
      · intro z hz hzy
        have hnot : x ∉ f ⁻¹' {z.val} := by
          intro hmem
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hmem
          apply hzy
          apply Subtype.ext
          simpa [y] using hmem.symm
        simp [Set.indicator, hnot]
      · simp [y]
  have hrepr (x : α) : f x = ∑ i, (B i).indicator (fun _ => c i) x := by
    calc
      f x = ∑ y : V, (f ⁻¹' {y.val}).indicator (fun _ => y.val) x := hreprV x
      _ = ∑ i : Fin (Fintype.card V), (B i).indicator (fun _ => c i) x := by
        rw [← Equiv.sum_comp e (fun y : V => (f ⁻¹' {y.val}).indicator (fun _ => y.val) x)]
  have hB : ∀ i, MeasurableSet (B i) := by
    intro i
    exact f.measurableSet_fiber _
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    simp only [B, Set.mem_preimage, Set.mem_singleton_iff] at hxi hxj
    apply hij
    apply e.injective
    apply Subtype.ext
    exact hxi.symm.trans hxj
  have hμB : ∀ i, μ (B i) < ∞ := by
    intro i
    apply hfinite (e i).val
    · exact (Finset.mem_erase.mp (e i).property).2
    · exact (Finset.mem_erase.mp (e i).property).1
  have hsimple := IsLaplacePRM.exponential_formula_finset_indicator_sum hN B hB hdisj hμB c
  have hIntEq (ω : Ω) :
      ∫ x, f x ∂N ω = ∫ x, ∑ i, (B i).indicator (fun _ => c i) x ∂N ω :=
    integral_congr_ae (Eventually.of_forall hrepr)
  have hExpEq : (fun ω => Real.exp (∫ x, f x ∂N ω)) =ᵐ[P]
      (fun ω => Real.exp (∫ x, ∑ i, (B i).indicator (fun _ => c i) x ∂N ω)) := by
    filter_upwards with ω
    rw [hIntEq]
  have hSourceEq :
      ∫ x, Real.exp (f x) - 1 ∂μ =
        ∫ x, Real.exp (∑ i, (B i).indicator (fun _ => c i) x) - 1 ∂μ := by
    apply integral_congr_ae
    filter_upwards with x
    rw [hrepr]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hsimple.1] with ω hω
    exact hω.congr (Eventually.of_forall fun x => (hrepr x).symm)
  · exact hsimple.2.1.congr hExpEq.symm
  · calc
      ∫ ω, Real.exp (∫ x, f x ∂N ω) ∂P =
          ∫ ω, Real.exp (∫ x, ∑ i, (B i).indicator (fun _ => c i) x ∂N ω) ∂P :=
            integral_congr_ae hExpEq
      _ = Real.exp (∫ x, Real.exp
          (∑ i, (B i).indicator (fun _ => c i) x) - 1 ∂μ) := hsimple.2.2
      _ = Real.exp (∫ x, Real.exp (f x) - 1 ∂μ) := by rw [← hSourceEq]


end LISPowerLaw.Proofs.PoissonRM

end
