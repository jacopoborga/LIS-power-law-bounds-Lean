module

public import LISPowerLaw.Proofs.PoissonRM.ExponentialFormulaAux

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {N : Ω → Measure α} {P : Measure Ω} {μ : Measure α} [SigmaFinite μ]

omit [SigmaFinite μ] in
/-- Nonnegative measurable integrands admit increasing finite-range approximations obtained by
applying the logarithm to Mathlib's ENNReal simple approximations of their exponential defect. -/
theorem exponential_defect_simple_approximation {f : α → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x)
    (hfi : Integrable (fun x => Real.exp (f x) - 1) μ) :
    let g : α → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (f x) - 1)
    let q : ℕ → SimpleFunc α ℝ := fun n =>
      (SimpleFunc.eapprox g n).map (fun y => Real.log (1 + y.toReal))
    Monotone (fun n x => q n x) ∧
      (∀ x, Tendsto (fun n => q n x) atTop (𝓝 (f x))) ∧
      (∀ n, μ (Function.support (q n)) < ∞) ∧
      (∀ n x, 0 ≤ q n x) ∧
      (∀ n x, Real.exp (q n x) - 1 = (SimpleFunc.eapprox g n x).toReal) := by
  let g : α → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (f x) - 1)
  have hdef0 : ∀ x, 0 ≤ Real.exp (f x) - 1 := by
    intro x
    have h := Real.one_le_exp_iff.mpr (hf0 x)
    linarith
  have hg : Measurable g := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp hf |>.sub measurable_const)
  have hgi : ∫⁻ x, g x ∂μ ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfi
      (Eventually.of_forall hdef0)]
    exact ENNReal.ofReal_ne_top
  let q : ℕ → SimpleFunc α ℝ := fun n =>
    (SimpleFunc.eapprox g n).map (fun y => Real.log (1 + y.toReal))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n k hnk x
    change Real.log (1 + (SimpleFunc.eapprox g n x).toReal) ≤
      Real.log (1 + (SimpleFunc.eapprox g k x).toReal)
    apply Real.log_le_log (by positivity)
    have h := ENNReal.toReal_mono (SimpleFunc.eapprox_lt_top g k x).ne
      (SimpleFunc.monotone_eapprox g hnk x)
    linarith
  · intro x
    change Tendsto (fun n => Real.log (1 + (SimpleFunc.eapprox g n x).toReal))
      atTop (𝓝 (f x))
    have heapprox := SimpleFunc.tendsto_eapprox hg x
    have htoReal := (ENNReal.continuousAt_toReal (by simp [g])).tendsto.comp heapprox
    have harg : Tendsto (fun n : ℕ => 1 + (SimpleFunc.eapprox g n x).toReal)
        atTop (𝓝 (1 + (g x).toReal)) := by
      simpa only [Function.comp_apply] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add htoReal
    have hlog := (Real.continuousAt_log (by positivity :
      1 + (g x).toReal ≠ 0)).tendsto.comp harg
    have hlimit : Real.log (1 + (g x).toReal) = f x := by
      dsimp [g]
      rw [ENNReal.toReal_ofReal (hdef0 x)]
      simp
    rw [← hlimit]
    exact hlog
  · intro n
    have hsupport : Function.support (q n) ⊆
        Function.support (SimpleFunc.eapprox g n) := by
      intro x hx
      change q n x ≠ 0 at hx
      change SimpleFunc.eapprox g n x ≠ 0
      intro hzero
      simp [q, hzero] at hx
    exact (measure_mono hsupport).trans_lt (measure_support_eapprox_lt_top hg hgi n)
  · intro n x
    change 0 ≤ Real.log (1 + (SimpleFunc.eapprox g n x).toReal)
    apply Real.log_nonneg
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  · intro n x
    change Real.exp (Real.log (1 + (SimpleFunc.eapprox g n x).toReal)) - 1 = _
    rw [Real.exp_log (by positivity)]
    ring

/-- Almost surely, the increasing finite-range approximants converge in their sample-measure
integrals to the integral of a nonnegative integrand. -/
theorem IsLaplacePRM.tendsto_integral_exp_defect_approximation
    (hN : IsLaplacePRM N P μ) {f : α → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x)
    (hfi : Integrable (fun x => Real.exp (f x) - 1) μ) :
    let g : α → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (f x) - 1)
    let q : ℕ → SimpleFunc α ℝ := fun n =>
      (SimpleFunc.eapprox g n).map (fun y => Real.log (1 + y.toReal))
    ∀ᵐ ω ∂P, Tendsto (fun n => ∫ x, q n x ∂N ω) atTop (𝓝 (∫ x, f x ∂N ω)) := by
  let g : α → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (f x) - 1)
  let q : ℕ → SimpleFunc α ℝ := fun n =>
    (SimpleFunc.eapprox g n).map (fun y => Real.log (1 + y.toReal))
  have happrox := exponential_defect_simple_approximation hf hf0 hfi
  have hfinite (n : ℕ) : ∀ y ∈ (q n).range, y ≠ 0 → μ ((q n) ⁻¹' {y}) < ∞ := by
    intro y hy hyne
    apply (measure_mono ?_).trans_lt (happrox.2.2.1 n)
    intro x hx
    have hxq : q n x = y := by simpa using hx
    change q n x ≠ 0
    rw [hxq]
    exact hyne
  have hAll : ∀ᵐ ω ∂P, ∀ n, Integrable (q n) (N ω) := by
    rw [ae_all_iff]
    intro n
    exact (IsLaplacePRM.exponential_formula_simpleFunc hN (q n) (hfinite n)).1
  have hfSample := IsLaplacePRM.ae_integrable_of_nonneg_exp_sub_one hN hf hf0 hfi
  filter_upwards [hAll, hfSample] with ω hq hfω
  exact tendsto_integral_of_nonneg_monotone
    (fun n => (q n).measurable)
    (fun n x => happrox.2.2.2.1 n x)
    hf0
    (fun x n m hnm => happrox.1 hnm x)
    (happrox.2.1)
    (fun n => hq n)
    hfω
omit [SigmaFinite μ] in
/-- The real-valued simple approximants to a nonnegative exponential defect converge in integral. -/
theorem tendsto_integral_real_exp_defect_approximation {f : α → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x)
    (hfi : Integrable (fun x => Real.exp (f x) - 1) μ) :
    let g : α → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (f x) - 1)
    let q : ℕ → SimpleFunc α ℝ := fun n => (SimpleFunc.eapprox g n).map ENNReal.toReal
    Tendsto (fun n => ∫ x, q n x ∂μ) atTop (𝓝 (∫ x, Real.exp (f x) - 1 ∂μ)) := by
  let g : α → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (f x) - 1)
  let q : ℕ → SimpleFunc α ℝ := fun n => (SimpleFunc.eapprox g n).map ENNReal.toReal
  have hdef0 : ∀ x, 0 ≤ Real.exp (f x) - 1 := by
    intro x
    have h := Real.one_le_exp_iff.mpr (hf0 x)
    linarith
  have hg : Measurable g := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp hf |>.sub measurable_const)
  have hgi : ∫⁻ x, g x ∂μ ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hdef0)]
    exact ENNReal.ofReal_ne_top
  have hmono (x : α) : Monotone (fun n => q n x) := by
    intro n m hnm
    change (SimpleFunc.eapprox g n x).toReal ≤ (SimpleFunc.eapprox g m x).toReal
    exact ENNReal.toReal_mono (SimpleFunc.eapprox_lt_top g m x).ne
      (SimpleFunc.monotone_eapprox g hnm x)
  have hlim (x : α) : Tendsto (fun n => q n x) atTop
      (𝓝 (Real.exp (f x) - 1)) := by
    change Tendsto (fun n => (SimpleFunc.eapprox g n x).toReal) atTop _
    have htoReal := (ENNReal.continuousAt_toReal (by simp [g])).tendsto.comp
      (SimpleFunc.tendsto_eapprox hg x)
    have hEq : (g x).toReal = Real.exp (f x) - 1 := by
      dsimp [g]
      rw [ENNReal.toReal_ofReal (hdef0 x)]
    rw [← hEq]
    exact htoReal
  have hfinite (n : ℕ) : μ (Function.support (q n)) < ∞ := by
    have hsupport : Function.support (q n) ⊆
        Function.support (SimpleFunc.eapprox g n) := by
      intro x hx
      change q n x ≠ 0 at hx
      change SimpleFunc.eapprox g n x ≠ 0
      intro hz
      simp [q, hz] at hx
    exact (measure_mono hsupport).trans_lt (measure_support_eapprox_lt_top hg hgi n)
  have hFi (n : ℕ) : Integrable (q n) μ :=
    integrable_simpleFunc_of_support_lt_top (q n) (hfinite n)
  exact tendsto_integral_of_nonneg_monotone
    (fun n => (q n).measurable)
    (fun n x => ENNReal.toReal_nonneg)
    hdef0
    hmono
    hlim
    hFi
    hfi

/-- The exponential formula for a nonnegative measurable integrand. -/
theorem IsLaplacePRM.exponential_formula_nonneg
    (hN : IsLaplacePRM N P μ) {f : α → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x)
    (hfi : Integrable (fun x => Real.exp (f x) - 1) μ) :
    (∀ᵐ ω ∂P, Integrable f (N ω)) ∧
      Integrable (fun ω => Real.exp (∫ x, f x ∂N ω)) P ∧
      ∫ ω, Real.exp (∫ x, f x ∂N ω) ∂P =
        Real.exp (∫ x, Real.exp (f x) - 1 ∂μ) := by
  let g : α → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (f x) - 1)
  let u : ℕ → SimpleFunc α ℝ := fun n =>
    (SimpleFunc.eapprox g n).map (fun y => Real.log (1 + y.toReal))
  let v : ℕ → SimpleFunc α ℝ := fun n => (SimpleFunc.eapprox g n).map ENNReal.toReal
  have hApprox := exponential_defect_simple_approximation hf hf0 hfi
  have hSource := tendsto_integral_real_exp_defect_approximation hf hf0 hfi
  have hSample := IsLaplacePRM.tendsto_integral_exp_defect_approximation hN hf hf0 hfi
  have hDef0 : ∀ x, 0 ≤ Real.exp (f x) - 1 := by
    intro x
    have h := Real.one_le_exp_iff.mpr (hf0 x)
    linarith
  have hgi : ∫⁻ x, g x ∂μ ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hDef0)]
    exact ENNReal.ofReal_ne_top
  have huFinite (n : ℕ) : ∀ y ∈ (u n).range, y ≠ 0 → μ ((u n) ⁻¹' {y}) < ∞ := by
    intro y hy hyne
    apply (measure_mono ?_).trans_lt (hApprox.2.2.1 n)
    intro x hx
    have hxy : u n x = y := by simpa using hx
    change u n x ≠ 0
    rw [hxy]
    exact hyne
  have hU (n : ℕ) :=
    IsLaplacePRM.exponential_formula_simpleFunc hN (u n) (huFinite n)
  have huAll : ∀ᵐ ω ∂P, ∀ n, Integrable (u n) (N ω) := by
    rw [ae_all_iff]
    intro n
    exact (hU n).1
  have hfSample := IsLaplacePRM.ae_integrable_of_nonneg_exp_sub_one hN hf hf0 hfi
  have hVSupport (n : ℕ) : μ (Function.support (v n)) < ∞ := by
    have hsub : Function.support (v n) ⊆ Function.support (SimpleFunc.eapprox g n) := by
      intro x hx
      change v n x ≠ 0 at hx
      change SimpleFunc.eapprox g n x ≠ 0
      intro hz
      simp [v, hz] at hx
    exact (measure_mono hsub).trans_lt (measure_support_eapprox_lt_top
      (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp hf |>.sub measurable_const)) hgi n)
  have hVInt (n : ℕ) : Integrable (v n) μ :=
    integrable_simpleFunc_of_support_lt_top (v n) (hVSupport n)
  have hVmono : ∀ x, Monotone (fun n => v n x) := by
    intro x n m hnm
    change (SimpleFunc.eapprox g n x).toReal ≤ (SimpleFunc.eapprox g m x).toReal
    exact ENNReal.toReal_mono (SimpleFunc.eapprox_lt_top g m x).ne
      (SimpleFunc.monotone_eapprox g hnm x)
  let Hn : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal (Real.exp (∫ x, u n x ∂N ω))
  let H : Ω → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (Real.exp (∫ x, f x ∂N ω))
  have hHnMeas : ∀ n, AEMeasurable (Hn n) P := by
    intro n
    exact ENNReal.measurable_ofReal.aemeasurable.comp_aemeasurable (hU n).2.1.aemeasurable
  have hHmono : ∀ᵐ ω ∂P, Monotone (fun n => Hn n ω) := by
    filter_upwards [huAll] with ω hω
    intro n m hnm
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact integral_mono (hω n) (hω m) (fun x => by
      exact hApprox.1 hnm x)
  have hHlimit : ∀ᵐ ω ∂P, Tendsto (fun n => Hn n ω) atTop (𝓝 (H ω)) := by
    filter_upwards [hSample] with ω hω
    have hExp := Real.continuous_exp.continuousAt.tendsto.comp hω
    exact ENNReal.tendsto_ofReal hExp
  have hSupEq : (fun ω => ⨆ n, Hn n ω) =ᵐ[P] H := by
    filter_upwards [hHmono, hHlimit] with ω hmonoω hlimω
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmonoω) hlimω
  have hHlin : ∫⁻ ω, H ω ∂P = ⨆ n, ∫⁻ ω, Hn n ω ∂P := by
    calc
      ∫⁻ ω, H ω ∂P = ∫⁻ ω, ⨆ n, Hn n ω ∂P :=
        lintegral_congr_ae hSupEq.symm
      _ = ⨆ n, ∫⁻ ω, Hn n ω ∂P := by
        apply lintegral_iSup'
        · intro n
          exact hHnMeas n
        · exact hHmono
  have hMean (n : ℕ) : ∫⁻ ω, Hn n ω ∂P =
      ENNReal.ofReal (Real.exp (∫ x, v n x ∂μ)) := by
    have hReal := (hU n).2.2
    have hDefEq : (fun x => Real.exp (u n x) - 1) = fun x => v n x := by
      funext x
      exact hApprox.2.2.2.2 n x
    have hSourceEq : ∫ x, Real.exp (u n x) - 1 ∂μ = ∫ x, v n x ∂μ := by
      exact integral_congr_ae (Eventually.of_forall fun x => congrFun hDefEq x)
    calc
      ∫⁻ ω, Hn n ω ∂P =
          ENNReal.ofReal (∫ ω, Real.exp (∫ x, u n x ∂N ω) ∂P) := by
            symm
            exact ofReal_integral_eq_lintegral_ofReal (hU n).2.1
              (Eventually.of_forall fun ω => Real.exp_nonneg _)
      _ = ENNReal.ofReal (Real.exp (∫ x, Real.exp (u n x) - 1 ∂μ)) := by rw [hReal]
      _ = ENNReal.ofReal (Real.exp (∫ x, v n x ∂μ)) := by rw [hSourceEq]
  have hMeanMono : Monotone (fun n => ENNReal.ofReal (Real.exp (∫ x, v n x ∂μ))) := by
    intro n m hnm
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact integral_mono (hVInt n) (hVInt m) (fun x => hVmono x hnm)
  have hMeanLimit : Tendsto
      (fun n => ENNReal.ofReal (Real.exp (∫ x, v n x ∂μ))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (∫ x, Real.exp (f x) - 1 ∂μ)))) := by
    exact ENNReal.tendsto_ofReal
      (Real.continuous_exp.continuousAt.tendsto.comp hSource)
  have hMeanSup : (⨆ n, ENNReal.ofReal (Real.exp (∫ x, v n x ∂μ))) =
      ENNReal.ofReal (Real.exp (∫ x, Real.exp (f x) - 1 ∂μ)) :=
    tendsto_nhds_unique (tendsto_atTop_iSup hMeanMono) hMeanLimit
  have hFinalLin : ∫⁻ ω, H ω ∂P =
      ENNReal.ofReal (Real.exp (∫ x, Real.exp (f x) - 1 ∂μ)) := by
    calc
      ∫⁻ ω, H ω ∂P = ⨆ n, ∫⁻ ω, Hn n ω ∂P := hHlin
      _ = ⨆ n, ENNReal.ofReal (Real.exp (∫ x, v n x ∂μ)) := by
        congr 1
        funext n
        exact hMean n
      _ = ENNReal.ofReal (Real.exp (∫ x, Real.exp (f x) - 1 ∂μ)) := hMeanSup
  have hFmeas : AEMeasurable (fun ω => Real.exp (∫ x, f x ∂N ω)) P := by
    have hGmeas : ∀ n, AEMeasurable
        (fun ω => Real.exp (∫ x, u n x ∂N ω)) P := fun n => (hU n).2.1.aemeasurable
    have hRealLimit : ∀ᵐ ω ∂P, Tendsto
        (fun n => Real.exp (∫ x, u n x ∂N ω)) atTop
        (𝓝 (Real.exp (∫ x, f x ∂N ω))) := by
      filter_upwards [hSample] with ω hω
      exact Real.continuous_exp.continuousAt.tendsto.comp hω
    exact aemeasurable_of_tendsto_metrizable_ae atTop hGmeas hRealLimit
  have hFnonneg (ω : Ω) : 0 ≤ Real.exp (∫ x, f x ∂N ω) := Real.exp_nonneg _
  have hFint : Integrable (fun ω => Real.exp (∫ x, f x ∂N ω)) P := by
    refine ⟨hFmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    calc
      ∫⁻ ω, ENNReal.ofReal ‖Real.exp (∫ x, f x ∂N ω)‖ ∂P = ∫⁻ ω, H ω ∂P := by
        apply lintegral_congr_ae
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_nonneg (hFnonneg ω)]
      _ = ENNReal.ofReal (Real.exp (∫ x, Real.exp (f x) - 1 ∂μ)) := hFinalLin
      _ < ∞ := ENNReal.ofReal_lt_top
  have hMeanFinal : ENNReal.ofReal
      (∫ ω, Real.exp (∫ x, f x ∂N ω) ∂P) =
        ENNReal.ofReal (Real.exp (∫ x, Real.exp (f x) - 1 ∂μ)) := by
    calc
      ENNReal.ofReal (∫ ω, Real.exp (∫ x, f x ∂N ω) ∂P) = ∫⁻ ω, H ω ∂P :=
        ofReal_integral_eq_lintegral_ofReal hFint
          (Eventually.of_forall (fun ω => hFnonneg ω))
      _ = ENNReal.ofReal (Real.exp (∫ x, Real.exp (f x) - 1 ∂μ)) := hFinalLin
  refine ⟨hfSample, hFint, ?_⟩
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun ω => hFnonneg ω))
    (Real.exp_nonneg _)).mp hMeanFinal

omit [SigmaFinite μ] in
/-- A nonnegative integrand is the limit of finite-range approximants built from the negative
exponential defect. -/
theorem negative_exp_defect_simple_approximation {q : α → ℝ} (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x)
    (hqi : Integrable (fun x => 1 - Real.exp (-q x)) μ) :
    let g : α → ℝ≥0∞ := fun x => ENNReal.ofReal (1 - Real.exp (-q x))
    let r : ℕ → SimpleFunc α ℝ := fun n =>
      (SimpleFunc.eapprox g n).map (fun y => -Real.log (1 - y.toReal))
    Monotone (fun n x => r n x) ∧
      (∀ x, Tendsto (fun n => r n x) atTop (𝓝 (q x))) ∧
      (∀ n, μ (Function.support (r n)) < ∞) ∧
      (∀ n x, 0 ≤ r n x) ∧
      (∀ n x, 1 - Real.exp (-r n x) = (SimpleFunc.eapprox g n x).toReal) := by
  let g : α → ℝ≥0∞ := fun x => ENNReal.ofReal (1 - Real.exp (-q x))
  have hd0 : ∀ x, 0 ≤ 1 - Real.exp (-q x) := by
    intro x
    have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hq0 x))
    linarith
  have hdlt : ∀ x, 1 - Real.exp (-q x) < 1 := by
    intro x
    linarith [Real.exp_pos (-q x)]
  have hg : Measurable g := ENNReal.measurable_ofReal.comp
    (measurable_const.sub (Real.continuous_exp.measurable.comp (measurable_neg.comp hq)))
  have hgi : ∫⁻ x, g x ∂μ ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hqi (Eventually.of_forall hd0)]
    exact ENNReal.ofReal_ne_top
  have heapp_le (n : ℕ) (x : α) : SimpleFunc.eapprox g n x ≤ g x := by
    calc
      SimpleFunc.eapprox g n x ≤ ⨆ m, SimpleFunc.eapprox g m x := le_iSup_of_le n le_rfl
      _ = g x := SimpleFunc.iSup_eapprox_apply hg x
  have heapp_lt_one (n : ℕ) (x : α) : (SimpleFunc.eapprox g n x).toReal < 1 := by
    have hreal := ENNReal.toReal_mono (by simp [g]) (heapp_le n x)
    rw [ENNReal.toReal_ofReal (hd0 x)] at hreal
    exact lt_of_le_of_lt hreal (hdlt x)
  let r : ℕ → SimpleFunc α ℝ := fun n =>
    (SimpleFunc.eapprox g n).map (fun y => -Real.log (1 - y.toReal))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n m hnm x
    change -Real.log (1 - (SimpleFunc.eapprox g n x).toReal) ≤
      -Real.log (1 - (SimpleFunc.eapprox g m x).toReal)
    have hym := ENNReal.toReal_mono (SimpleFunc.eapprox_lt_top g m x).ne
      (SimpleFunc.monotone_eapprox g hnm x)
    have hymtop := heapp_lt_one m x
    have hntop : (SimpleFunc.eapprox g n x).toReal < 1 := lt_of_le_of_lt hym hymtop
    have hlog := Real.log_le_log (sub_pos.mpr hymtop)
      (show 1 - (SimpleFunc.eapprox g m x).toReal ≤
        1 - (SimpleFunc.eapprox g n x).toReal by linarith)
    linarith
  · intro x
    change Tendsto (fun n : ℕ => -Real.log (1 - (SimpleFunc.eapprox g n x).toReal))
      atTop (𝓝 (q x))
    have heapprox := SimpleFunc.tendsto_eapprox hg x
    have htoReal := (ENNReal.continuousAt_toReal (by simp [g])).tendsto.comp heapprox
    have harg : Tendsto (fun n : ℕ => 1 - (SimpleFunc.eapprox g n x).toReal)
        atTop (𝓝 (Real.exp (-q x))) := by
      have hsub := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub htoReal
      have hval : (g x).toReal = 1 - Real.exp (-q x) := by
        dsimp [g]
        rw [ENNReal.toReal_ofReal (hd0 x)]
      simpa [hval] using hsub
    have hlog := (Real.continuousAt_log (ne_of_gt (Real.exp_pos (-q x)))).tendsto.comp harg
    have hneg := Filter.Tendsto.neg hlog
    have hlimit : -Real.log (Real.exp (-q x)) = q x := by
      rw [Real.log_exp]
      ring
    rw [← hlimit]
    exact hneg
  · intro n
    have hsupport : Function.support (r n) ⊆
        Function.support (SimpleFunc.eapprox g n) := by
      intro x hx
      change r n x ≠ 0 at hx
      change SimpleFunc.eapprox g n x ≠ 0
      intro hzero
      simp [r, hzero] at hx
    exact (measure_mono hsupport).trans_lt (measure_support_eapprox_lt_top hg hgi n)
  · intro n x
    change 0 ≤ -Real.log (1 - (SimpleFunc.eapprox g n x).toReal)
    apply neg_nonneg.mpr
    apply Real.log_nonpos
    · linarith [heapp_lt_one n x]
    · have hy : 0 ≤ (SimpleFunc.eapprox g n x).toReal := ENNReal.toReal_nonneg
      linarith
  · intro n x
    change 1 - Real.exp (-(-Real.log (1 - (SimpleFunc.eapprox g n x).toReal))) = _
    rw [neg_neg, Real.exp_log (sub_pos.mpr (heapp_lt_one n x))]
    ring

omit [SigmaFinite μ] in
/-- The simple approximants to an integrable negative exponential defect converge in integral. -/
theorem tendsto_integral_negative_defect_approximation {q : α → ℝ} (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x)
    (hqi : Integrable (fun x => 1 - Real.exp (-q x)) μ) :
    let g : α → ℝ≥0∞ := fun x => ENNReal.ofReal (1 - Real.exp (-q x))
    let v : ℕ → SimpleFunc α ℝ := fun n => (SimpleFunc.eapprox g n).map ENNReal.toReal
    Tendsto (fun n => ∫ x, v n x ∂μ) atTop
      (𝓝 (∫ x, 1 - Real.exp (-q x) ∂μ)) := by
  let g : α → ℝ≥0∞ := fun x => ENNReal.ofReal (1 - Real.exp (-q x))
  let v : ℕ → SimpleFunc α ℝ := fun n => (SimpleFunc.eapprox g n).map ENNReal.toReal
  have hd0 : ∀ x, 0 ≤ 1 - Real.exp (-q x) := by
    intro x
    have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hq0 x))
    linarith
  have hg : Measurable g := ENNReal.measurable_ofReal.comp
    (measurable_const.sub (Real.continuous_exp.measurable.comp (measurable_neg.comp hq)))
  have hgi : ∫⁻ x, g x ∂μ ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hqi (Eventually.of_forall hd0)]
    exact ENNReal.ofReal_ne_top
  have hmono (x : α) : Monotone (fun n => v n x) := by
    intro n m hnm
    change (SimpleFunc.eapprox g n x).toReal ≤ (SimpleFunc.eapprox g m x).toReal
    exact ENNReal.toReal_mono (SimpleFunc.eapprox_lt_top g m x).ne
      (SimpleFunc.monotone_eapprox g hnm x)
  have hlim (x : α) : Tendsto (fun n => v n x) atTop
      (𝓝 (1 - Real.exp (-q x))) := by
    change Tendsto (fun n => (SimpleFunc.eapprox g n x).toReal) atTop _
    have htoReal := (ENNReal.continuousAt_toReal (by simp [g])).tendsto.comp
      (SimpleFunc.tendsto_eapprox hg x)
    have hEq : (g x).toReal = 1 - Real.exp (-q x) := by
      dsimp [g]
      rw [ENNReal.toReal_ofReal (hd0 x)]
    rw [← hEq]
    exact htoReal
  have hfinite (n : ℕ) : μ (Function.support (v n)) < ∞ := by
    have hsupport : Function.support (v n) ⊆
        Function.support (SimpleFunc.eapprox g n) := by
      intro x hx
      change v n x ≠ 0 at hx
      change SimpleFunc.eapprox g n x ≠ 0
      intro hz
      simp [v, hz] at hx
    exact (measure_mono hsupport).trans_lt (measure_support_eapprox_lt_top hg hgi n)
  have hFi (n : ℕ) : Integrable (v n) μ :=
    integrable_simpleFunc_of_support_lt_top (v n) (hfinite n)
  exact tendsto_integral_of_nonneg_monotone
    (fun n => (v n).measurable)
    (fun n x => ENNReal.toReal_nonneg)
    hd0 hmono hlim hFi hqi

/-- The sample-measure integrals of the finite-range negative-part approximants converge almost
surely to the integral of the nonnegative limit. -/
theorem IsLaplacePRM.tendsto_integral_negative_approximation
    (hN : IsLaplacePRM N P μ) {q : α → ℝ} (hq : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x)
    (hqi : Integrable (fun x => 1 - Real.exp (-q x)) μ) :
    let g : α → ℝ≥0∞ := fun x => ENNReal.ofReal (1 - Real.exp (-q x))
    let r : ℕ → SimpleFunc α ℝ := fun n =>
      (SimpleFunc.eapprox g n).map (fun y => -Real.log (1 - y.toReal))
    ∀ᵐ ω ∂P, Tendsto (fun n => ∫ x, r n x ∂N ω) atTop (𝓝 (∫ x, q x ∂N ω)) := by
  let g : α → ℝ≥0∞ := fun x => ENNReal.ofReal (1 - Real.exp (-q x))
  let r : ℕ → SimpleFunc α ℝ := fun n =>
    (SimpleFunc.eapprox g n).map (fun y => -Real.log (1 - y.toReal))
  have happrox := negative_exp_defect_simple_approximation hq hq0 hqi
  have hfinite (n : ℕ) : ∀ y ∈ (r n).range, y ≠ 0 → μ ((r n) ⁻¹' {y}) < ∞ := by
    intro y hy hyne
    apply (measure_mono ?_).trans_lt (happrox.2.2.1 n)
    intro x hx
    have hxy : r n x = y := by simpa using hx
    change r n x ≠ 0
    rw [hxy]
    exact hyne
  have hAll : ∀ᵐ ω ∂P, ∀ n, Integrable (r n) (N ω) := by
    rw [ae_all_iff]
    intro n
    exact (IsLaplacePRM.exponential_formula_simpleFunc hN (r n) (hfinite n)).1
  have hqNegDef : Integrable (fun x => Real.exp (-q x) - 1) μ := by
    have heq : (fun x => Real.exp (-q x) - 1) =
        fun x => -(1 - Real.exp (-q x)) := by
      funext x
      ring
    rw [heq]
    exact hqi.neg
  have hqSample : ∀ᵐ ω ∂P, Integrable q (N ω) := by
    have hneg := IsLaplacePRM.ae_integrable_nonpos_exp_sub_one hN hq.neg
      (fun x => neg_nonpos.mpr (hq0 x)) hqNegDef
    filter_upwards [hneg] with ω hω
    simpa using hω.neg
  filter_upwards [hAll, hqSample] with ω hr hqω
  exact tendsto_integral_of_nonneg_monotone
    (fun n => (r n).measurable)
    (fun n x => happrox.2.2.2.1 n x)
    hq0
    (fun x n m hnm => happrox.1 hnm x)
    (happrox.2.1)
    (fun n => hr n)
    hqω

end LISPowerLaw.Proofs.PoissonRM

end
