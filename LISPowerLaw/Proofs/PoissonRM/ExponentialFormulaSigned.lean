module

public import LISPowerLaw.Proofs.PoissonRM.ExponentialFormulaApprox

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {N : Ω → Measure α} {P : Measure Ω} {μ : Measure α} [SigmaFinite μ]

/-- The exponential formula for an arbitrary integrand follows by approximating its positive and
negative parts separately by finite-range functions. -/
theorem IsLaplacePRM.exponential_formula_signed
    (hN : IsLaplacePRM N P μ) {f : α → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun x => Real.exp (f x) - 1) μ) :
    (∀ᵐ ω ∂P, Integrable f (N ω)) ∧
      Integrable (fun ω => Real.exp (∫ x, f x ∂N ω)) P ∧
      ∫ ω, Real.exp (∫ x, f x ∂N ω) ∂P =
        Real.exp (∫ x, Real.exp (f x) - 1 ∂μ) := by
  let p : α → ℝ := fun x => max (f x) 0
  let q : α → ℝ := fun x => max (-f x) 0
  have hp : Measurable p := Measurable.max hf measurable_const
  have hq : Measurable q := Measurable.max (measurable_neg.comp hf) measurable_const
  have hp0 : ∀ x, 0 ≤ p x := fun x => le_max_right _ _
  have hq0 : ∀ x, 0 ≤ q x := fun x => le_max_right _ _
  have hparts := integrable_exp_posPart_and_negPart_defects hf hf_int
  have hpDef : Integrable (fun x => Real.exp (p x) - 1) μ := by simpa [p] using hparts.1
  have hqDef : Integrable (fun x => 1 - Real.exp (-q x)) μ := by simpa [q] using hparts.2
  have hqDefNeg : Integrable (fun x => Real.exp (-q x) - 1) μ := by
    have heq : (fun x => Real.exp (-q x) - 1) =
        fun x => -(1 - Real.exp (-q x)) := by
      funext x
      ring
    rw [heq]
    exact hqDef.neg
  have hPos := IsLaplacePRM.exponential_formula_nonneg hN hp hp0 hpDef
  have hNeg := IsLaplacePRM.exponential_formula_nonpos hN (measurable_neg.comp hq)
    (fun x => neg_nonpos.mpr (hq0 x)) hqDefNeg
  have hpSample : ∀ᵐ ω ∂P, Integrable p (N ω) := hPos.1
  have hqSample : ∀ᵐ ω ∂P, Integrable q (N ω) := by
    filter_upwards [hNeg.1] with ω hω
    simpa [Function.comp_def] using hω.neg
  have hdecomp : (fun x => p x - q x) = f := by
    funext x
    by_cases hx : 0 ≤ f x
    · simp [p, q, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · have hx' : f x < 0 := lt_of_not_ge hx
      simp [p, q, max_eq_right (le_of_lt hx'), max_eq_left (neg_nonneg.mpr (le_of_lt hx'))]
  have hfSample : ∀ᵐ ω ∂P, Integrable f (N ω) := by
    filter_upwards [hpSample, hqSample] with ω hωp hωq
    have hsub : Integrable (fun x => p x - q x) (N ω) := hωp.sub hωq
    exact hsub.congr (Eventually.of_forall fun x => congrFun hdecomp x)

  let gp : α → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (p x) - 1)
  let up : ℕ → SimpleFunc α ℝ := fun n =>
    (SimpleFunc.eapprox gp n).map (fun y => Real.log (1 + y.toReal))
  let vp : ℕ → SimpleFunc α ℝ := fun n => (SimpleFunc.eapprox gp n).map ENNReal.toReal
  let gq : α → ℝ≥0∞ := fun x => ENNReal.ofReal (1 - Real.exp (-q x))
  let uq : ℕ → SimpleFunc α ℝ := fun n =>
    (SimpleFunc.eapprox gq n).map (fun y => -Real.log (1 - y.toReal))
  let vq : ℕ → SimpleFunc α ℝ := fun n => (SimpleFunc.eapprox gq n).map ENNReal.toReal
  let s : ℕ → SimpleFunc α ℝ := fun n => up n - uq n
  have happ := exponential_defect_simple_approximation hp hp0 hpDef
  have haq := negative_exp_defect_simple_approximation hq hq0 hqDef
  have hpSourceConv := tendsto_integral_real_exp_defect_approximation hp hp0 hpDef
  have hqSourceConv := tendsto_integral_negative_defect_approximation hq hq0 hqDef
  have hpSampleConv := IsLaplacePRM.tendsto_integral_exp_defect_approximation hN hp hp0 hpDef
  have hqSampleConv := IsLaplacePRM.tendsto_integral_negative_approximation hN hq hq0 hqDef

  have hSupportUp (n : ℕ) : μ (Function.support (up n)) < ∞ := by
    simpa [up, gp] using happ.2.2.1 n
  have hSupportUq (n : ℕ) : μ (Function.support (uq n)) < ∞ := by
    simpa [uq, gq] using haq.2.2.1 n
  have hgp0 : ∀ x, 0 ≤ Real.exp (p x) - 1 := by
    intro x
    have h := Real.one_le_exp_iff.mpr (hp0 x)
    linarith
  have hgpFinite : ∫⁻ x, gp x ∂μ ≠ ∞ := by
    change (∫⁻ x, ENNReal.ofReal (Real.exp (p x) - 1) ∂μ) ≠ ∞
    rw [← ofReal_integral_eq_lintegral_ofReal hpDef (Eventually.of_forall hgp0)]
    exact ENNReal.ofReal_ne_top
  have hgq0 : ∀ x, 0 ≤ 1 - Real.exp (-q x) := by
    intro x
    have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hq0 x))
    linarith
  have hgqFinite : ∫⁻ x, gq x ∂μ ≠ ∞ := by
    change (∫⁻ x, ENNReal.ofReal (1 - Real.exp (-q x)) ∂μ) ≠ ∞
    rw [← ofReal_integral_eq_lintegral_ofReal hqDef (Eventually.of_forall hgq0)]
    exact ENNReal.ofReal_ne_top
  have hSupportVp (n : ℕ) : μ (Function.support (vp n)) < ∞ := by
    have hsub : Function.support (vp n) ⊆ Function.support (SimpleFunc.eapprox gp n) := by
      intro x hx
      change vp n x ≠ 0 at hx
      change SimpleFunc.eapprox gp n x ≠ 0
      intro hz
      simp [vp, hz] at hx
    exact (measure_mono hsub).trans_lt (measure_support_eapprox_lt_top
      (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp hp |>.sub measurable_const))
      (by simpa [gp] using hgpFinite) n)
  have hSupportVq (n : ℕ) : μ (Function.support (vq n)) < ∞ := by
    have hsub : Function.support (vq n) ⊆ Function.support (SimpleFunc.eapprox gq n) := by
      intro x hx
      change vq n x ≠ 0 at hx
      change SimpleFunc.eapprox gq n x ≠ 0
      intro hz
      simp [vq, hz] at hx
    exact (measure_mono hsub).trans_lt (measure_support_eapprox_lt_top
      (ENNReal.measurable_ofReal.comp
        (measurable_const.sub
          (Real.continuous_exp.measurable.comp (measurable_neg.comp hq))))
      (by simpa [gq] using hgqFinite) n)
  have hIntVp (n : ℕ) : Integrable (vp n) μ :=
    integrable_simpleFunc_of_support_lt_top (vp n) (hSupportVp n)
  have hIntVq (n : ℕ) : Integrable (vq n) μ :=
    integrable_simpleFunc_of_support_lt_top (vq n) (hSupportVq n)
  have hSupportS (n : ℕ) : μ (Function.support (s n)) < ∞ := by
    have hsub : Function.support (s n) ⊆
        Function.support (up n) ∪ Function.support (uq n) := by
      intro x hx
      by_contra hnot
      have hnot' : ¬ (up n x ≠ 0 ∨ uq n x ≠ 0) := by
        simpa only [Set.mem_union, Function.mem_support] using hnot
      have hpu : up n x = 0 := by simpa using (not_or.mp hnot').1
      have hqu : uq n x = 0 := by simpa using (not_or.mp hnot').2
      apply hx
      simp [s, hpu, hqu]
    calc
      μ (Function.support (s n)) ≤
          μ (Function.support (up n) ∪ Function.support (uq n)) := measure_mono hsub
      _ ≤ μ (Function.support (up n)) + μ (Function.support (uq n)) := measure_union_le _ _
      _ < ∞ := ENNReal.add_lt_top.mpr ⟨hSupportUp n, hSupportUq n⟩
  have hsFinite (n : ℕ) : ∀ y ∈ (s n).range, y ≠ 0 → μ ((s n) ⁻¹' {y}) < ∞ := by
    intro y hy hyne
    apply (measure_mono ?_).trans_lt (hSupportS n)
    intro x hx
    have hxy : s n x = y := by simpa using hx
    change s n x ≠ 0
    rw [hxy]
    exact hyne
  have hSimple (n : ℕ) := IsLaplacePRM.exponential_formula_simpleFunc hN (s n) (hsFinite n)
  have hUAll : ∀ᵐ ω ∂P, ∀ n, Integrable (up n) (N ω) := by
    rw [ae_all_iff]
    intro n
    have hfiber : ∀ y ∈ (up n).range, y ≠ 0 → μ ((up n) ⁻¹' {y}) < ∞ := by
      intro y hy hyne
      apply (measure_mono ?_).trans_lt (hSupportUp n)
      intro x hx
      have hxy : up n x = y := by simpa using hx
      change up n x ≠ 0
      rw [hxy]
      exact hyne
    exact (IsLaplacePRM.exponential_formula_simpleFunc hN (up n) hfiber).1
  have hQAll : ∀ᵐ ω ∂P, ∀ n, Integrable (uq n) (N ω) := by
    rw [ae_all_iff]
    intro n
    have hfiber : ∀ y ∈ (uq n).range, y ≠ 0 → μ ((uq n) ⁻¹' {y}) < ∞ := by
      intro y hy hyne
      apply (measure_mono ?_).trans_lt (hSupportUq n)
      intro x hx
      have hxy : uq n x = y := by simpa using hx
      change uq n x ≠ 0
      rw [hxy]
      exact hyne
    exact (IsLaplacePRM.exponential_formula_simpleFunc hN (uq n) hfiber).1

  have hApproxSourceEq (n : ℕ) (x : α) :
      Real.exp (s n x) - 1 = vp n x - vq n x := by
    have hpId : Real.exp (up n x) - 1 = vp n x := by
      simpa [up, vp, gp] using happ.2.2.2.2 n x
    have hqId : 1 - Real.exp (-uq n x) = vq n x := by
      simpa [uq, vq, gq] using haq.2.2.2.2 n x
    by_cases hx : 0 ≤ f x
    · have hqzero : q x = 0 := by simp [q, max_eq_right (neg_nonpos.mpr hx)]
      have heqzero : SimpleFunc.eapprox gq n x = 0 := by
        have hle : SimpleFunc.eapprox gq n x ≤ gq x := by
          calc
            SimpleFunc.eapprox gq n x ≤ ⨆ m, SimpleFunc.eapprox gq m x :=
              le_iSup_of_le n le_rfl
            _ = gq x := SimpleFunc.iSup_eapprox_apply
              (ENNReal.measurable_ofReal.comp
                (measurable_const.sub
                  (Real.continuous_exp.measurable.comp (measurable_neg.comp hq)))) x
        simpa [gq, hqzero] using hle
      have hqzero' : uq n x = 0 := by simp [uq, heqzero]
      rw [show s n x = up n x by simp [s, hqzero']]
      have hvqzero : vq n x = 0 := by simp [vq, heqzero]
      rw [hpId, hvqzero]
      simp
    · have hx' : f x < 0 := lt_of_not_ge hx
      have hpzero : p x = 0 := by simp [p, max_eq_right (le_of_lt hx')]
      have heqzero : SimpleFunc.eapprox gp n x = 0 := by
        have hle : SimpleFunc.eapprox gp n x ≤ gp x := by
          calc
            SimpleFunc.eapprox gp n x ≤ ⨆ m, SimpleFunc.eapprox gp m x :=
              le_iSup_of_le n le_rfl
            _ = gp x := SimpleFunc.iSup_eapprox_apply
              (ENNReal.measurable_ofReal.comp
                (Real.continuous_exp.measurable.comp hp |>.sub measurable_const)) x
        simpa [gp, hpzero] using hle
      have hpzero' : up n x = 0 := by simp [up, heqzero]
      have hvpzero : vp n x = 0 := by simp [vp, heqzero]
      rw [show s n x = -uq n x by simp [s, hpzero']]
      rw [hvpzero]
      have hqId' : Real.exp (-uq n x) - 1 = -vq n x := by linarith [hqId]
      rw [hqId']
      ring

  have hIntSource (n : ℕ) :
      ∫ x, Real.exp (s n x) - 1 ∂μ = ∫ x, vp n x ∂μ - ∫ x, vq n x ∂μ := by
    calc
      ∫ x, Real.exp (s n x) - 1 ∂μ = ∫ x, vp n x - vq n x ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall (hApproxSourceEq n)
      _ = _ := integral_sub (hIntVp n) (hIntVq n)
  have hSourceTarget :
      ∫ x, Real.exp (f x) - 1 ∂μ =
        ∫ x, Real.exp (p x) - 1 ∂μ - ∫ x, 1 - Real.exp (-q x) ∂μ := by
    have hpoint (x : α) : Real.exp (f x) - 1 =
        (Real.exp (p x) - 1) - (1 - Real.exp (-q x)) := by
      by_cases hx : 0 ≤ f x
      · simp [p, q, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
      · have hx' : f x < 0 := lt_of_not_ge hx
        simp [p, q, max_eq_right (le_of_lt hx'), max_eq_left (neg_nonneg.mpr (le_of_lt hx'))]
    calc
      ∫ x, Real.exp (f x) - 1 ∂μ =
          ∫ x, (Real.exp (p x) - 1) - (1 - Real.exp (-q x)) ∂μ := by
            apply integral_congr_ae
            exact Eventually.of_forall hpoint
      _ = _ := integral_sub hpDef hqDef
  have hSourceTendsto : Tendsto (fun n => ∫ x, Real.exp (s n x) - 1 ∂μ) atTop
      (𝓝 (∫ x, Real.exp (f x) - 1 ∂μ)) := by
    have hsub := hpSourceConv.sub hqSourceConv
    have hEqSeq : (fun n => ∫ x, Real.exp (s n x) - 1 ∂μ) =
        fun n => (∫ x, vp n x ∂μ) - ∫ x, vq n x ∂μ := by
      funext n
      exact hIntSource n
    rw [hSourceTarget]
    exact hsub.congr' (Eventually.of_forall fun n => congrFun hEqSeq.symm n)

  have hUmeas (n : ℕ) : AEStronglyMeasurable (fun ω => Real.exp
      (∫ x, s n x ∂N ω)) P := (hSimple n).2.1.aestronglyMeasurable
  have hSampleLimit : ∀ᵐ ω ∂P, Tendsto
      (fun n => Real.exp (∫ x, s n x ∂N ω)) atTop
      (𝓝 (Real.exp (∫ x, f x ∂N ω))) := by
    filter_upwards [hpSampleConv, hqSampleConv, hpSample, hqSample, hUAll, hQAll]
      with ω hpLim hqLim hpω hqω huω hqApproxω
    have hIntegralSeq : Tendsto (fun n => ∫ x, s n x ∂N ω) atTop
        (𝓝 (∫ x, f x ∂N ω)) := by
      have hlim := hpLim.sub hqLim
      have hsub (n : ℕ) : ∫ x, s n x ∂N ω =
          (∫ x, up n x ∂N ω) - ∫ x, uq n x ∂N ω := by
        change (∫ x, up n x - uq n x ∂N ω) = _
        exact integral_sub (huω n) (hqApproxω n)
      have htarget : ∫ x, f x ∂N ω =
          (∫ x, p x ∂N ω) - ∫ x, q x ∂N ω := by
        rw [← integral_sub hpω hqω]
        exact integral_congr_ae (Eventually.of_forall fun x => (congrFun hdecomp x).symm)
      rw [htarget]
      exact hlim.congr' (Eventually.of_forall fun n => (hsub n).symm)
    exact Real.continuous_exp.continuousAt.tendsto.comp hIntegralSeq

  have hBound : ∀ᵐ ω ∂P, ∀ n,
      ‖Real.exp (∫ x, s n x ∂N ω)‖ ≤ Real.exp (∫ x, p x ∂N ω) := by
    filter_upwards [hpSample, hqSample, hUAll, hQAll, hpSampleConv] with
      ω hpω hqω huω hqω' _
    have huLe (n : ℕ) (x : α) : up n x ≤ p x := by
      have hd0 : 0 ≤ Real.exp (p x) - 1 := by
        have h := Real.one_le_exp_iff.mpr (hp0 x)
        linarith
      have hle : SimpleFunc.eapprox gp n x ≤ gp x := by
        calc
          SimpleFunc.eapprox gp n x ≤ ⨆ m, SimpleFunc.eapprox gp m x :=
            le_iSup_of_le n le_rfl
          _ = gp x := SimpleFunc.iSup_eapprox_apply
            (ENNReal.measurable_ofReal.comp
              (Real.continuous_exp.measurable.comp hp |>.sub measurable_const)) x
      have hreal := ENNReal.toReal_mono (by simp [gp]) hle
      rw [ENNReal.toReal_ofReal hd0] at hreal
      change Real.log (1 + (SimpleFunc.eapprox gp n x).toReal) ≤ p x
      apply (Real.log_le_iff_le_exp (by positivity)).2
      linarith
    intro n
    have hIntLE : ∫ x, s n x ∂N ω ≤ ∫ x, p x ∂N ω := by
      have hEq : ∫ x, s n x ∂N ω =
          (∫ x, up n x ∂N ω) - ∫ x, uq n x ∂N ω := by
        change (∫ x, up n x - uq n x ∂N ω) = _
        exact integral_sub (huω n) (hqω' n)
      rw [hEq]
      have hmono := integral_mono (huω n) hpω (huLe n)
      have hqnonneg : 0 ≤ ∫ x, uq n x ∂N ω :=
        integral_nonneg (fun x => haq.2.2.2.1 n x)
      linarith
    calc
      ‖Real.exp (∫ x, s n x ∂N ω)‖ = Real.exp (∫ x, s n x ∂N ω) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      _ ≤ Real.exp (∫ x, p x ∂N ω) := Real.exp_le_exp.mpr hIntLE

  have hFmeas : AEMeasurable (fun ω => Real.exp (∫ x, f x ∂N ω)) P :=
    aemeasurable_of_tendsto_metrizable_ae atTop
      (fun n => (hUmeas n).aemeasurable) hSampleLimit
  have hBoundInt : Integrable (fun ω => Real.exp (∫ x, p x ∂N ω)) P := hPos.2.1
  have hLimitBound : ∀ᵐ ω ∂P,
      ‖Real.exp (∫ x, f x ∂N ω)‖ ≤ Real.exp (∫ x, p x ∂N ω) := by
    filter_upwards [hpSample, hqSample] with ω hpω hqω
    have hle : ∫ x, f x ∂N ω ≤ ∫ x, p x ∂N ω := by
      rw [show (∫ x, f x ∂N ω) = ∫ x, p x - q x ∂N ω by
        exact integral_congr_ae (Eventually.of_forall fun x => (congrFun hdecomp x).symm)]
      rw [integral_sub hpω hqω]
      have hqnonneg : 0 ≤ ∫ x, q x ∂N ω := integral_nonneg (fun x => hq0 x)
      linarith
    calc
      ‖Real.exp (∫ x, f x ∂N ω)‖ = Real.exp (∫ x, f x ∂N ω) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      _ ≤ Real.exp (∫ x, p x ∂N ω) := Real.exp_le_exp.mpr hle
  have hFint : Integrable (fun ω => Real.exp (∫ x, f x ∂N ω)) P := by
    refine Integrable.mono hBoundInt hFmeas.aestronglyMeasurable ?_
    filter_upwards [hLimitBound] with ω hω
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using hω
  have hBoundEach (n : ℕ) : ∀ᵐ ω ∂P,
      ‖Real.exp (∫ x, s n x ∂N ω)‖ ≤ Real.exp (∫ x, p x ∂N ω) := by
    filter_upwards [hBound] with ω hω
    exact hω n
  have hDominated := tendsto_integral_of_dominated_convergence
    (fun ω => Real.exp (∫ x, p x ∂N ω))
    hUmeas hBoundInt hBoundEach hSampleLimit
  have hSimpleMean (n : ℕ) :
      ∫ ω, Real.exp (∫ x, s n x ∂N ω) ∂P =
        Real.exp (∫ x, Real.exp (s n x) - 1 ∂μ) := (hSimple n).2.2
  have hExpSource : Tendsto (fun n => Real.exp
      (∫ x, Real.exp (s n x) - 1 ∂μ)) atTop
      (𝓝 (Real.exp (∫ x, Real.exp (f x) - 1 ∂μ))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hSourceTendsto
  have hIntSeq : Tendsto (fun n => Real.exp
      (∫ x, Real.exp (s n x) - 1 ∂μ)) atTop
      (𝓝 (∫ ω, Real.exp (∫ x, f x ∂N ω) ∂P)) :=
    hDominated.congr' (Eventually.of_forall fun n => hSimpleMean n)
  have hFinal := tendsto_nhds_unique hIntSeq hExpSource
  exact ⟨hfSample, hFint, hFinal⟩

end LISPowerLaw.Proofs.PoissonRM

end
