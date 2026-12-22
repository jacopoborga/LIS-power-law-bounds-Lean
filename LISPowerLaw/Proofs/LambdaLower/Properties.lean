module

public import Mathlib
public import LISPowerLaw.Frozen.D30_PhiS
public import LISPowerLaw.Proofs.LambdaLower.Integrability

/-! Basic identities and order properties of `PhiS`. -/

@[expose] public section

noncomputable section

namespace LISPowerLaw.Proofs.LambdaLower

open MeasureTheory Set Real

/-- Rewrite `PhiS` using the named integrand. -/
theorem phiS_eq_integral (p : Set.Ioo (0 : ℝ) 1) (q : Set.Ioi (-(1 / 2 : ℝ))) :
    PhiS p q = ∫ x in Ioi (0 : ℝ), phiSIntegrand p q x := by
  unfold PhiS phiSIntegrand
  congr 1
  funext x
  ring_nf

/-- The Laplace exponent vanishes at zero. -/
theorem phiS_zero (p : Set.Ioo (0 : ℝ) 1) : PhiS p ⟨0, by norm_num⟩ = 0 := by
  simp [PhiS]

/-- Pointwise monotonicity of the integrand in its Laplace parameter. -/
theorem phiS_integrand_mono (p : Set.Ioo (0 : ℝ) 1) {q q' x : ℝ}
    (hx : 0 < x) (hqq : q ≤ q') :
    phiSIntegrand p q x ≤ phiSIntegrand p q' x := by
  have harg : -q' * x ≤ -q * x := by nlinarith
  have hexp : Real.exp (-q' * x) ≤ Real.exp (-q * x) :=
    Real.exp_le_exp.mpr harg
  have hscalar : 1 - Real.exp (-q * x) ≤ 1 - Real.exp (-q' * x) := by linarith
  have hw := phiS_weight_bounds p hx
  have hbase : 0 < Real.exp x - 1 := by nlinarith [Real.add_one_le_exp x]
  have hden : 0 < Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) := by positivity
  have hk : 0 ≤ 2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) :=
    div_nonneg (by positivity) hden.le
  unfold phiSIntegrand
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hscalar hw.1) hk

/-- At a nonpositive parameter, the integrand is pointwise nonpositive. -/
theorem phiS_integrand_nonpos (p : Set.Ioo (0 : ℝ) 1) {q x : ℝ}
    (hx : 0 < x) (hq : q ≤ 0) : phiSIntegrand p q x ≤ 0 := by
  have harg : 0 ≤ -q * x := mul_nonneg (by linarith) hx.le
  have hexp : 1 ≤ Real.exp (-q * x) := Real.one_le_exp harg
  have hscalar : 1 - Real.exp (-q * x) ≤ 0 := by linarith
  have hw := phiS_weight_bounds p hx
  have hbase : 0 < Real.exp x - 1 := by nlinarith [Real.add_one_le_exp x]
  have hden : 0 < Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) := by positivity
  have hk : 0 ≤ 2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) :=
    div_nonneg (by positivity) hden.le
  unfold phiSIntegrand
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hscalar hw.1) hk

/-- `PhiS` is strictly increasing on its domain. -/
theorem phiS_strictMono (p : Set.Ioo (0 : ℝ) 1)
    {q q' : Set.Ioi (-(1 / 2 : ℝ))} (hqq : (q : ℝ) < q') :
    PhiS p q < PhiS p q' := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let d : ℝ → ℝ := fun x => phiSIntegrand p q' x - phiSIntegrand p q x
  have hqint : Integrable (phiSIntegrand p q) μ := by
    exact phiS_integrand_integrableOn_Ioi p q
  have hq'int : Integrable (phiSIntegrand p q') μ := by
    exact phiS_integrand_integrableOn_Ioi p q'
  have hdint : Integrable d μ := by
    dsimp [d]
    exact hq'int.sub hqint
  have hpoint : ∀ x ∈ Ioi (0 : ℝ), 0 < d x := by
    intro x hx
    have hxpos : 0 < x := hx
    have harg : -((q' : ℝ) * x) < -((q : ℝ) * x) := by
      nlinarith
    have hexp : Real.exp (-((q' : ℝ) * x)) < Real.exp (-((q : ℝ) * x)) :=
      Real.exp_lt_exp.mpr harg
    have hwpos := phiS_weight_pos p hxpos
    have hbase : 0 < Real.exp x - 1 := by
      nlinarith [Real.add_one_le_exp x]
    have hkpos : 0 < 2 * Real.exp x /
        Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) := by positivity
    have hrepr : d x =
        (Real.exp (-((q : ℝ) * x)) - Real.exp (-((q' : ℝ) * x))) *
          ((Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
            (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x) *
          (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) := by
      dsimp [d, phiSIntegrand]
      ring_nf
    rw [hrepr]
    exact mul_pos (mul_pos (sub_pos.mpr hexp) hwpos) hkpos
  have hnonneg : 0 ≤ᵐ[μ] d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (hpoint x hx).le
  have hsupport : Ioo (1 : ℝ) 2 ⊆ Function.support d := by
    intro x hx
    change d x ≠ 0
    have hxIoi : x ∈ Ioi (0 : ℝ) := by
      change 0 < x
      linarith [hx.1]
    exact ne_of_gt (hpoint x hxIoi)
  have hdomain : Ioo (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := by
    intro x hx
    change 0 < x
    linarith [hx.1]
  have hinterval : 0 < μ (Ioo (1 : ℝ) 2) := by
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hdomain]
    rw [Real.volume_Ioo]
    norm_num
  have hmeasure : 0 < μ (Function.support d) := by
    exact lt_of_lt_of_le hinterval (measure_mono hsupport)
  have hposint : 0 < ∫ x, d x ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae hnonneg hdint).2 hmeasure
  have hsub : (∫ x, d x ∂μ) =
      (∫ x, phiSIntegrand p q' x ∂μ) - (∫ x, phiSIntegrand p q x ∂μ) := by
    dsimp [d]
    exact integral_sub hq'int hqint
  rw [phiS_eq_integral, phiS_eq_integral]
  change (∫ x, phiSIntegrand p q x ∂μ) < (∫ x, phiSIntegrand p q' x ∂μ)
  linarith [hsub, hposint]

/-- `PhiS` is continuous on every compact subinterval of `(-1/2, 0]`. -/
theorem phiS_continuousOn_Icc (p : Set.Ioo (0 : ℝ) 1) {a : ℝ}
    (ha : -(1 / 2 : ℝ) < a) (ha0 : a ≤ 0) :
    Continuous (fun q : Set.Icc a 0 =>
      PhiS p ⟨(q : ℝ), lt_of_lt_of_le ha q.2.1⟩) := by
  apply continuous_iff_continuousAt.mpr
  intro q₀
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : Set.Icc a 0 → ℝ → ℝ := fun q x => phiSIntegrand p q x
  let bound : ℝ → ℝ := fun x => |phiSIntegrand p a x|
  have hboundInt : Integrable bound μ := by
    have h := (phiS_integrand_integrableOn_Ioi p ⟨a, ha⟩).norm
    simpa [bound, μ, Real.norm_eq_abs] using h
  have hFmeas : ∀ᶠ q in nhds q₀, AEStronglyMeasurable (F q) μ := by
    filter_upwards [] with q
    exact (phiSIntegrand_aestronglyMeasurable p q).restrict
  have hbound : ∀ᶠ q in nhds q₀, ∀ᵐ x ∂μ, ‖F q x‖ ≤ bound x := by
    filter_upwards [] with q
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxpos : 0 < x := hx
    have hqnonpos : (q : ℝ) ≤ 0 := q.2.2
    have hanonpos : a ≤ 0 := ha0
    have hmono := phiS_integrand_mono p hxpos q.2.1
    have hqnon := phiS_integrand_nonpos p hxpos hqnonpos
    have hanon := phiS_integrand_nonpos p hxpos hanonpos
    simp only [Real.norm_eq_abs, F, bound, abs_of_nonpos hqnon, abs_of_nonpos hanon]
    exact neg_le_neg hmono
  have hlim : ∀ᵐ x ∂μ,
      Filter.Tendsto (fun q : Set.Icc a 0 => F q x) (nhds q₀) (nhds (F q₀ x)) := by
    filter_upwards [] with x
    have hcont : Continuous (fun q : Set.Icc a 0 => F q x) := by
      unfold F phiSIntegrand
      fun_prop
    exact hcont.continuousAt.tendsto
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (F := F) (f := F q₀) (bound := bound) hFmeas hbound hboundInt hlim
  have hEq : ∀ q : Set.Icc a 0,
      PhiS p ⟨(q : ℝ), lt_of_lt_of_le ha q.2.1⟩ = ∫ x, F q x ∂μ := by
    intro q
    simpa [F, μ] using (phiS_eq_integral p ⟨(q : ℝ), lt_of_lt_of_le ha q.2.1⟩)
  change Filter.Tendsto
    (fun q : Set.Icc a 0 => PhiS p ⟨(q : ℝ), lt_of_lt_of_le ha q.2.1⟩)
    (nhds q₀)
    (nhds (PhiS p ⟨(q₀ : ℝ), lt_of_lt_of_le ha q₀.2.1⟩))
  simpa only [hEq] using hDCT

/-- On a long tail interval, parameters close to `-1/2` make the integrand uniformly
negative by a fixed amount. -/
theorem phiS_integrand_le_tail_constant (p : Set.Ioo (0 : ℝ) 1) {M x : ℝ}
    (hM : 3 ≤ M) (hx : 3 ≤ x) (hxM : x ≤ M) :
    phiSIntegrand p (-(1 / 2 : ℝ) + 1 / (4 * M)) x ≤
      -((p : ℝ) * (Real.exp (-(1 / 4 : ℝ)) / Real.sqrt (2 * Real.pi))) := by
  let q₀ : ℝ := -(1 / 2 : ℝ) + 1 / (4 * M)
  have hMpos : 0 < M := by linarith
  have hxpos : 0 < x := by linarith
  have harg : -q₀ * x ≥ x / 2 - 1 / 4 := by
    have hfrac : x / (4 * M) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity : 0 < 4 * M)]
      nlinarith
    rw [show -q₀ * x = x / 2 - x / (4 * M) by
      dsimp [q₀]
      field_simp [ne_of_gt hMpos]
      ring]
    linarith
  have hExp : Real.exp (x / 2 - 1 / 4) ≤ Real.exp (-q₀ * x) :=
    Real.exp_le_exp.mpr harg
  have hexpTwo : 2 ≤ Real.exp (-q₀ * x) := by
    have hsmall : (5 / 4 : ℝ) ≤ x / 2 - 1 / 4 := by nlinarith
    have htwo : 2 ≤ Real.exp (5 / 4 : ℝ) := by
      nlinarith [Real.add_one_le_exp (5 / 4 : ℝ)]
    exact htwo.trans (Real.exp_le_exp.mpr hsmall |>.trans hExp)
  have hidentity : Real.exp (x / 2 - 1 / 4) =
      Real.exp (-(1 / 4 : ℝ)) * Real.exp (x / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hge : Real.exp (-(1 / 4 : ℝ)) * Real.exp (x / 2) ≤ Real.exp (-q₀ * x) := by
    rw [← hidentity]
    exact hExp
  have hfactor :
      (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ)) * Real.exp (x / 2) ≤
        Real.exp (-q₀ * x) - 1 := by
    calc
      _ = (1 / 2 : ℝ) * (Real.exp (-(1 / 4 : ℝ)) * Real.exp (x / 2)) := by ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (-q₀ * x) :=
        mul_le_mul_of_nonneg_left hge (by norm_num)
      _ ≤ Real.exp (-q₀ * x) - 1 := by linarith [hexpTwo]
  have hw := phiS_weight_ge_p p hxpos
  have hk := phiS_density_ge_tail hxpos
  have hprod :
      (p : ℝ) * (Real.exp (-(1 / 4 : ℝ)) / Real.sqrt (2 * Real.pi)) ≤
        (Real.exp (-q₀ * x) - 1) *
          ((Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
            (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x) *
          (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) := by
    have hexp : Real.exp (x / 2) * Real.exp (-x / 2) = 1 := by
      calc
        Real.exp (x / 2) * Real.exp (-x / 2) =
            Real.exp (x / 2 + -x / 2) := (Real.exp_add _ _).symm
        _ = Real.exp 0 := by congr 1; ring
        _ = 1 := Real.exp_zero
    have hconst :
        (p : ℝ) * (Real.exp (-(1 / 4 : ℝ)) / Real.sqrt (2 * Real.pi)) =
          ((1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ)) * Real.exp (x / 2)) *
            (p : ℝ) * ((2 / Real.sqrt (2 * Real.pi)) * Real.exp (-x / 2)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      field_simp [Real.sqrt_ne_zero'.2 (by positivity)]
      rw [show -(x / 2) = -x / 2 by ring]
      calc
        (p : ℝ) = (p : ℝ) * 1 := by ring
        _ = (p : ℝ) * (Real.exp (x / 2) * Real.exp (-x / 2)) := by rw [hexp]
        _ = _ := by ring
    calc
      _ = ((1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ)) * Real.exp (x / 2)) *
          (p : ℝ) * ((2 / Real.sqrt (2 * Real.pi)) * Real.exp (-x / 2)) := hconst
      _ ≤ _ := by
        have hp : 0 ≤ (p : ℝ) := p.2.1.le
        have hy : 0 ≤ Real.exp (-q₀ * x) - 1 := by linarith [hexpTwo]
        have hwpos : 0 ≤ (Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
            (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x :=
          le_trans hp hw
        have hb : 0 ≤ (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ)) * Real.exp (x / 2) := by
          positivity
        have hc : 0 ≤ (2 / Real.sqrt (2 * Real.pi)) * Real.exp (-x / 2) := by
          positivity
        calc
          _ ≤ (Real.exp (-q₀ * x) - 1) * (p : ℝ) *
              ((2 / Real.sqrt (2 * Real.pi)) * Real.exp (-x / 2)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hfactor hp) hc
          _ ≤ (Real.exp (-q₀ * x) - 1) *
              ((Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
                (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x) *
              ((2 / Real.sqrt (2 * Real.pi)) * Real.exp (-x / 2)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hw hy) hc
          _ ≤ (Real.exp (-q₀ * x) - 1) *
              ((Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
                (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x) *
              (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) :=
            mul_le_mul_of_nonneg_left hk (mul_nonneg hy hwpos)
  change (1 - Real.exp (-q₀ * x)) *
      ((Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
        (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x) *
      (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) ≤
    -((p : ℝ) * (Real.exp (-(1 / 4 : ℝ)) / Real.sqrt (2 * Real.pi)) )
  have hrepr : 1 - Real.exp (-q₀ * x) = -(Real.exp (-q₀ * x) - 1) := by ring
  rw [hrepr]
  calc
    -(Real.exp (-q₀ * x) - 1) *
        ((Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
          (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x) *
        (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) =
        -((Real.exp (-q₀ * x) - 1) *
          ((Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
            (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x) *
          (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3))) := by ring
    _ ≤ -((p : ℝ) * (Real.exp (-(1 / 4 : ℝ)) / Real.sqrt (2 * Real.pi))) :=
      neg_le_neg hprod

end LISPowerLaw.Proofs.LambdaLower

end

end
