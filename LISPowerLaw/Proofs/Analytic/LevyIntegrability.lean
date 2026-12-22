module

public import Mathlib
public import LISPowerLaw.Frozen.D30_PhiS
public import LISPowerLaw.Frozen.D32_PhiGamma
public import LISPowerLaw.Proofs.LambdaLower.Integrability

/-! Integrability of the unweighted Lévy integrand. -/

@[expose] public section

noncomputable section

namespace LISPowerLaw.Proofs.Analytic

open MeasureTheory Set Real
open Filter
open Topology

/-- The Lévy integrand is integrable throughout its natural parameter range. -/
theorem integrableOn_levyIntegrand (q : ℝ) (hq : -(1 / 2 : ℝ) < q) :
    IntegrableOn (fun x => (1 - Real.exp (-(q * x))) *
      (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3))) (Set.Ioi 0) := by
  let p : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let w : ℝ → ℝ := fun x =>
    (Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
      (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x
  let f : ℝ → ℝ := fun x => (1 - Real.exp (-(q * x))) * w x *
      (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3))
  have hfun : f = LISPowerLaw.Proofs.LambdaLower.phiSIntegrand p q := by
    funext x
    dsimp [f, w, LISPowerLaw.Proofs.LambdaLower.phiSIntegrand]
    ring_nf
  have hf : IntegrableOn f (Ioi 0) := by
    rw [hfun]
    exact LISPowerLaw.Proofs.LambdaLower.phiS_integrand_integrableOn_Ioi p ⟨q, hq⟩
  have hp : 0 < (p : ℝ) := p.2.1
  have hf' : IntegrableOn (fun x => ‖f x‖ / (p : ℝ)) (Ioi 0) := by
    change Integrable (fun x => ‖f x‖ / (p : ℝ)) (volume.restrict (Ioi 0))
    convert hf.norm.const_mul ((p : ℝ)⁻¹) using 1
    · funext x
      rw [div_eq_mul_inv]
      ring
  apply hf'.mono' ?_ ?_
  · apply (show Measurable (fun x : ℝ => (1 - Real.exp (-(q * x))) *
        (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3))) from ?_).aestronglyMeasurable
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hw := LISPowerLaw.Proofs.LambdaLower.phiS_weight_ge_p p hx
    have hw0 := LISPowerLaw.Proofs.LambdaLower.phiS_weight_bounds p hx
    have hk : 0 ≤ 2 * Real.exp x /
        Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) := by positivity
    have hrepr : f x = (1 - Real.exp (-(q * x))) * w x *
        (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) := rfl
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
    have hn : ‖f x‖ = |1 - Real.exp (-(q * x))| * w x *
        (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) := by
      rw [Real.norm_eq_abs, hrepr, abs_mul, abs_mul, abs_of_nonneg hw0.1,
        abs_of_nonneg hk]
    have hscalar : 0 ≤ |1 - Real.exp (-(q * x))| := abs_nonneg _
    have hweight : (p : ℝ) ≤ w x := hw
    have hinv : 0 < (p : ℝ)⁻¹ := inv_pos.mpr hp
    have hmul : 1 ≤ (p : ℝ)⁻¹ * w x := by
      calc
        1 = (p : ℝ)⁻¹ * (p : ℝ) := by field_simp
        _ ≤ (p : ℝ)⁻¹ * w x := mul_le_mul_of_nonneg_left hweight hinv.le
    calc
      |1 - Real.exp (-(q * x))| *
          (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) ≤
          |1 - Real.exp (-(q * x))| * ((p : ℝ)⁻¹ * w x) *
          (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) := by
            have h := mul_le_mul_of_nonneg_left hmul hscalar
            nlinarith [mul_le_mul_of_nonneg_right h (le_of_lt hinv)]
      _ = ‖f x‖ / (p : ℝ) := by
        rw [hn, div_eq_mul_inv]
        ring

/-- The `q = 0` case of the Lévy exponent identity has two zero sides. -/
theorem integral_levyIntegrand_eq_phiGamma_zero :
    ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-(0 * x))) *
      (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) =
        PhiGamma ⟨0, by norm_num⟩ := by
  simp [PhiGamma]

/-- The Lévy density is integrable above the killing threshold. -/
theorem integrableOn_levyDensity_Ioi_log_two :
    IntegrableOn (fun x =>
      2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3))
      (Set.Ioi (Real.log 2)) := by
  let ν : ℝ → ℝ := fun x =>
    2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)
  have hlog0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hmeas : Measurable ν := by
    dsimp [ν]
    fun_prop
  have hcompact : IntegrableOn ν (Ioc (Real.log 2) 1) := by
    let C : ℝ := 2 * Real.exp 1 /
      Real.sqrt (2 * Real.pi * (Real.log 2) ^ 3)
    have hdenpos : 0 < Real.sqrt (2 * Real.pi * (Real.log 2) ^ 3) := by positivity
    have hC : 0 < C := by positivity
    apply Measure.integrableOn_of_bounded (s := Ioc (Real.log 2) 1) (by finiteness)
      hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le hlog0 hx.1.le
    have hexp : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hx.2
    have hbase : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
    have hpow : (Real.log 2) ^ 3 ≤ (Real.exp x - 1) ^ 3 := by
      exact pow_le_pow_left₀ (by linarith) (le_trans hx.1.le hbase) 3
    have hden : 2 * Real.pi * (Real.log 2) ^ 3 ≤
        2 * Real.pi * (Real.exp x - 1) ^ 3 := by
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    have hroot : Real.sqrt (2 * Real.pi * (Real.log 2) ^ 3) ≤
        Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) := Real.sqrt_le_sqrt hden
    have hbpos : 0 < Real.exp x - 1 := lt_of_lt_of_le hx0 hbase
    have hden' : 0 < Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) := by positivity
    have hfrac : ν x ≤ C := by
      dsimp [ν, C]
      exact div_le_div₀ (by positivity) (by nlinarith) hdenpos hroot
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ν x)]
    exact hfrac
  have htail : IntegrableOn ν (Ioi 1) := by
    have hexp : IntegrableOn (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x)) (Ioi 1) :=
      integrableOn_exp_mul_Ioi (by norm_num) 1
    let C : ℝ := 2 / Real.sqrt (2 * Real.pi * (1 - Real.exp (-1)) ^ 3)
    have hmajor : IntegrableOn (fun x : ℝ => C * Real.exp (-(1 / 2 : ℝ) * x)) (Ioi 1) :=
      hexp.const_mul C
    have hν : AEStronglyMeasurable ν (volume.restrict (Ioi 1)) :=
      hmeas.aestronglyMeasurable.restrict
    apply hmajor.mono' hν
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hb := LISPowerLaw.Proofs.LambdaLower.phiS_density_le_tail hx.le
    have hνpos : 0 ≤ ν x := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hνpos]
    change 2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) ≤
      (2 / Real.sqrt (2 * Real.pi * (1 - Real.exp (-1)) ^ 3)) *
        Real.exp (-(1 / 2 : ℝ) * x)
    rw [show -(1 / 2 : ℝ) * x = -x / 2 by ring]
    exact hb
  rw [← Ioc_union_Ioi_eq_Ioi hlog1]
  exact hcompact.union htail

/-- The finite mass of the Lévy density above `log 2`. -/
theorem integral_levyDensity_Ioi_log_two :
    ∫ x in Set.Ioi (Real.log 2),
      2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) =
        2 * Real.sqrt (2 / Real.pi) := by
  let A : ℝ := 2 * Real.pi
  let F : ℝ → ℝ := fun x => (-4 / Real.sqrt A) *
    (Real.sqrt (Real.exp x - 1))⁻¹
  have hA : 0 < A := by positivity
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hderiv : ∀ x ∈ Set.Ici (Real.log 2),
      HasDerivAt F (2 * Real.exp x /
        Real.sqrt (A * (Real.exp x - 1) ^ 3)) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx
    have hu : 0 < Real.exp x - 1 := by
      have h := Real.add_one_le_exp x
      linarith
    have hs : Real.sqrt (Real.exp x - 1) ≠ 0 := (Real.sqrt_pos.2 hu).ne'
    have hroot : Real.sqrt (Real.exp x - 1) ^ 3 =
        Real.sqrt ((Real.exp x - 1) ^ 3) := by
      calc
        Real.sqrt (Real.exp x - 1) ^ 3 =
            Real.sqrt (Real.exp x - 1) * Real.sqrt (Real.exp x - 1) ^ 2 := by ring
        _ = Real.sqrt (Real.exp x - 1) * (Real.exp x - 1) := by
              rw [Real.sq_sqrt hu.le]
        _ = Real.sqrt ((Real.exp x - 1) ^ 3) := by
              rw [show (Real.exp x - 1) ^ 3 =
                (Real.exp x - 1) * (Real.exp x - 1) ^ 2 by ring,
                Real.sqrt_mul hu.le, Real.sqrt_sq_eq_abs, abs_of_pos hu]
    have hrootA : Real.sqrt A * Real.sqrt (Real.exp x - 1) ^ 3 =
        Real.sqrt (A * (Real.exp x - 1) ^ 3) := by
      calc
        Real.sqrt A * Real.sqrt (Real.exp x - 1) ^ 3 =
            Real.sqrt A * Real.sqrt ((Real.exp x - 1) ^ 3) := by rw [hroot]
        _ = Real.sqrt (A * (Real.exp x - 1) ^ 3) := (Real.sqrt_mul hA.le _).symm
    have hbase := (hasDerivAt_exp x).sub_const (1 : ℝ)
    have hsqrt := hbase.sqrt hu.ne'
    have hinv := hsqrt.inv hs
    have hF := hinv.const_mul (-4 / Real.sqrt A)
    convert hF using 1
    · rw [← hrootA]
      field_simp [hs, hA.ne']
      ring_nf
  have hcont : ContinuousWithinAt F (Set.Ici (Real.log 2)) (Real.log 2) := by
    exact (hderiv (Real.log 2) (le_rfl)).continuousAt.continuousWithinAt
  have huTop : Tendsto (fun x : ℝ => Real.exp x - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_exp_atTop
  have hsTop : Tendsto (fun x : ℝ => Real.sqrt (Real.exp x - 1)) atTop atTop := by
    have hsqrt : Tendsto Real.sqrt atTop atTop := tendsto_sqrt_atTop
    exact hsqrt.comp huTop
  have hinvTop : Tendsto (fun x : ℝ => (Real.sqrt (Real.exp x - 1))⁻¹)
      atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp hsTop
  have hFTop : Tendsto F atTop (𝓝 0) := by
    simpa [F] using hinvTop.const_mul (-4 / Real.sqrt A)
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto hcont
    (fun x hx => hderiv x (le_of_lt hx))
    (by
      have h := integrableOn_levyDensity_Ioi_log_two
      simpa [A] using h) hFTop
  rw [hint]
  have hlog : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hFval : F (Real.log 2) = -4 / Real.sqrt A := by
    norm_num [F, hlog, A]
  rw [hFval]
  dsimp [A]
  ring_nf
  rw [Real.sqrt_mul (le_of_lt Real.pi_pos),
    Real.sqrt_mul (inv_nonneg.mpr Real.pi_pos.le), Real.sqrt_inv]
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
  nlinarith [hs2]

end LISPowerLaw.Proofs.Analytic

end
