module

public import Mathlib
public import LISPowerLaw.Frozen.D30_PhiS
public import LISPowerLaw.Proofs.LambdaLower.Bounds

/-! Integrability estimates for the integrand defining `PhiS`. -/

@[expose] public section

noncomputable section

namespace LISPowerLaw.Proofs.LambdaLower

open MeasureTheory Set Real

/-- The integrand in the definition of `PhiS`, as a function of the integration variable. -/
def phiSIntegrand (p : Set.Ioo (0 : ℝ) 1) (q : ℝ) (x : ℝ) : ℝ :=
  (1 - Real.exp (-q * x)) *
    ((Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
      (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x) *
    (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3))

/-- Measurability of the defining integrand. -/
theorem phiSIntegrand_aestronglyMeasurable (p : Set.Ioo (0 : ℝ) 1) (q : ℝ) :
    AEStronglyMeasurable (phiSIntegrand p q) volume := by
  apply (show Measurable (phiSIntegrand p q) from ?_).aestronglyMeasurable
  unfold phiSIntegrand
  measurability

/-- The integrand is integrable near zero on any interval where the exponential difference
is in its linear regime. -/
theorem phiS_integrand_integrableOn_Ioc_of_small (p : Set.Ioo (0 : ℝ) 1) (q δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hqδ : |q| * δ ≤ 1) :
    IntegrableOn (phiSIntegrand p q) (Ioc 0 δ) := by
  let C : ℝ := 4 * |q| * Real.exp 1 / Real.sqrt (2 * Real.pi)
  have hsqrt_repr : ∀ x ∈ Ioc (0 : ℝ) δ, 1 / Real.sqrt x = x ^ (-(1 / 2 : ℝ)) := by
    intro x hx
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hx.1.le]
    norm_num [one_div]
  have hrpow : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Ioo 0 δ) := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff hδ]
    norm_num
  have hrpowIoc : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Ioc 0 δ) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hrpow
  have hinvSqrt : IntegrableOn (fun x : ℝ => 1 / Real.sqrt x) (Ioc 0 δ) := by
    refine IntegrableOn.congr_fun ?_ (fun x hx => (hsqrt_repr x hx).symm) measurableSet_Ioc
    exact hrpowIoc
  have hmajorant : IntegrableOn (fun x : ℝ => C / Real.sqrt x) (Ioc 0 δ) := by
    simpa [IntegrableOn, div_eq_mul_inv, mul_comm] using hinvSqrt.const_mul C
  have hf_meas := phiSIntegrand_aestronglyMeasurable p q
  have hbound : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) δ)),
      ‖phiSIntegrand p q x‖ ≤ C / Real.sqrt x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hqx : |q * x| ≤ 1 := by
      rw [abs_mul, abs_of_pos hx.1]
      exact (mul_le_mul_of_nonneg_left hx.2 (abs_nonneg q)).trans hqδ
    have hpoint := phiS_integrand_norm_le_inv_sqrt (p := p) hx.1
      (le_trans hx.2 hδ1) hqx
    have hw := phiS_weight_bounds p hx.1
    have hxpos : 0 < x := hx.1
    have hbase : 0 < Real.exp x - 1 := by
      nlinarith [Real.add_one_le_exp x]
    have hdenpos : 0 ≤ Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) := by
      positivity
    have hkpos : 0 ≤ (2 * Real.exp x) / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) := by
      positivity
    simpa [phiSIntegrand, C, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hw.1, abs_of_nonneg hkpos, abs_of_nonneg hdenpos] using hpoint
  exact hmajorant.mono' hf_meas.restrict hbound

/-- Away from zero the integrand is bounded on the compact interval `[δ,1]`. -/
theorem phiS_integrand_integrableOn_Ioc_of_away (p : Set.Ioo (0 : ℝ) 1) (q δ : ℝ)
    (hδ : 0 < δ) :
    IntegrableOn (phiSIntegrand p q) (Ioc δ 1) := by
  let C : ℝ := 2 * Real.exp 1 / Real.sqrt (2 * Real.pi)
  let M : ℝ := (1 + Real.exp |q|) * (C / (δ * Real.sqrt δ))
  have hδroot : 0 < δ * Real.sqrt δ := by positivity
  have hC : 0 < C := by positivity
  have hf_meas := phiSIntegrand_aestronglyMeasurable p q
  apply Measure.integrableOn_of_bounded (s := Ioc δ 1) (by finiteness) hf_meas
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hxδ : δ ≤ x := hx.1.le
  have hx1 : x ≤ 1 := hx.2
  have hxpos : 0 < x := lt_of_lt_of_le hδ hxδ
  have hw := phiS_weight_bounds p hxpos
  have hk := phiS_density_le_near_zero hxpos hx1
  have hden : δ * Real.sqrt δ ≤ x * Real.sqrt x := by
    gcongr
  have hkbound :
      2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) ≤
        C / (δ * Real.sqrt δ) := by
    calc
      _ ≤ C / (x * Real.sqrt x) := by simpa [C] using hk
      _ ≤ C / (δ * Real.sqrt δ) :=
        div_le_div₀ (le_of_lt hC) le_rfl hδroot hden
  have harg : -q * x ≤ |q| := by
    calc
      -q * x ≤ |q| * x := by
        exact mul_le_mul_of_nonneg_right (neg_le_abs q) (le_of_lt hxpos)
      _ ≤ |q| := mul_le_of_le_one_right (abs_nonneg q) hx1
  have hexp : Real.exp (-q * x) ≤ Real.exp |q| := Real.exp_le_exp.mpr harg
  have hfactor : |1 - Real.exp (-q * x)| ≤ 1 + Real.exp |q| := by
    apply abs_le.mpr
    constructor <;> nlinarith [Real.exp_pos (-q * x), Real.exp_pos |q|]
  have hkpos : 0 ≤ 2 * Real.exp x /
      Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) := by positivity
  rw [Real.norm_eq_abs, phiSIntegrand, abs_mul, abs_mul,
    abs_of_nonneg hw.1, abs_of_nonneg hkpos]
  calc
    |1 - Real.exp (-q * x)| *
        ((Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
          (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x) *
        (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) ≤
        (1 + Real.exp |q|) *
          (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) := by
      calc
        _ ≤ (1 + Real.exp |q|) *
            ((Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
              (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x) *
            (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfactor hw.1) hkpos
        _ ≤ (1 + Real.exp |q|) * 1 *
            (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hw.2 (by positivity)) hkpos
        _ = (1 + Real.exp |q|) *
            (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) := by ring
    _ ≤ (1 + Real.exp |q|) *
        (C / (δ * Real.sqrt δ)) := by
      exact mul_le_mul_of_nonneg_left hkbound (by positivity)
    _ = M := by rfl

/-- The defining integrand is integrable on the tail whenever `q > -1/2`. -/
theorem phiS_integrand_integrableOn_Ioi_tail (p : Set.Ioo (0 : ℝ) 1) (q : ℝ)
    (hq : -(1 / 2 : ℝ) < q) :
    IntegrableOn (phiSIntegrand p q) (Ioi 1) := by
  let r : ℝ := max (-q) 0
  let c : ℝ := 1 - Real.exp (-1)
  let C : ℝ := 2 / Real.sqrt (2 * Real.pi * c ^ 3)
  let g : ℝ → ℝ := fun x => C * Real.exp (-(1 / 2 : ℝ) * x) +
    C * Real.exp (-(1 / 2 - r) * x)
  have hr0 : 0 ≤ r := le_max_right _ _
  have hr : r < 1 / 2 := by
    dsimp [r]
    exact max_lt (by linarith) (by norm_num)
  have hc : 0 < c := by
    dsimp [c]
    have h := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)
    linarith
  have hC : 0 < C := by positivity
  have hrate : 0 < 1 / 2 - r := by linarith
  have hfirst : IntegrableOn (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x)) (Ioi 1) :=
    integrableOn_exp_mul_Ioi (by norm_num) 1
  have hsecond : IntegrableOn (fun x : ℝ => Real.exp (-(1 / 2 - r) * x)) (Ioi 1) :=
    integrableOn_exp_mul_Ioi (by linarith) 1
  have hmaj : IntegrableOn g (Ioi 1) := by
    change Integrable (fun x => C * Real.exp (-(1 / 2 : ℝ) * x) +
      C * Real.exp (-(1 / 2 - r) * x)) (volume.restrict (Ioi 1))
    exact (hfirst.const_mul C).add (hsecond.const_mul C)
  have hf_meas := phiSIntegrand_aestronglyMeasurable p q
  have hbound : ∀ᵐ x ∂(volume.restrict (Ioi 1)), ‖phiSIntegrand p q x‖ ≤ g x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx
    have hxpos : 0 < x := by linarith
    have hw := phiS_weight_bounds p hxpos
    have hk := phiS_density_le_tail hx1.le
    have harg : -q * x ≤ r * x := by
      exact mul_le_mul_of_nonneg_right (le_max_left (-q) 0) hxpos.le
    have hexp : Real.exp (-q * x) ≤ Real.exp (r * x) := Real.exp_le_exp.mpr harg
    have hfactor : |1 - Real.exp (-q * x)| ≤ 1 + Real.exp (r * x) := by
      apply abs_le.mpr
      constructor <;> nlinarith [hexp, Real.exp_pos (-q * x), Real.exp_pos (r * x)]
    have hkpos : 0 ≤ 2 * Real.exp x /
        Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) := by positivity
    rw [Real.norm_eq_abs, phiSIntegrand, abs_mul, abs_mul,
      abs_of_nonneg hw.1, abs_of_nonneg hkpos]
    calc
      |1 - Real.exp (-q * x)| *
          ((Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
            (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x) *
          (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) ≤
          (1 + Real.exp (r * x)) *
            (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) := by
        calc
          _ ≤ (1 + Real.exp (r * x)) *
              ((Set.Ioc 0 (Real.log 2)).indicator (fun _ => (1 : ℝ)) x +
                (p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x) *
              (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hfactor hw.1) hkpos
          _ ≤ (1 + Real.exp (r * x)) * 1 *
              (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hw.2 (by positivity)) hkpos
          _ = (1 + Real.exp (r * x)) *
              (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) := by ring
      _ ≤ (1 + Real.exp (r * x)) * (C * Real.exp (-x / 2)) := by
        exact mul_le_mul_of_nonneg_left hk (by positivity)
      _ = g x := by
        dsimp [g]
        calc
          (1 + Real.exp (r * x)) * (C * Real.exp (-x / 2)) =
              C * Real.exp (-x / 2) + C * (Real.exp (r * x) * Real.exp (-x / 2)) := by ring
          _ = C * Real.exp (-(1 / 2 : ℝ) * x) +
                C * Real.exp (-(1 / 2 - r) * x) := by
            rw [← Real.exp_add]
            ring_nf
  exact hmaj.mono' hf_meas.restrict hbound

/-- For every admissible `q`, the integrand defining `PhiS` is Bochner integrable. -/
theorem phiS_integrand_integrableOn_Ioi (p : Set.Ioo (0 : ℝ) 1) (q : Set.Ioi (-(1 / 2 : ℝ))) :
    IntegrableOn (phiSIntegrand p q) (Ioi 0) := by
  let δ : ℝ := 1 / (|(q : ℝ)| + 1)
  have hden : 0 < |(q : ℝ)| + 1 := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    exact (div_le_one hden).2 (by linarith [abs_nonneg (q : ℝ)])
  have hqδ : |(q : ℝ)| * δ ≤ 1 := by
    dsimp [δ]
    simpa [div_eq_mul_inv] using
      (div_le_one hden).2 (by linarith [abs_nonneg (q : ℝ)])
  have hnear := phiS_integrand_integrableOn_Ioc_of_small p (q : ℝ) δ hδ hδ1 hqδ
  have hmiddle := phiS_integrand_integrableOn_Ioc_of_away p (q : ℝ) δ hδ
  have hcompact : IntegrableOn (phiSIntegrand p (q : ℝ)) (Ioc 0 1) := by
    rw [← Ioc_union_Ioc_eq_Ioc (show (0 : ℝ) ≤ δ by linarith) hδ1]
    exact hnear.union hmiddle
  have htail := phiS_integrand_integrableOn_Ioi_tail p (q : ℝ) q.2
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  exact hcompact.union htail

end LISPowerLaw.Proofs.LambdaLower

end

end
