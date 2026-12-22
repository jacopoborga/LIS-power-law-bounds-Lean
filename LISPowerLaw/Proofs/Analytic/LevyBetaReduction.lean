module

public import Mathlib
public import LISPowerLaw.Proofs.Analytic.LevyTransform

/-! The Beta kernel produced by integration by parts is integrable. -/

@[expose] public section

noncomputable section

namespace LISPowerLaw.Proofs.Analytic

open MeasureTheory Set Real Filter Topology

/-- For positive `q`, the Beta kernel from the integration-by-parts step is integrable. -/
theorem integrableOn_levyBetaKernel (q : ℝ) (hq : -(1 / 2 : ℝ) < q) :
    IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * (t + 1) ^ (-q - 1))
      (Set.Ioi 0) := by
  let k : ℝ → ℝ := fun t => t ^ (-(1 / 2 : ℝ)) * (t + 1) ^ (-q - 1)
  have hkmeas : AEStronglyMeasurable k volume := by
    apply (show Measurable k from ?_).aestronglyMeasurable
    dsimp [k]
    fun_prop
  have hnearBase : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)]
    norm_num
  have hnear : IntegrableOn k (Ioc 0 1) := by
    apply hnearBase.mono' ?_ ?_
    · exact hkmeas.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ht.1
      have ht1 : 1 ≤ t + 1 := by linarith [ht.2]
      have hexp : (t + 1) ^ (-q - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
      have hpowpos : 0 ≤ t ^ (-(1 / 2 : ℝ)) := rpow_nonneg (le_of_lt ht0) _
      have hnorm : ‖k t‖ = k t := by
        rw [Real.norm_eq_abs, abs_of_nonneg]
        exact mul_nonneg hpowpos (rpow_nonneg (by positivity) _)
      rw [hnorm]
      dsimp [k]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hpowpos
  have hs : -q - 3 / 2 < -1 := by linarith
  have htailBase : IntegrableOn (fun t : ℝ => t ^ (-q - 3 / 2)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt hs (by norm_num)
  have htail : IntegrableOn k (Ioi 1) := by
    apply htailBase.mono' ?_ ?_
    · exact hkmeas.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := ht
      have ht0 : 0 < t := by linarith
      have hshift : (t + 1) ^ (-q - 1) ≤ t ^ (-q - 1) :=
        Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith)
      have hpowpos : 0 ≤ t ^ (-(1 / 2 : ℝ)) := rpow_nonneg ht0.le _
      have hnorm : ‖k t‖ = k t := by
        rw [Real.norm_eq_abs, abs_of_nonneg]
        exact mul_nonneg hpowpos (rpow_nonneg (by positivity) _)
      rw [hnorm]
      dsimp [k]
      calc
        t ^ (-(1 / 2 : ℝ)) * (t + 1) ^ (-q - 1) ≤
            t ^ (-(1 / 2 : ℝ)) * t ^ (-q - 1) :=
          mul_le_mul_of_nonneg_left hshift hpowpos
        _ = t ^ (-q - 3 / 2) := by
          rw [← Real.rpow_add ht0]
          congr 1
          ring
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
  exact hnear.union htail

/-- For positive `q`, integration by parts reduces the Lévy kernel to its Beta kernel. -/
theorem integral_tKernel_eq_betaKernel (q : ℝ) (hq : -(1 / 2 : ℝ) < q) :
    ∫ t in Set.Ioi (0 : ℝ),
      (1 - (t + 1) ^ (-q)) * (2 / Real.sqrt (2 * Real.pi * t ^ 3)) =
    (4 * q / Real.sqrt (2 * Real.pi)) *
      ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * (t + 1) ^ (-q - 1) := by
  let A : ℝ := 2 * Real.pi
  let u : ℝ → ℝ := fun t => 1 - (t + 1) ^ (-q)
  let v : ℝ → ℝ := fun t => (-4 / Real.sqrt A) * (Real.sqrt t)⁻¹
  have hA : 0 < A := by positivity
  have hsource : IntegrableOn (fun t => u t *
      (2 / Real.sqrt (A * t ^ 3))) (Ioi 0) := by
    simpa [u, A] using integrableOn_levyTKernel q hq
  have htarget : IntegrableOn (fun t => (q * (t + 1) ^ (-q - 1)) * v t)
      (Ioi 0) := by
    have h := integrableOn_levyBetaKernel q hq
    change Integrable (fun t => (q * (t + 1) ^ (-q - 1)) * v t)
      (volume.restrict (Ioi 0))
    refine (h.const_mul (-4 * q / Real.sqrt A)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hroot : (Real.sqrt t)⁻¹ = t ^ (-(1 / 2 : ℝ)) := by
      calc
        (Real.sqrt t)⁻¹ = (t ^ (1 / 2 : ℝ))⁻¹ := by rw [Real.sqrt_eq_rpow]
        _ = t ^ (-(1 / 2 : ℝ)) := (Real.rpow_neg ht0.le _).symm
    dsimp [v]
    rw [hroot]
    ring_nf
  have huDeriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt u (q * (t + 1) ^ (-q - 1)) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have ht1 : t + 1 ≠ 0 := ne_of_gt (by linarith)
    have hpow := ((hasDerivAt_id t).add_const (1 : ℝ)).rpow_const
      (p := -q) (Or.inl ht1)
    dsimp [u]
    convert (hasDerivAt_const t (1 : ℝ)).sub hpow using 1
    · funext x
      simp
    · simp [id_eq]
  have hvDeriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt v (2 / Real.sqrt (A * t ^ 3)) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht0).ne'
    have hroot : Real.sqrt t ^ 3 = Real.sqrt (t ^ 3) := by
      calc
        Real.sqrt t ^ 3 = Real.sqrt t * Real.sqrt t ^ 2 := by ring
        _ = Real.sqrt t * t := by rw [Real.sq_sqrt ht0.le]
        _ = Real.sqrt (t ^ 3) := by
          rw [show t ^ 3 = t * t ^ 2 by ring, Real.sqrt_mul ht0.le,
            Real.sqrt_sq_eq_abs, abs_of_pos ht0]
    have hrootA : Real.sqrt A * Real.sqrt t ^ 3 = Real.sqrt (A * t ^ 3) := by
      calc
        Real.sqrt A * Real.sqrt t ^ 3 = Real.sqrt A * Real.sqrt (t ^ 3) := by rw [hroot]
        _ = Real.sqrt (A * t ^ 3) := (Real.sqrt_mul hA.le _).symm
    have hsqrt := (hasDerivAt_sqrt ht0.ne').inv hs
    have hv := hsqrt.const_mul (-4 / Real.sqrt A)
    convert hv using 1
    rw [← hrootA]
    field_simp [hs, hA.ne']
    ring_nf
  have hzero : Tendsto (u * v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hu0 : HasDerivAt u q 0 := by
      have hpow := ((hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ)).rpow_const
        (p := -q) (Or.inl (by norm_num : (id 0 : ℝ) + 1 ≠ 0))
      dsimp [u]
      convert (hasDerivAt_const 0 (1 : ℝ)).sub hpow using 1
      · funext x
        simp
      · simp
    have hslope := hu0.tendsto_slope_zero_right
    have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hid : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_right inf_le_left
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hid
    have hprod : Tendsto (fun t : ℝ =>
        ((t⁻¹ * (u t - u 0)) * Real.sqrt t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hsl : Tendsto (fun t : ℝ => t⁻¹ * (u t - u 0))
          (𝓝[>] (0 : ℝ)) (𝓝 q) := by
        simpa [smul_eq_mul] using hslope
      simpa using hsl.mul hsqrt
    have heq : (u * v) =ᶠ[𝓝[>] (0 : ℝ)] fun t =>
        (-4 / Real.sqrt A) * ((t⁻¹ * (u t - u 0)) * Real.sqrt t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht0).ne'
      have huzero : u 0 = 0 := by simp [u]
      simp only [Pi.mul_apply, u, v, huzero]
      field_simp [hs, ht0.ne', hA.ne']
      rw [Real.sq_sqrt ht0.le]
      ring
    have hlim := hprod.const_mul (-4 / Real.sqrt A)
    simpa using hlim.congr' heq.symm
  have hinfty : Tendsto (u * v) atTop (𝓝 0) := by
    by_cases hqzero : q = 0
    · subst q
      have hzero : u * v = fun _ => 0 := by
        funext t
        simp [u, v]
      simp [hzero]
    · by_cases hqpos : 0 < q
      · have harg : Tendsto (fun t : ℝ => t + 1) atTop atTop :=
          tendsto_atTop_add_const_right atTop 1 tendsto_id
        have hpow : Tendsto (fun t : ℝ => (t + 1) ^ (-q)) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop hqpos).comp harg
        have huTop : Tendsto u atTop (𝓝 1) := by
          simpa [u] using tendsto_const_nhds.sub hpow
        have hvTop : Tendsto v atTop (𝓝 0) := by
          have hs := tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 2 : ℝ))
          have ht := hs.comp tendsto_id
          have heq : (fun t : ℝ => (Real.sqrt t)⁻¹) =ᶠ[atTop]
              fun t => t ^ (-(1 / 2 : ℝ)) := by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
            calc
              (Real.sqrt t)⁻¹ = (t ^ (1 / 2 : ℝ))⁻¹ := by rw [Real.sqrt_eq_rpow]
              _ = t ^ (-(1 / 2 : ℝ)) := (Real.rpow_neg ht.le _).symm
          have hpow' : Tendsto (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
            change Tendsto (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) at ht
            exact ht
          have hvRaw := hpow'.congr' heq.symm
          simpa [v] using hvRaw.const_mul (-4 / Real.sqrt A)
        simpa only [Pi.mul_def, one_mul] using huTop.mul hvTop
      · have hqneg : q < 0 := by
          have hqle : q ≤ 0 := le_of_not_gt hqpos
          exact lt_of_le_of_ne hqle hqzero
        have hrate : 0 < q + 1 / 2 := by linarith
        have hdecay : Tendsto (fun t : ℝ => t ^ (-(q + 1 / 2))) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop hrate
        have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
        have hfactor : Tendsto (fun t : ℝ => (1 + t⁻¹) ^ (-q)) atTop (𝓝 1) := by
          have hc := (Real.continuousAt_rpow_const (1 : ℝ) (-q)
            (Or.inl (by norm_num : (1 : ℝ) ≠ 0))).tendsto
          have harg : Tendsto (fun t : ℝ => 1 + t⁻¹) atTop (𝓝 1) := by
            simpa using tendsto_const_nhds.add hinv
          simpa [Function.comp_def] using hc.comp harg
        have hsplit : (fun t : ℝ => (t + 1) ^ (-q) * t ^ (-(1 / 2 : ℝ))) =ᶠ[atTop]
            fun t => (1 + t⁻¹) ^ (-q) * t ^ (-(q + 1 / 2)) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have hsum : t + 1 = t * (1 + t⁻¹) := by
            field_simp
          rw [hsum, Real.mul_rpow ht.le (by positivity)]
          calc
            t ^ (-q) * (1 + t⁻¹) ^ (-q) * t ^ (-(1 / 2 : ℝ)) =
                (1 + t⁻¹) ^ (-q) * (t ^ (-q) * t ^ (-(1 / 2 : ℝ))) := by ring
            _ = (1 + t⁻¹) ^ (-q) * t ^ (-q + -(1 / 2 : ℝ)) := by
              rw [← Real.rpow_add ht]
            _ = (1 + t⁻¹) ^ (-q) * t ^ (-(q + 1 / 2)) := by
              congr 1
              exact congrArg (fun e : ℝ => t ^ e) (by ring)
        have hdecayProd : Tendsto
            (fun t : ℝ => (1 + t⁻¹) ^ (-q) * t ^ (-(q + 1 / 2))) atTop (𝓝 0) := by
          simpa using hfactor.mul hdecay
        have hbetaProd : Tendsto
            (fun t : ℝ => (t + 1) ^ (-q) * t ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
          hdecayProd.congr' hsplit.symm
        have hhalf : Tendsto (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 2 : ℝ))
        have hbase : Tendsto
            (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) -
              (t + 1) ^ (-q) * t ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
          simpa using hhalf.sub hbetaProd
        have heq : (u * v) =ᶠ[atTop] fun t =>
            (-4 / Real.sqrt A) *
              (t ^ (-(1 / 2 : ℝ)) - (t + 1) ^ (-q) * t ^ (-(1 / 2 : ℝ))) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          have hroot : (Real.sqrt t)⁻¹ = t ^ (-(1 / 2 : ℝ)) := by
            calc
              (Real.sqrt t)⁻¹ = (t ^ (1 / 2 : ℝ))⁻¹ := by rw [Real.sqrt_eq_rpow]
              _ = t ^ (-(1 / 2 : ℝ)) := (Real.rpow_neg ht.le _).symm
          dsimp [u, v]
          rw [hroot]
          ring
        have hlim := hbase.const_mul (-4 / Real.sqrt A)
        simpa using hlim.congr' heq.symm
  have hparts := integral_Ioi_mul_deriv_eq_deriv_mul huDeriv hvDeriv hsource htarget
    hzero hinfty
  calc
    ∫ t in Ioi (0 : ℝ), u t * (2 / Real.sqrt (A * t ^ 3)) =
        0 - 0 - ∫ t in Ioi (0 : ℝ),
          (q * (t + 1) ^ (-q - 1)) * v t := hparts
    _ = (4 * q / Real.sqrt A) *
        ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * (t + 1) ^ (-q - 1) := by
      simp only [zero_sub, sub_zero]
      have heq : (fun t : ℝ => q * (t + 1) ^ (-q - 1) * v t) =ᵐ[
          volume.restrict (Ioi 0)] fun t => (-4 * q / Real.sqrt A) *
            (t ^ (-(1 / 2 : ℝ)) * (t + 1) ^ (-q - 1)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        have hroot : (Real.sqrt t)⁻¹ = t ^ (-(1 / 2 : ℝ)) := by
          calc
            (Real.sqrt t)⁻¹ = (t ^ (1 / 2 : ℝ))⁻¹ := by rw [Real.sqrt_eq_rpow]
            _ = t ^ (-(1 / 2 : ℝ)) := (Real.rpow_neg ht0.le _).symm
        dsimp [v]
        rw [hroot]
        ring_nf
      rw [integral_congr_ae heq, integral_const_mul]
      ring

/-- For positive `q`, the original Lévy exponent is the convergent Beta kernel. -/
theorem integral_levyIntegrand_eq_betaKernel (q : ℝ) (hq : -(1 / 2 : ℝ) < q) :
    ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-(q * x))) *
      (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) =
    (4 * q / Real.sqrt (2 * Real.pi)) *
      ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * (t + 1) ^ (-q - 1) := by
  rw [integral_levyIntegrand_eq_tRpow q (by linarith)]
  exact integral_tKernel_eq_betaKernel q hq

end LISPowerLaw.Proofs.Analytic

end
