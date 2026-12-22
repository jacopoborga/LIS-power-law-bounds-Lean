module

public import Mathlib
public import LISPowerLaw.Frozen.D30_PhiS
public import LISPowerLaw.Proofs.LambdaLower.Properties

/-! The Laplace exponent tends to minus infinity at the left endpoint. -/

@[expose] public section

noncomputable section

namespace LISPowerLaw.Proofs.LambdaLower

open MeasureTheory Set Real

/-- `PhiS` is unbounded below on `(-1/2, 0)`. -/
theorem phiS_unbounded_below (p : Set.Ioo (0 : ℝ) 1) (K : ℝ) :
    ∃ q : Set.Ioi (-(1 / 2 : ℝ)), (q : ℝ) < 0 ∧ PhiS p q < -K := by
  let c : ℝ := Real.exp (-(1 / 4 : ℝ)) / Real.sqrt (2 * Real.pi)
  let M : ℝ := 4 + (|K| + 1) / ((p : ℝ) * c)
  have hp : 0 < (p : ℝ) := p.2.1
  have hc : 0 < c := by dsimp [c]; positivity
  have hpc : 0 < (p : ℝ) * c := mul_pos hp hc
  have hM : 3 ≤ M := by
    dsimp [M]
    have hfrac : 0 ≤ (|K| + 1) / ((p : ℝ) * c) := div_nonneg (by positivity) hpc.le
    linarith
  have hbound : -((p : ℝ) * c * (M - 3)) < -K := by
    have hcalc : (p : ℝ) * c * (M - 3) > K := by
      have habs : K ≤ |K| := le_abs_self K
      have hcancel : (p : ℝ) * c * ((|K| + 1) / ((p : ℝ) * c)) = |K| + 1 := by
        field_simp [ne_of_gt hpc]
      dsimp [M]
      rw [show 4 + (|K| + 1) / ((p : ℝ) * c) - 3 =
          1 + (|K| + 1) / ((p : ℝ) * c) by ring]
      rw [mul_add, hcancel]
      nlinarith [hpc, abs_nonneg K]
    linarith
  let qval : ℝ := -(1 / 2 : ℝ) + 1 / (4 * M)
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have hqleft : -(1 / 2 : ℝ) < qval := by
    dsimp [qval]
    have hden : 0 < 4 * M := by positivity
    exact lt_add_of_pos_right _ (div_pos (by norm_num) hden)
  have hqright : qval < 0 := by
    dsimp [qval]
    have hfrac : 1 / (4 * M) ≤ 1 / 12 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
      nlinarith [hM]
    norm_num at hfrac ⊢
    linarith
  let q : Set.Ioi (-(1 / 2 : ℝ)) := ⟨qval, hqleft⟩
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let g : ℝ → ℝ := (Ioc 3 M).indicator (fun _ => -((p : ℝ) * c))
  have hfint : Integrable (phiSIntegrand p q) μ := by
    exact phiS_integrand_integrableOn_Ioi p q
  have hgint : Integrable g μ := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    refine integrableOn_const (hs := ?_) (hC := by finiteness)
    dsimp [μ]
    rw [Measure.restrict_apply measurableSet_Ioc]
    have hsub : Ioc (3 : ℝ) M ∩ Ioi 0 = Ioc 3 M := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
      constructor
      · rintro ⟨⟨h₁, h₂⟩, _⟩
        exact ⟨h₁, h₂⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨⟨h₁, h₂⟩, by linarith⟩
    rw [hsub]
    simp [Real.volume_Ioc]
  have hle : phiSIntegrand p q ≤ᵐ[μ] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    by_cases hxm : x ∈ Ioc (3 : ℝ) M
    · have hx3 : 3 ≤ x := le_of_lt hxm.1
      have hxM : x ≤ M := hxm.2
      simpa [g, hxm, q, qval, c] using
        (phiS_integrand_le_tail_constant p hM hx3 hxM)
    · have hnonpos : phiSIntegrand p q x ≤ 0 :=
        phiS_integrand_nonpos p hx hqright.le
      simpa [g, hxm] using hnonpos
  have hInt := integral_mono_ae hfint hgint hle
  have hPhi : PhiS p q = ∫ x, phiSIntegrand p q x ∂μ := by
    simpa [μ] using phiS_eq_integral p q
  have hG : (∫ x, g x ∂μ) = -((p : ℝ) * c) * (M - 3) := by
    dsimp [g]
    rw [integral_indicator_const _ measurableSet_Ioc]
    dsimp [μ]
    rw [measureReal_restrict_apply measurableSet_Ioc]
    have hsub : Ioc (3 : ℝ) M ∩ Ioi 0 = Ioc 3 M := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
      constructor
      · rintro ⟨⟨h₁, h₂⟩, _⟩
        exact ⟨h₁, h₂⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨⟨h₁, h₂⟩, by linarith⟩
    rw [hsub]
    simp [mul_comm, hM]
  refine ⟨q, hqright, ?_⟩
  rw [hPhi]
  calc
    (∫ x, phiSIntegrand p q x ∂μ) ≤ ∫ x, g x ∂μ := hInt
    _ = -((p : ℝ) * c * (M - 3)) := by rw [hG]; ring
    _ < -K := hbound

end LISPowerLaw.Proofs.LambdaLower

end
