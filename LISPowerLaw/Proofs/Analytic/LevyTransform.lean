module

public import Mathlib
public import LISPowerLaw.Proofs.Analytic.LevyIntegrability

/-! The first change of variables in the Lévy exponent calculation. -/

@[expose] public section

noncomputable section

namespace LISPowerLaw.Proofs.Analytic

open MeasureTheory Set Real Filter Topology

/-- Substituting `t = exp x - 1` moves the tagged Lévy exponent to `(0,∞)`. -/
theorem integral_levyIntegrand_eq_expMinusOne (q : ℝ) (hq : -(1 / 2 : ℝ) < q) :
    ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-(q * x))) *
      (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) =
    ∫ t in Set.Ioi (0 : ℝ),
      (1 - Real.exp (-(q * Real.log (t + 1)))) *
        (2 / Real.sqrt (2 * Real.pi * t ^ 3)) := by
  let f : ℝ → ℝ := fun x => Real.exp x - 1
  let g : ℝ → ℝ := fun t =>
    (1 - Real.exp (-(q * Real.log (t + 1)))) *
      (2 / Real.sqrt (2 * Real.pi * t ^ 3))
  have hfcont : ContinuousOn f (Ici 0) := by
    dsimp [f]
    fun_prop
  have hft : Tendsto f atTop atTop := by
    dsimp [f]
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ)
      tendsto_exp_atTop
  have hff' : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivWithinAt f (Real.exp x) (Ioi x) x := by
    intro x hx
    exact ((hasDerivAt_exp x).sub_const (1 : ℝ)).hasDerivWithinAt
  have hgIoi : ContinuousOn g (Ioi (0 : ℝ)) := by
    apply continuousOn_of_forall_continuousAt
    intro t ht
    have ht0 : 0 < t := ht
    have ht1 : 0 < t + 1 := by linarith
    have hden : Real.sqrt (2 * Real.pi * t ^ 3) ≠ 0 := by
      apply (Real.sqrt_pos.2 ?_).ne'
      positivity
    dsimp [g]
    fun_prop
  have hgcont : ContinuousOn g (f '' Ioi (0 : ℝ)) := by
    exact hgIoi.mono (by
      rintro t ⟨x, hx, rfl⟩
      change 0 < Real.exp x - 1
      have hx0 : 0 < x := hx
      nlinarith [Real.add_one_le_exp x])
  have hmain := integrableOn_levyIntegrand q hq
  have hcomp : IntegrableOn (fun x => (g ∘ f) x * Real.exp x) (Ioi 0) := by
    refine hmain.congr_fun (fun x hx => ?_) measurableSet_Ioi
    dsimp [f, g]
    rw [show (Real.exp x - 1) + 1 = Real.exp x by ring, Real.log_exp]
    ring
  have hcompIci : IntegrableOn (fun x => (g ∘ f) x * Real.exp x) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 hcomp
  have hinj : InjOn f (Ici (0 : ℝ)) := by
    intro x hx y hy hxy
    apply Real.exp_injective
    dsimp [f] at hxy
    linarith
  have hfIci : ∀ x ∈ Ici (0 : ℝ),
      HasDerivWithinAt f (Real.exp x) (Ici 0) x := by
    intro x hx
    exact ((hasDerivAt_exp x).sub_const (1 : ℝ)).hasDerivWithinAt
  have hgint : IntegrableOn g (f '' Ici (0 : ℝ)) := by
    apply (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ici
      hfIci hinj g).2
    simpa [smul_eq_mul, abs_of_pos (Real.exp_pos _), mul_comm] using hcompIci
  calc
    ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-(q * x))) *
        (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) =
      ∫ x in Ioi (0 : ℝ), (g ∘ f) x * Real.exp x := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        dsimp [f, g]
        rw [show (Real.exp x - 1) + 1 = Real.exp x by ring, Real.log_exp]
        ring
    _ = ∫ t in Ioi (f 0), g t :=
      integral_comp_mul_deriv_Ioi hfcont hft hff' hgcont hgint hcompIci
    _ = ∫ t in Ioi (0 : ℝ), g t := by simp [f]
    _ = ∫ t in Ioi (0 : ℝ),
        (1 - Real.exp (-(q * Real.log (t + 1)))) *
          (2 / Real.sqrt (2 * Real.pi * t ^ 3)) := by rfl

/-- The transformed exponential is the usual `rpow` kernel. -/
theorem integral_levyIntegrand_eq_tRpow (q : ℝ) (hq : -(1 / 2 : ℝ) < q) :
    ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-(q * x))) *
      (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) =
    ∫ t in Set.Ioi (0 : ℝ),
      (1 - (t + 1) ^ (-q)) * (2 / Real.sqrt (2 * Real.pi * t ^ 3)) := by
  rw [integral_levyIntegrand_eq_expMinusOne q hq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have htpos : 0 < t + 1 := by linarith
  rw [Real.rpow_def_of_pos htpos]
  ring_nf

/-- Integrability of the transformed kernel, inherited by the smooth substitution. -/
theorem integrableOn_levyTKernel (q : ℝ) (hq : -(1 / 2 : ℝ) < q) :
    IntegrableOn (fun t => (1 - (t + 1) ^ (-q)) *
      (2 / Real.sqrt (2 * Real.pi * t ^ 3))) (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun x => Real.exp x - 1
  let g : ℝ → ℝ := fun t => (1 - Real.exp (-(q * Real.log (t + 1)))) *
    (2 / Real.sqrt (2 * Real.pi * t ^ 3))
  have hmain := integrableOn_levyIntegrand q hq
  have hcomp : IntegrableOn (fun x => (g ∘ f) x * Real.exp x) (Ioi 0) := by
    refine hmain.congr_fun (fun x hx => ?_) measurableSet_Ioi
    dsimp [f, g]
    rw [show (Real.exp x - 1) + 1 = Real.exp x by ring, Real.log_exp]
    ring
  have hcompIci : IntegrableOn (fun x => (g ∘ f) x * Real.exp x) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 hcomp
  have hinj : InjOn f (Ici (0 : ℝ)) := by
    intro x hx y hy hxy
    apply Real.exp_injective
    dsimp [f] at hxy
    linarith
  have hfIci : ∀ x ∈ Ici (0 : ℝ),
      HasDerivWithinAt f (Real.exp x) (Ici 0) x := by
    intro x hx
    exact ((hasDerivAt_exp x).sub_const (1 : ℝ)).hasDerivWithinAt
  have hgImage : IntegrableOn g (f '' Ici (0 : ℝ)) := by
    apply (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ici
      hfIci hinj g).2
    simpa [smul_eq_mul, abs_of_pos (Real.exp_pos _), mul_comm] using hcompIci
  have himage : Ioi (0 : ℝ) ⊆ f '' Ici (0 : ℝ) := by
    intro t ht
    have ht0 : 0 < t := ht
    have ht1 : 1 < t + 1 := by linarith
    refine ⟨Real.log (t + 1), ?_, ?_⟩
    · exact (Real.log_pos ht1).le
    · change Real.exp (Real.log (t + 1)) - 1 = t
      rw [Real.exp_log (by positivity : 0 < t + 1)]
      ring
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := hgImage.mono_set himage
  refine hg.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  have htpos : 0 < t + 1 := by linarith
  dsimp [g]
  rw [Real.rpow_def_of_pos htpos]
  ring_nf

end LISPowerLaw.Proofs.Analytic

end
