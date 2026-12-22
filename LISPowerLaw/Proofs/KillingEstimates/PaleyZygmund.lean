module

public import Mathlib

/-! The Paley–Zygmund lower bound for a nonnegative square-integrable random variable. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace LISPowerLaw.Proofs.KillingEstimates

theorem paley_zygmund {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (S : Ω → ℝ) (hS0 : ∀ ω, 0 ≤ S ω) (hS : Integrable S P)
    (hS2 : Integrable (fun ω => S ω ^ 2) P) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * (∫ ω, S ω ∂P) ^ 2 ≤
      (P {ω | θ * ∫ ω', S ω' ∂P < S ω}).toReal * ∫ ω, S ω ^ 2 ∂P := by
  classical
  let Sbar : Ω → ℝ := fun ω => max (hS.aestronglyMeasurable.mk S ω) 0
  have hSbar_meas : Measurable Sbar := by
    dsimp [Sbar]
    exact hS.aestronglyMeasurable.measurable_mk.max measurable_const
  have hSbar_eq : S =ᵐ[P] Sbar := by
    filter_upwards [hS.aestronglyMeasurable.ae_eq_mk] with ω hω
    rw [hω]
    dsimp [Sbar]
    exact (max_eq_left (by rw [← hω]; exact hS0 ω)).symm
  have hSbar0 : ∀ ω, 0 ≤ Sbar ω := fun ω => le_max_right _ _
  have hSbarInt : Integrable Sbar P := hS.congr hSbar_eq
  have hSbar2Int : Integrable (fun ω => Sbar ω ^ 2) P := by
    exact hS2.congr (hSbar_eq.fun_comp fun x => x ^ 2)
  let m : ℝ := ∫ ω, S ω ∂P
  have hmbar : m = ∫ ω, Sbar ω ∂P := by
    dsimp [m]
    exact integral_congr_ae hSbar_eq
  have hm0 : 0 ≤ m := by
    rw [hmbar]
    exact integral_nonneg_of_ae (Filter.Eventually.of_forall hSbar0)
  let A : Set Ω := {ω | θ * m < S ω}
  let Abar : Set Ω := {ω | θ * m < Sbar ω}
  have hAbar : MeasurableSet Abar := by
    dsimp [Abar]
    exact measurableSet_lt measurable_const hSbar_meas
  have hAeq : A =ᵐ[P] Abar := by
    filter_upwards [hSbar_eq] with ω hω
    simp [A, Abar, hω]
  have hPA : P A = P Abar := measure_congr hAeq
  have hIntegralA :
      (1 - θ) * m ≤ ∫ ω in Abar, Sbar ω ∂P := by
    have hsplit := integral_add_compl hAbar hSbarInt
    have hcomp : ∫ ω in Abarᶜ, Sbar ω ∂P ≤ θ * m := by
      calc
        ∫ ω in Abarᶜ, Sbar ω ∂P ≤ ∫ ω in Abarᶜ, (fun _ => θ * m) ω ∂P :=
          setIntegral_mono_on hSbarInt.integrableOn (integrable_const _).integrableOn
            hAbar.compl fun ω hω => le_of_not_gt hω
        _ = θ * m * (P.real Abarᶜ) := by
          simp [smul_eq_mul, mul_comm]
        _ ≤ θ * m := by
          have hprob : P.real Abarᶜ ≤ 1 := by
            calc
              P.real Abarᶜ ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
              _ = 1 := by simp
          exact mul_le_of_le_one_right (mul_nonneg hθ0 hm0) hprob
    rw [← hmbar] at hsplit
    have htotal : ∫ ω, Sbar ω ∂P = m := hmbar.symm
    linarith
  let hf : Ω → ℝ := Abar.indicator (fun _ => 1)
  have hf_nonneg : ∀ ω, 0 ≤ hf ω := by
    intro ω
    by_cases hω : ω ∈ Abar <;> simp [hf, hω]
  have hf_mem : MemLp hf (ENNReal.ofReal 2) P := by
    exact memLp_indicator_const (ENNReal.ofReal 2) hAbar.nullMeasurableSet 1
      (Or.inr (measure_ne_top P Abar))
  have hSbar_mem : MemLp Sbar (ENNReal.ofReal 2) P := by
    simpa using (memLp_two_iff_integrable_sq hSbarInt.aestronglyMeasurable).2 hSbar2Int
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (Filter.Eventually.of_forall hf_nonneg) (Filter.Eventually.of_forall hSbar0) hf_mem hSbar_mem
  have hfS : (fun ω => hf ω * Sbar ω) = Abar.indicator Sbar := by
    funext ω
    by_cases hω : ω ∈ Abar <;> simp [hf, hω]
  have hSbarSqNatIntegral : ∫ ω, Sbar ω ^ 2 ∂P = ∫ ω, S ω ^ 2 ∂P :=
    integral_congr_ae (hSbar_eq.fun_comp fun x => x ^ 2).symm
  have hfSq : (fun ω => hf ω ^ 2) = Abar.indicator (fun _ : Ω => (1 : ℝ)) := by
    funext ω
    by_cases hω : ω ∈ Abar <;> simp [hf, hω]
  have hfSqIntegral : ∫ ω, hf ω ^ 2 ∂P = (P Abar).toReal := by
    calc
      ∫ ω, hf ω ^ 2 ∂P = ∫ ω, Abar.indicator (fun _ : Ω => (1 : ℝ)) ω ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun ω => congrFun hfSq ω)
      _ = (P Abar).toReal := integral_indicator_one hAbar
  have hfSqRealIntegral : ∫ ω, hf ω ^ (2 : ℝ) ∂P = (P Abar).toReal := by
    calc
      ∫ ω, hf ω ^ (2 : ℝ) ∂P = ∫ ω, hf ω ^ 2 ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun ω => Real.rpow_natCast (hf ω) 2)
      _ = (P Abar).toReal := hfSqIntegral
  have hSbarSqRealIntegral : ∫ ω, Sbar ω ^ (2 : ℝ) ∂P = ∫ ω, S ω ^ 2 ∂P := by
    calc
      ∫ ω, Sbar ω ^ (2 : ℝ) ∂P = ∫ ω, Sbar ω ^ 2 ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun ω => Real.rpow_natCast (Sbar ω) 2)
      _ = ∫ ω, S ω ^ 2 ∂P := hSbarSqNatIntegral
  have hfSIntegral : ∫ ω in Abar, Sbar ω ∂P = ∫ ω, hf ω * Sbar ω ∂P := by
    calc
      ∫ ω in Abar, Sbar ω ∂P = ∫ ω, Abar.indicator Sbar ω ∂P := (integral_indicator hAbar).symm
      _ = ∫ ω, hf ω * Sbar ω ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun ω => (congrFun hfS ω).symm)
  have hCauchy :
      (∫ ω in Abar, Sbar ω ∂P) ≤
        (P Abar).toReal ^ (1 / 2 : ℝ) * (∫ ω, S ω ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
    calc
      ∫ ω in Abar, Sbar ω ∂P = ∫ ω, hf ω * Sbar ω ∂P := hfSIntegral
      _ ≤ (P Abar).toReal ^ (1 / 2 : ℝ) *
          (∫ ω, S ω ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
        simpa only [hfSqRealIntegral, hSbarSqRealIntegral] using hholder
  have hright0 : 0 ≤ ∫ ω, S ω ^ 2 ∂P := integral_nonneg_of_ae (Filter.Eventually.of_forall fun ω => sq_nonneg _)
  have hleft0 : 0 ≤ ∫ ω in Abar, Sbar ω ∂P :=
    setIntegral_nonneg hAbar (fun ω _ => hSbar0 ω)
  have hprob0 : 0 ≤ (P Abar).toReal := ENNReal.toReal_nonneg
  have htarget : 0 ≤ (1 - θ) * m := mul_nonneg (by linarith) hm0
  have hsqrtP : Real.sqrt ((P Abar).toReal) ^ 2 = (P Abar).toReal :=
    Real.sq_sqrt hprob0
  have hsqrtM : Real.sqrt (∫ ω, S ω ^ 2 ∂P) ^ 2 = ∫ ω, S ω ^ 2 ∂P :=
    Real.sq_sqrt hright0
  have hpowP : (P Abar).toReal ^ (1 / 2 : ℝ) = Real.sqrt ((P Abar).toReal) := by
    rw [Real.sqrt_eq_rpow]
  have hpowM : (∫ ω, S ω ^ 2 ∂P) ^ (1 / 2 : ℝ) =
      Real.sqrt (∫ ω, S ω ^ 2 ∂P) := by rw [Real.sqrt_eq_rpow]
  have htargetle : (1 - θ) * m ≤
      Real.sqrt ((P Abar).toReal) * Real.sqrt (∫ ω, S ω ^ 2 ∂P) := by
    rw [← hpowP, ← hpowM]
    exact hIntegralA.trans hCauchy
  have hfinal : ((1 - θ) * m) ^ 2 ≤ (P Abar).toReal * ∫ ω, S ω ^ 2 ∂P := by
    rw [show ((1 - θ) * m) ^ 2 = ((1 - θ) ^ 2) * m ^ 2 by ring]
    nlinarith [sq_nonneg (Real.sqrt ((P Abar).toReal) * Real.sqrt (∫ ω, S ω ^ 2 ∂P)),
      hsqrtP, hsqrtM, htarget, htargetle]
  have hPA' : P {ω | θ * ∫ ω', S ω' ∂P < S ω} = P Abar := by
    simpa [A, m] using hPA
  rw [hPA']
  simpa [m, mul_pow] using hfinal

end LISPowerLaw.Proofs.KillingEstimates

end
