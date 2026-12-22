module

public import Mathlib
public import LISPowerLaw.Proofs.GateStatements.W3
public import LISPowerLaw.Frozen.T130_lambdaUpper_lt_one
public import LISPowerLaw.Frozen.T131_rounding_bounds

/-! Elementary conditional W3 bounds from the statement mirrors. -/

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

universe u

theorem cor_key_estimates_survival_of_gates (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (η : Ω → I → Set I) (hη : ∀ ω, IsDiscardingRule (e ω) (s ω) (η ω))
    (hη_meas : MeasurableSet[(MeasurableSpace.comap
      (fun ω => ((fun t => e ω t : I → ℝ), s ω)) inferInstance).prod inferInstance]
      {q : Ω × (I × I) | q.2.2 ∈ η q.1 q.2.1})
    (β₀ : Set.Ioo (0 : ℝ) (Real.log 2)) (δ : Set.Ioi (0 : ℝ))
    (hatt : lambdaUpper ⟨p, hp0, hp1⟩ = min ((β₀ : ℝ) * δ)
      (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ + kappaStar ⟨p, hp0, hp1⟩ γ (expNeg β₀)))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (h133 : GateStatements.prop_first_step2.{u}) :
    P {ω | NotDiscardedUpTo (e ω) (s ω) (η ω) (expNeg β₀) (U ω)
        ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊} ≤
      ENNReal.ofReal (2 * ε ^ lambdaUpper ⟨p, hp0, hp1⟩) := by
  let m := ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊
  have hround := LISPowerLaw.Gates.W3.rounding_bounds β₀ δ ε hε0 hε1
  have hlamBeta : lambdaUpper ⟨p, hp0, hp1⟩ ≤ (β₀ : ℝ) * δ := by
    rw [hatt]
    exact min_le_left _ _
  by_cases hm : m = 0
  · subst m
    have harg : (δ : ℝ) * Real.log (1 / ε) < 1 := by
      change ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊ = 0 at hm
      exact Nat.floor_eq_zero.mp hm
    have hlogε : Real.log (1 / ε) = -Real.log ε := by
      rw [one_div, Real.log_inv]
    have hlog : -((δ : ℝ)⁻¹) < Real.log ε := by
      rw [hlogε] at harg
      have hlog' : -Real.log ε < 1 / (δ : ℝ) :=
        (lt_div_iff₀ δ.2).2 (by nlinarith [harg])
      simpa [one_div] using neg_lt_neg hlog'
    have hβ : (β₀ : ℝ) < Real.log 2 := β₀.2.2
    have hεβ : (1 / 2 : ℝ) < ε ^ ((β₀ : ℝ) * δ) := by
      rw [Real.rpow_def_of_pos hε0]
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
      apply Real.exp_lt_exp.mpr
      have hδβ : 0 < (β₀ : ℝ) * δ := mul_pos β₀.2.1 δ.2
      have hscaled := mul_lt_mul_of_pos_left hlog hδβ
      have hratio : (β₀ : ℝ) * δ * -((δ : ℝ)⁻¹) = -(β₀ : ℝ) := by
        field_simp [ne_of_gt δ.2]
      rw [hratio] at hscaled
      have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      rw [hloghalf]
      nlinarith [hscaled, hβ, mul_comm (Real.log ε) ((β₀ : ℝ) * δ)]
    have htarget : (1 : ℝ) ≤ 2 * ε ^ lambdaUpper ⟨p, hp0, hp1⟩ := by
      have hεpow : ε ^ ((β₀ : ℝ) * δ) ≤ ε ^ lambdaUpper ⟨p, hp0, hp1⟩ :=
        Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le hlamBeta
      have : 1 < 2 * ε ^ ((β₀ : ℝ) * δ) := by nlinarith [hεβ]
      exact le_trans (le_of_lt this) (mul_le_mul_of_nonneg_left hεpow (by norm_num))
    have hprob : P {ω | NotDiscardedUpTo (e ω) (s ω) (η ω) (expNeg β₀) (U ω) 0} ≤ 1 :=
      measure_mono (Set.subset_univ _ ) |>.trans_eq (by simp)
    rw [show ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊ = 0 by exact hm]
    exact hprob.trans (by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal htarget)
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hgate := h133 p hp0 hp1 P e s U he_meas he hs hes hU hU_ind η hη hη_meas
      (expNeg β₀) m hmpos
    have hpowβ : (expNeg β₀ : ℝ) ^ m ≤
        (expNeg β₀ : ℝ)⁻¹ * ε ^ ((β₀ : ℝ) * δ) := hround.1
    have hrinv : (expNeg β₀ : ℝ)⁻¹ < 2 := hround.2.2
    have hεpow : ε ^ ((β₀ : ℝ) * δ) ≤ ε ^ lambdaUpper ⟨p, hp0, hp1⟩ :=
      Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le hlamBeta
    have hrpos : 0 < (expNeg β₀ : ℝ) := by
      linarith [(expNeg β₀).property.1]
    have hreal : (expNeg β₀ : ℝ) ^ m ≤ 2 * ε ^ lambdaUpper ⟨p, hp0, hp1⟩ := by
      calc
        _ ≤ (expNeg β₀ : ℝ)⁻¹ * ε ^ ((β₀ : ℝ) * δ) := hpowβ
        _ ≤ (expNeg β₀ : ℝ)⁻¹ * ε ^ lambdaUpper ⟨p, hp0, hp1⟩ :=
          mul_le_mul_of_nonneg_left hεpow (inv_nonneg.mpr hrpos.le)
        _ ≤ 2 * ε ^ lambdaUpper ⟨p, hp0, hp1⟩ := by
          exact mul_le_mul_of_nonneg_right hrinv.le (Real.rpow_nonneg hε0.le _)
    have hprob := hgate.trans (ENNReal.ofReal_le_ofReal hreal)
    simpa only [m] using hprob

theorem cor_key_estimates_fragment_of_gates (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (β₀ : Set.Ioo (0 : ℝ) (Real.log 2)) (δ : Set.Ioi (0 : ℝ))
    (hatt : lambdaUpper ⟨p, hp0, hp1⟩ = min ((β₀ : ℝ) * δ)
      (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ + kappaStar ⟨p, hp0, hp1⟩ γ (expNeg β₀)))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (h134 : GateStatements.prop_second_step2.{u}) :
    P {ω | (volume (balancedCell (e ω) (s ω) (expNeg β₀)
        (U ω) ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊)).toReal < ε} ≤
      ENNReal.ofReal (2 * ε ^ lambdaUpper ⟨p, hp0, hp1⟩) := by
  let m := ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊
  by_cases hm : m = 0
  · have harg : (δ : ℝ) * Real.log (1 / ε) < 1 := by
      change ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊ = 0 at hm
      exact Nat.floor_eq_zero.mp hm
    have hlogε : Real.log (1 / ε) = -Real.log ε := by
      rw [one_div, Real.log_inv]
    have hlog' : -Real.log ε < 1 / (δ : ℝ) := by
      rw [hlogε] at harg
      exact (lt_div_iff₀ δ.2).2 (by nlinarith [harg])
    have hlog : -((δ : ℝ)⁻¹) < Real.log ε := by
      simpa [one_div] using neg_lt_neg hlog'
    have hlamBeta : lambdaUpper ⟨p, hp0, hp1⟩ ≤ (β₀ : ℝ) * δ := by
      rw [hatt]
      exact min_le_left _ _
    have hεβ : (1 / 2 : ℝ) < ε ^ ((β₀ : ℝ) * δ) := by
      rw [Real.rpow_def_of_pos hε0]
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
      apply Real.exp_lt_exp.mpr
      have hβ : (β₀ : ℝ) < Real.log 2 := β₀.2.2
      have hδβ : 0 < (β₀ : ℝ) * δ := mul_pos β₀.2.1 δ.2
      have hscaled := mul_lt_mul_of_pos_left hlog hδβ
      have hratio : (β₀ : ℝ) * δ * -((δ : ℝ)⁻¹) = -(β₀ : ℝ) := by
        field_simp [ne_of_gt δ.2]
      rw [hratio] at hscaled
      have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      rw [hloghalf]
      nlinarith [hscaled, hβ, mul_comm (Real.log ε) ((β₀ : ℝ) * δ)]
    have htarget : (1 : ℝ) ≤ 2 * ε ^ lambdaUpper ⟨p, hp0, hp1⟩ := by
      have hεpow : ε ^ ((β₀ : ℝ) * δ) ≤ ε ^ lambdaUpper ⟨p, hp0, hp1⟩ :=
        Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le hlamBeta
      have hlarge : 1 < 2 * ε ^ ((β₀ : ℝ) * δ) := by nlinarith [hεβ]
      exact le_trans hlarge.le (mul_le_mul_of_nonneg_left hεpow (by norm_num))
    have hprob : P {ω | (volume (balancedCell (e ω) (s ω) (expNeg β₀) (U ω) 0)).toReal < ε} ≤ 1 :=
      measure_mono (Set.subset_univ _) |>.trans_eq (by simp)
    rw [show ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊ = 0 by exact hm]
    exact hprob.trans (by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal htarget)
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hround := LISPowerLaw.Gates.W3.rounding_bounds β₀ δ ε hε0 hε1
    have hgate := h134 p hp0 hp1 P e s U he_meas he hs hes hU hU_ind
      (expNeg β₀) m hmpos ε hε0 hε1
    let g : Set.Iio (0 : ℝ) → ℝ := fun γ =>
      (γ : ℝ) * δ + kappaStar ⟨p, hp0, hp1⟩ γ (expNeg β₀)
    let q : ℝ≥0∞ := ⨅ γ : Set.Iio (0 : ℝ),
      ENNReal.ofReal (Real.exp (-(γ : ℝ) * m) *
        ε ^ kappaStar ⟨p, hp0, hp1⟩ γ (expNeg β₀))
    have hsup : BddAbove (Set.range g) := by
      simpa [g] using LISPowerLaw.lambdaUpper_inner_bddAbove ⟨p, hp0, hp1⟩ β₀ δ
    have hlamSup : lambdaUpper ⟨p, hp0, hp1⟩ ≤ ⨆ γ : Set.Iio (0 : ℝ), g γ := by
      rw [hatt]
      exact min_le_right _ _
    have hrec : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
      exact tendsto_inv_atTop_zero.comp hn
    have hc : Tendsto (fun n : ℕ => lambdaUpper ⟨p, hp0, hp1⟩ - ((n : ℝ) + 1)⁻¹)
        atTop (𝓝 (lambdaUpper ⟨p, hp0, hp1⟩)) := by
      simpa using tendsto_const_nhds.sub hrec
    have hpowlim : Tendsto
        (fun n : ℕ => ENNReal.ofReal
          (ε ^ (lambdaUpper ⟨p, hp0, hp1⟩ - ((n : ℝ) + 1)⁻¹))) atTop
        (𝓝 (ENNReal.ofReal (ε ^ lambdaUpper ⟨p, hp0, hp1⟩))) := by
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((Real.continuousAt_const_rpow hε0.ne').tendsto.comp hc)
    have hqle : q ≤ ENNReal.ofReal (ε ^ lambdaUpper ⟨p, hp0, hp1⟩) := by
      apply ge_of_tendsto hpowlim
      filter_upwards with n
      let c : ℝ := lambdaUpper ⟨p, hp0, hp1⟩ - ((n : ℝ) + 1)⁻¹
      have hcLam : c < lambdaUpper ⟨p, hp0, hp1⟩ := by
        dsimp [c]
        have : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
        linarith
      have hcsup : c < ⨆ γ : Set.Iio (0 : ℝ), g γ := lt_of_lt_of_le hcLam hlamSup
      obtain ⟨γ, hγ⟩ := (lt_ciSup_iff hsup).1 hcsup
      have hbase : Real.exp (-(γ : ℝ) * m) *
          ε ^ kappaStar ⟨p, hp0, hp1⟩ γ (expNeg β₀) ≤ ε ^ c := by
        have hroundγ := hround.2.1 γ
        have hmul := mul_le_mul_of_nonneg_right hroundγ
          (Real.rpow_nonneg hε0.le (kappaStar ⟨p, hp0, hp1⟩ γ (expNeg β₀)))
        calc
          _ ≤ ε ^ ((γ : ℝ) * δ) * ε ^ kappaStar ⟨p, hp0, hp1⟩ γ (expNeg β₀) := hmul
          _ = ε ^ g γ := by rw [← Real.rpow_add hε0]
          _ ≤ ε ^ c := Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le hγ.le
      have hqterm : q ≤ ENNReal.ofReal
          (Real.exp (-(γ : ℝ) * m) * ε ^ kappaStar ⟨p, hp0, hp1⟩ γ (expNeg β₀)) := by
        dsimp [q]
        exact iInf_le _ γ
      exact hqterm.trans (ENNReal.ofReal_le_ofReal hbase)
    have hle2 : ENNReal.ofReal (ε ^ lambdaUpper ⟨p, hp0, hp1⟩) ≤
        ENNReal.ofReal (2 * ε ^ lambdaUpper ⟨p, hp0, hp1⟩) :=
      ENNReal.ofReal_le_ofReal (by
        have hp := Real.rpow_nonneg hε0.le (lambdaUpper ⟨p, hp0, hp1⟩)
        nlinarith)
    have hgate' : P {ω | (volume (balancedCell (e ω) (s ω) (expNeg β₀)
        (U ω) ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊)).toReal < ε} ≤ q := by
      simpa only [q, m] using hgate
    have hfinal := hgate'.trans (hqle.trans hle2)
    simpa only [m] using hfinal

end LISPowerLaw.Proofs.BalancedPoisson

end
