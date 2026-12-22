module

public import LISPowerLaw.Proofs.Renewal.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace LISPowerLaw.Proofs.Renewal

/-- A non-lattice, nonnegative increment has a strict Laplace-transform gap at one. -/
theorem integral_exp_neg_lt_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Measurable X)
    (hnonneg : 0 ≤ᵐ[P] X)
    (hnonlattice : ∀ r : ℝ, 0 < r → P {ω | ∀ n : ℤ, X ω ≠ n * r} ≠ 0) :
    ∫ ω, Real.exp (-X ω) ∂P < 1 := by
  let f : Ω → ℝ := fun ω => 1 - Real.exp (-X ω)
  have hf_meas : AEStronglyMeasurable f P := by
    dsimp [f]
    fun_prop
  have hf_nonneg : 0 ≤ᵐ[P] f := by
    filter_upwards [hnonneg] with ω hω
    change 0 ≤ 1 - Real.exp (-X ω)
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hω))
  have hf_bound : ∀ᵐ ω ∂P, ‖f ω‖ ≤ 1 := by
    filter_upwards [hnonneg] with ω hω
    have hlo : 0 ≤ f ω := by
      change 0 ≤ 1 - Real.exp (-X ω)
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hω))
    have hhi : f ω ≤ 1 := by
      dsimp [f]
      linarith [Real.exp_pos (-X ω)]
    rw [Real.norm_eq_abs, abs_of_nonneg hlo]
    exact hhi
  have hf_int : Integrable f P := Integrable.of_bound hf_meas 1 hf_bound
  have hsupport : P (Function.support f) ≠ 0 := by
    intro hzero
    have hsub : {ω | ∀ n : ℤ, X ω ≠ n * (1 : ℝ)} ⊆ Function.support f := by
      intro ω hω
      change f ω ≠ 0
      intro hf
      have hexp : Real.exp (-X ω) = 1 := by
        dsimp [f] at hf
        linarith
      have hx' : -X ω = 0 := Real.exp_injective (by simpa using hexp)
      have hx : X ω = 0 := neg_eq_zero.mp hx'
      exact hω 0 (by simp [hx])
    have hm : P {ω | ∀ n : ℤ, X ω ≠ n * (1 : ℝ)} ≤ P (Function.support f) :=
      measure_mono hsub
    rw [hzero] at hm
    have hmeasure : P {ω | ∀ n : ℤ, X ω ≠ n * (1 : ℝ)} = 0 := le_antisymm hm bot_le
    exact (hnonlattice 1 zero_lt_one) hmeasure
  have hf_pos : 0 < ∫ ω, f ω ∂P :=
    (integral_pos_iff_support_of_nonneg_ae hf_nonneg hf_int).2
      (lt_of_le_of_ne bot_le (Ne.symm hsupport))
  have hfun : (fun ω => Real.exp (-X ω)) = fun ω => 1 - f ω := by
    funext ω
    simp [f]
  have hexp_int : Integrable (fun ω => Real.exp (-X ω)) P := by
    rw [hfun]
    exact (integrable_const (1 : ℝ)).sub hf_int
  have hcalc : ∫ ω, f ω ∂P = 1 - ∫ ω, Real.exp (-X ω) ∂P := by
    simp [f, integral_sub (integrable_const (1 : ℝ)) hexp_int]
  rw [hcalc] at hf_pos
  linarith

/-- Independence factors the Laplace transform of a partial renewal sum. -/
theorem integral_exp_neg_renewalSum_eq_pow {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) :
    ∫ ω, Real.exp (-renewalSum X n ω) ∂P =
      (∫ ω, Real.exp (-X 0 ω) ∂P) ^ n := by
  let Y : Fin n → Ω → ℝ := fun i ω => X (i : ℕ) ω
  have hindFin : iIndepFun Y P := by
    apply hindep.precomp (g := fun i : Fin n => (i : ℕ))
    intro i j hij
    exact Fin.ext hij
  have hindExp : iIndepFun (fun i ω => Real.exp (-Y i ω)) P := by
    exact hindFin.comp (fun _ x => Real.exp (-x)) (by intro i; fun_prop)
  have hprod := hindExp.integral_fun_prod_eq_prod_integral
    (fun i => (by fun_prop : AEStronglyMeasurable (fun ω => Real.exp (-Y i ω)) P))
  have hsum (ω : Ω) : renewalSum X n ω = ∑ i : Fin n, X (i : ℕ) ω := by
    change ∑ i ∈ Finset.range n, X i ω = ∑ i : Fin n, X (i : ℕ) ω
    symm
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    simp [hi']
  have hexp (ω : Ω) : Real.exp (-renewalSum X n ω) =
      ∏ i : Fin n, Real.exp (-X (i : ℕ) ω) := by
    rw [hsum, ← Finset.sum_neg_distrib, Real.exp_sum]
  have hfactor : ∀ i : Fin n,
      ∫ ω, Real.exp (-X (i : ℕ) ω) ∂P = ∫ ω, Real.exp (-X 0 ω) ∂P := by
    intro i
    have hmeas : Measurable (fun x : ℝ => Real.exp (-x)) := by fun_prop
    exact ((hident i).comp hmeas).integral_eq
  calc
    ∫ ω, Real.exp (-renewalSum X n ω) ∂P =
        ∫ ω, ∏ i : Fin n, Real.exp (-X (i : ℕ) ω) ∂P := by
      congr 1
      funext ω
      exact hexp ω
    _ = ∏ i : Fin n, ∫ ω, Real.exp (-X (i : ℕ) ω) ∂P := by
      simpa [Y] using hprod
    _ = (∫ ω, Real.exp (-X 0 ω) ∂P) ^ n := by
      simp_rw [hfactor]
      simp

end LISPowerLaw.Proofs.Renewal

end
