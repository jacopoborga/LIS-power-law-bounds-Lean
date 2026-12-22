module

public import Mathlib

/-! Integrating an independent exponential killing clock against a passage time. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LISPowerLaw.Proofs.KillingEstimates

/-- If `K` is independent of `T` and has exponential survival tail, then survival of
`K` past `T` integrates to the exponential weight at `T`. -/
theorem measure_lt_eq_lintegral_exp_of_indep
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T K : Ω → ℝ≥0) (rate : ℝ)
    (hT : AEMeasurable T P) (hK : AEMeasurable K P) (hInd : IndepFun T K P)
    (hTail : ∀ t : ℝ≥0,
      P {ω | t < K ω} = ENNReal.ofReal (Real.exp (-rate * (t : ℝ)))) :
    P {ω | T ω < K ω} =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-rate * (T ω : ℝ))) ∂P := by
  let E : Set (ℝ≥0 × ℝ≥0) := {z | z.1 < z.2}
  have hE : MeasurableSet E := by
    dsimp [E]
    exact measurableSet_lt measurable_fst measurable_snd
  have hpair : AEMeasurable (fun ω => (T ω, K ω)) P := hT.prodMk hK
  have hindep := hInd.map_prod_eq_prod_map_map hT hK
  calc
    P {ω | T ω < K ω} = (P.map (fun ω => (T ω, K ω))) E := by
      rw [Measure.map_apply_of_aemeasurable hpair hE]
      rfl
    _ = ((P.map T).prod (P.map K)) E := by rw [hindep]
    _ = ∫⁻ t, (P.map K) {k | t < k} ∂(P.map T) := by
      exact Measure.prod_apply hE
    _ = ∫⁻ t, ENNReal.ofReal (Real.exp (-rate * (t : ℝ))) ∂(P.map T) := by
      apply lintegral_congr_ae
      filter_upwards [] with t
      have hMap : (P.map K) {k | t < k} = P (K ⁻¹' {k | t < k}) :=
        Measure.map_apply_of_aemeasurable hK (measurableSet_lt measurable_const measurable_id)
      rw [hMap]
      simpa using hTail t
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (-rate * (T ω : ℝ))) ∂P := by
      rw [lintegral_map' (by fun_prop) hT]

/-- An exponential survival tail with positive rate implies that the killing time is
finite almost surely. -/
theorem measure_eq_zero_killingTime_eq_top_of_exp_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Ω → ℝ≥0∞) (rate : ℝ) (hrate : 0 < rate)
    (hTail : ∀ t : ℝ≥0,
      P {ω | (t : ℝ≥0∞) < K ω} = ENNReal.ofReal (Real.exp (-rate * (t : ℝ)))) :
    P {ω | K ω = ⊤} = 0 := by
  let E : Set Ω := {ω | K ω = ⊤}
  let μ : ℝ≥0∞ := P E
  have hExp : Tendsto (fun n : ℕ => Real.exp (-rate * (n : ℝ))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun n : ℕ => rate * (n : ℝ)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hrate).2 tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, mul_comm] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have hμle : μ ≤ 0 := by
    apply ENNReal.le_of_forall_pos_nnreal_lt
    intro r hr hrμ
    have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hExp.eventually (Metric.ball_mem_nhds 0 hrR))
    have hsmall : Real.exp (-rate * (N : ℝ)) < (r : ℝ) := by
      have h := hN N le_rfl
      simpa [Real.dist_eq, abs_of_pos (Real.exp_pos _)] using h
    have hbound : μ ≤ ENNReal.ofReal (Real.exp (-rate * (N : ℝ))) := by
      calc
        μ = P E := rfl
        _ ≤ P {ω | ((N : ℕ) : ℝ≥0∞) < K ω} := by
          apply measure_mono
          intro ω hω
          change K ω = ⊤ at hω
          change (N : ℝ≥0∞) < K ω
          rw [hω]
          exact ENNReal.coe_lt_top
        _ = ENNReal.ofReal (Real.exp (-rate * (N : ℝ))) := hTail N
    have hsmall' : ENNReal.ofReal (Real.exp (-rate * (N : ℝ))) < (r : ℝ≥0∞) := by
      exact (ENNReal.ofReal_lt_coe_iff (le_of_lt (Real.exp_pos _))).2 hsmall
    exact False.elim ((not_lt_of_ge (le_of_lt hrμ)) (lt_of_le_of_lt hbound hsmall'))
  have hμzero : μ = 0 := le_antisymm hμle bot_le
  simpa [E, μ] using hμzero

/-- The same factorization for extended nonnegative passage and killing times that are
finite almost surely. -/
theorem measure_lt_eq_lintegral_exp_of_indep_ennreal
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T K : Ω → ℝ≥0∞) (rate : ℝ)
    (hT : AEMeasurable T P) (hK : AEMeasurable K P) (hInd : IndepFun T K P)
    (hTfinite : ∀ᵐ ω ∂P, T ω ≠ ⊤) (hKfinite : ∀ᵐ ω ∂P, K ω ≠ ⊤)
    (hTail : ∀ t : ℝ≥0,
      P {ω | (t : ℝ≥0∞) < K ω} = ENNReal.ofReal (Real.exp (-rate * (t : ℝ)))) :
    P {ω | T ω < K ω} =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-rate * (T ω).toReal)) ∂P := by
  let Tn : Ω → ℝ≥0 := fun ω => (T ω).toNNReal
  let Kn : Ω → ℝ≥0 := fun ω => (K ω).toNNReal
  have hTn : AEMeasurable Tn P := ENNReal.measurable_toNNReal.comp_aemeasurable hT
  have hKn : AEMeasurable Kn P := ENNReal.measurable_toNNReal.comp_aemeasurable hK
  have hIndn : IndepFun Tn Kn P := hInd.comp ENNReal.measurable_toNNReal ENNReal.measurable_toNNReal
  have hTailN : ∀ t : ℝ≥0,
      P {ω | t < Kn ω} = ENNReal.ofReal (Real.exp (-rate * (t : ℝ))) := by
    intro t
    have hsets : {ω | t < Kn ω} =ᵐ[P] {ω | (t : ℝ≥0∞) < K ω} := by
      filter_upwards [hKfinite] with ω hω
      rw [← ENNReal.coe_toNNReal hω]
      change t < (K ω).toNNReal ↔ (t : ℝ≥0∞) < ((K ω).toNNReal : ℝ≥0∞)
      exact ENNReal.coe_lt_coe.symm
    calc
      P {ω | t < Kn ω} = P {ω | (t : ℝ≥0∞) < K ω} := measure_congr hsets
      _ = ENNReal.ofReal (Real.exp (-rate * (t : ℝ))) := hTail t
  have hEvents : {ω | T ω < K ω} =ᵐ[P] {ω | Tn ω < Kn ω} := by
    filter_upwards [hTfinite, hKfinite] with ω hTω hKω
    rw [← ENNReal.coe_toNNReal hTω, ← ENNReal.coe_toNNReal hKω]
    change ((T ω).toNNReal : ℝ≥0∞) < ((K ω).toNNReal : ℝ≥0∞) ↔
      (T ω).toNNReal < (K ω).toNNReal
    exact ENNReal.coe_lt_coe
  calc
    P {ω | T ω < K ω} = P {ω | Tn ω < Kn ω} := measure_congr hEvents
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (-rate * (Tn ω : ℝ))) ∂P :=
      measure_lt_eq_lintegral_exp_of_indep P Tn Kn rate hTn hKn hIndn hTailN
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (-rate * (T ω).toReal)) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hTfinite] with ω hω
      rw [← ENNReal.coe_toNNReal hω]
      simp [Tn]

end LISPowerLaw.Proofs.KillingEstimates

end
