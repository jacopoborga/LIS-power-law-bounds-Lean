module

public import LISPowerLaw.Proofs.Paper.Lemma25Exact.Sampling
public import LISPowerLaw.Proofs.Subordinator.JumpMeasure

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Lemma25Exact

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
  LISPowerLaw.Proofs.Lemma25
open scoped unitInterval ENNReal NNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {η : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))} {d : ℝ≥0}
  {a b x k : ℝ}

open Set Subordinator

def rate (d : ℝ≥0) (ν : Measure (Ioi (0 : ℝ))) := (d : ℝ) + ∫ z, (z : ℝ) ∂ν

theorem first_moment_decay (hk : 0 < k) :
    (∫ t : ℝ in Ioi 0, t * Real.exp (-k * t)) = (1 / k) ^ 2 := by
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2) hk
  norm_num [← neg_mul, Real.Gamma_two] at he
  simpa using he

theorem first_moment_integrable (hk : 0 < k) :
    IntegrableOn (fun t => t * Real.exp (-k * t)) (Ioi (0 : ℝ)) := by
  by_contra hn
  have he := first_moment_decay hk
  rw [integral_undef hn] at he
  exact (ne_of_lt (by positivity : 0 < (1 / k) ^ 2)) he

variable [SigmaFinite ν] (h : IsSubordinatorLM η P ν)
  (hi : Integrable (fun z : Ioi (0 : ℝ) => (z : ℝ)) ν)

include h hi in
theorem jump_mean (t : ℝ≥0) :
    (∫⁻ ω, ENNReal.ofReal (η t ω) ∂P) =
      ENNReal.ofReal ((t : ℝ) * ∫ z, (z : ℝ) ∂ν) := by
  obtain ⟨hN, hm⟩ := pathJumpMeasure_isLaplacePRM h
  let B := {z : ℝ≥0 × Ioi (0 : ℝ) | z.1 ≤ t}
  have hB : MeasurableSet B := measurableSet_le measurable_fst measurable_const
  let f := fun z : ℝ≥0 × Ioi (0 : ℝ) => ENNReal.ofReal (z.2 : ℝ)
  have hf : Measurable f := by unfold f; fun_prop
  have he := PoissonRM.IsLaplacePRM.lintegral_lintegral hN hm _ (hf.indicator hB)
  simp_rw [lintegral_indicator hB] at he
  refine Eq.trans (lintegral_congr_ae ((ae_eq_jumpSum h).mono fun _ hw => hw t)) (he.trans ?_)
  rw [show B = Iic t ×ˢ (univ : Set (Ioi (0 : ℝ))) by ext; simp [B]]
  change (∫⁻ z in Iic t ×ˢ (univ : Set (Ioi (0 : ℝ))), f z ∂lebesgueNNRealM.prod ν) = _
  rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hf.aemeasurable]
  unfold f
  dsimp only
  rw [lintegral_const, Measure.restrict_apply_univ, PoissonTime.lebesgueNNRealM_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => z.2.le),
    ENNReal.ofReal_mul (NNReal.coe_nonneg t), ENNReal.ofReal_coe_nnreal, mul_comm]

include h hi in
theorem translated_mean (d t : ℝ≥0) :
    (∫⁻ ω, ENNReal.ofReal (translated η d t ω) ∂P) =
      ENNReal.ofReal ((t : ℝ) * rate d ν) := by
  have := h.1
  have hn : ∀ᵐ ω ∂P, 0 ≤ η t ω := by
    filter_upwards [h.2.1] with ω hw
    rw [← hw.1]
    exact hw.2.1 bot_le
  have he : (fun ω => ENNReal.ofReal (translated η d t ω)) =ᵐ[P]
      fun ω => ENNReal.ofReal ((d : ℝ)*t) + ENNReal.ofReal (η t ω) :=
    hn.mono fun _ hw => ENNReal.ofReal_add (by positivity) hw
  rw [lintegral_congr_ae he, lintegral_add_left measurable_const _,
    lintegral_const, measure_univ, mul_one, jump_mean h hi,
    ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg t.coe_nonneg (integral_nonneg fun z => z.2.le))]
  unfold rate
  congr 1
  ring

include h hi in
theorem sample_mean (hm : ∀ t, Measurable (η t)) (d : ℝ≥0) :
    Integrable (fun z => z) (sampled η P d 1) ∧
    (∫ z, z ∂sampled η P d 1) = rate d ν := by
  have hr : 0 ≤ rate d ν := add_nonneg d.coe_nonneg (integral_nonneg fun z => z.2.le)
  have he : (∫⁻ z, ENNReal.ofReal z ∂sampled η P d 1) = ENNReal.ofReal (rate d ν) := by
    rw [sampled_integral h hm d 1 ENNReal.measurable_ofReal]
    have H := ofReal_integral_eq_lintegral_ofReal ((first_moment_integrable zero_lt_one).mul_const
      (rate d ν)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (mul_nonneg (le_of_lt ht) (Real.exp_nonneg _)) hr)
    rw [integral_mul_const, first_moment_decay zero_lt_one, div_one, one_pow, one_mul] at H
    refine Eq.trans ?_ H.symm
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [translated_mean h hi, Real.coe_toNNReal _ (le_of_lt ht),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    ring
  have hn := sampled_nonneg h hm d 1
  have hint : Integrable (fun z => z) (sampled η P d 1) :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hn).mp (he ▸ ENNReal.ofReal_ne_top)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hn] at he
  exact ⟨hint, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hn) hr).mp he⟩

include h hi in
omit [SigmaFinite ν] in
theorem exponent_bounds (hν : ν ≠ 0) (d : ℝ≥0) (hk : 0 < k) :
    0 < exponent d ν k ∧ exponent d ν k < k * rate d ν := by
  have hp := subordinator_laplace_exponent_pos P η ν h hν k hk
  have := h.1
  have : NeZero ν := ⟨hν⟩
  have hlt : (∫ z, 1 - Real.exp (-k * (z : ℝ)) ∂ν) < ∫ z, k * (z : ℝ) ∂ν := by
    have hs (z : Ioi (0 : ℝ)) : 1 - Real.exp (-k * (z : ℝ)) < k * z := by
      have he := Real.add_one_lt_exp (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk) z.2).ne
      linarith
    refine lt_of_le_of_ne (integral_mono (h.2.2.2.2 0 k hk.le).2.1 (hi.const_mul k)
      (fun z => (hs z).le)) ?_
    intro he
    obtain ⟨z,hz⟩ := ((integral_eq_iff_of_ae_le (h.2.2.2.2 0 k hk.le).2.1
      (hi.const_mul k) (ae_of_all _ fun z => (hs z).le)).mp he).exists
    exact (hs z).ne hz
  rw [integral_const_mul] at hlt
  unfold exponent rate
  exact ⟨add_pos_of_nonneg_of_pos (by positivity) hp, by linarith⟩

end

end LISPowerLaw.Proofs.Paper.Lemma25Exact

end

