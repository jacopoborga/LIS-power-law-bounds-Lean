module

public import LISPowerLaw.Proofs.Paper.Lemma25Exact.Laws

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Lemma25Exact

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
  LISPowerLaw.Proofs.Lemma25
open scoped unitInterval ENNReal NNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {η : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))} {d : ℝ≥0}
  {a b x k : ℝ}

open Set

/-- A jointly measurable version obtained by looking strictly to the right. -/
def joint (η : ℝ≥0 → Ω → ℝ) (d : ℝ≥0) (z : Ω × ℝ) : ℝ :=
  (d : ℝ) * z.2 +
    (⨅ q : ℚ, if z.2 < (q : ℝ) then ENNReal.ofReal (η (q : ℝ).toNNReal z.1) else ⊤).toReal

theorem joint_meas (hm : ∀ t, Measurable (η t)) (d : ℝ≥0) : Measurable (joint η d) := by
  apply Measurable.add (measurable_const.mul measurable_snd)
  apply ENNReal.measurable_toReal.comp
  apply Measurable.iInf
  intro q
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_const)
    ((hm _).comp measurable_fst).ennreal_ofReal measurable_const

theorem joint_eq (h : IsSubordinatorLM η P ν) (d : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → joint η d (ω,t) = translated η d t.toNNReal ω := by
  filter_upwards [h.2.1] with ω hw t ht
  have hn : 0 ≤ η t.toNNReal ω := by rw [← hw.1]; exact hw.2.1 bot_le
  have he : (⨅ q : ℚ, if t < (q : ℝ) then ENNReal.ofReal (η (q : ℝ).toNNReal ω) else ⊤) =
      ENNReal.ofReal (η t.toNNReal ω) := by
    refine le_antisymm ?_ (le_iInf fun q => ?_)
    · obtain ⟨q, _, hq, hlim⟩ := Real.exists_seq_rat_strictAnti_tendsto t
      have htn : Tendsto (fun n => (q n : ℝ).toNNReal) atTop (𝓝[≥] t.toNNReal) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_real_toNNReal hlim,
          Eventually.of_forall fun n => Real.toNNReal_mono (hq n).le⟩
      refine ge_of_tendsto (ENNReal.tendsto_ofReal ((hw.2.2 _).tendsto.comp htn)) ?_
      filter_upwards with n
      exact iInf_le_of_le (q n) (by rw [ite_eq_left (hq n)]; exact le_rfl)
    · split
      · next hq => exact ENNReal.ofReal_le_ofReal (hw.2.1 (Real.toNNReal_mono hq.le))
      · exact le_top
  simp only [joint, translated, he, ENNReal.toReal_ofReal hn, Real.coe_toNNReal _ ht]

def sampled (η : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (d : ℝ≥0) (p : ℝ) :=
  ((P.prod (volume.restrict (Ioi (0 : ℝ)))).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-p * z.2)))).map (joint η d)

variable (h : IsSubordinatorLM η P ν) (hm : ∀ t, Measurable (η t))

include h hm in
theorem sampled_integral (d : ℝ≥0) (p : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂sampled η P d p) =
    ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (Real.exp (-p * t)) *
      ∫⁻ ω, f (translated η d t.toNNReal ω) ∂P := by
  have := h.1
  unfold sampled
  rw [lintegral_map hf (joint_meas hm d),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (show Measurable (fun z => f (joint η d z)) from hf.comp (joint_meas hm d)),
    lintegral_prod_symm _ (by exact ((show Measurable (fun z : Ω × ℝ =>
      ENNReal.ofReal (Real.exp (-p * z.2))) by fun_prop).mul
        (hf.comp (joint_meas hm d))).aemeasurable)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [← lintegral_const_mul _ (show Measurable (fun ω => f (translated η d t.toNNReal ω)) from hf.comp
    (show Measurable (translated η d t.toNNReal) from measurable_const.add (hm _)))]
  apply lintegral_congr_ae
  filter_upwards [joint_eq h d] with ω hw
  simp only [Pi.mul_apply, hw t (le_of_lt ht)]

def lap (m : Measure ℝ) (q : ℝ) := ∫⁻ y, ENNReal.ofReal (Real.exp (-q * y)) ∂m

theorem lintegral_decay (hk : 0 < k) (x : ℝ) :
    (∫⁻ t in Ioi x, ENNReal.ofReal (Real.exp (-k * t))) =
      ENNReal.ofReal (Real.exp (-k * x) / k) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) x)
    (ae_of_all _ fun _ => Real.exp_nonneg _), integral_exp_mul_Ioi (neg_lt_zero.mpr hk),
    neg_div_neg_eq]

include h hm in
theorem sampled_lap (d : ℝ≥0) {p : ℝ} (hk : 0 ≤ k) (hp : 0 < p + exponent d ν k) :
    lap (sampled η P d p) k = ENNReal.ofReal (1 / (p + exponent d ν k)) := by
  unfold lap
  rw [sampled_integral h hm d p (by fun_prop)]
  have H := lintegral_decay hp 0
  rw [mul_zero, Real.exp_zero] at H
  refine Eq.trans ?_ H
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  obtain ⟨hi, he⟩ := translated_laplace h d t.toNNReal hk
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Real.exp_nonneg _),
    he, Real.coe_toNNReal _ (le_of_lt ht), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← Real.exp_add]
  congr 2
  ring

include h hm in
theorem sampled_prob (d : ℝ≥0) : IsProbabilityMeasure (sampled η P d 1) := by
  have hz : exponent d ν 0 = 0 := by simp [exponent]
  have he := sampled_lap h hm d (p := 1) (k := 0) le_rfl (by simp [hz])
  exact ⟨by simpa [lap, hz] using he⟩

include h hm in
theorem sampled_nonneg (d : ℝ≥0) (p : ℝ) :
    ∀ᵐ z ∂sampled η P d p, 0 ≤ z := by
  unfold sampled
  rw [ae_map_iff (joint_meas hm d).aemeasurable measurableSet_Ici]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (joint_eq h d), Measure.quasiMeasurePreserving_fst.ae h.2.1,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ))))]
    with z he hw ht
  rw [he _ (le_of_lt ht)]
  refine add_nonneg (by positivity) ?_
  rw [← hw.1]
  exact hw.2.1 bot_le

end

end LISPowerLaw.Proofs.Paper.Lemma25Exact

end

