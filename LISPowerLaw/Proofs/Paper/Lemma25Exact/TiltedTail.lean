module

public import LISPowerLaw.Proofs.Paper.Lemma25Exact.Occupation
public import LISPowerLaw.Proofs.Paper.Lemma25Exact.Blackwell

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

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {X : ℝ≥0 → Ω' → ℝ}
  {Ω'' : Type*} [MeasurableSpace Ω''] {R : Measure Ω''} {Y : ℝ≥0 → Ω'' → ℝ}
  {u : ℝ} (h : IsSubordinatorWithDriftAndLevyMeasure η P d ν)
  (hX : IsSubordinatorLM X Q ν) (hu : 0 < u)
  (he : Integrable (fun z : Set.Ioi (0 : ℝ) => Real.exp (u * z) - 1) ν)
  (hv : (d : ℝ) * (-u) + (∫ z, 1 - Real.exp (u * (z : ℝ)) ∂ν) = -a)
  (hY : IsSubordinatorLM Y R (tiltedLevy ν u))

theorem discount_factor (a b u : ℝ) (t : ℝ≥0) (z : ℝ) :
    discount a (-u) t z * Real.exp (-(u+b)*z) = discount a b t z := by
  unfold discount
  rw [← Real.exp_add]
  congr 1
  ring

include h hX hu he hv hY in
theorem discount_mean (hb : 0 ≤ b) (t : ℝ≥0) :
    (∫ ω, discount a b t (η t ω) ∂P) =
      Real.exp (-exponent d (tiltedLevy ν u) (u+b) * (t : ℝ)) := by
  have H := tilt_test h hX hu he hv hY t (fun z => Real.exp (-(u+b)*z)) (by fun_prop)
  simp_rw [discount_factor] at H
  exact H.trans (translated_laplace hY d t (add_nonneg hu.le hb)).2

include h hX hu he hv hY in
theorem discounted_tail (hb : 0 ≤ b) (x : ℝ) (t : ℝ≥0) :
    ENNReal.ofReal (tail P η a b x t) =
      ∫⁻ ω, (Ioi x).indicator (fun z => ENNReal.ofReal (Real.exp (-(u+b)*z)))
        (translated Y d t ω) ∂R := by
  let g := (Ioi x).indicator (fun z => Real.exp (-(u+b)*z))
  have hg : Measurable g := Measurable.indicator (by fun_prop) measurableSet_Ioi
  have H := tilt_test h hX hu he hv hY t g hg
  have heq (z : ℝ) : discount a (-u) t z * g z = above a b x t z := by
    by_cases hz : x < z
    · rw [show g z = Real.exp (-(u+b)*z) from indicator_of_mem hz _, discount_factor, above, ite_eq_left hz]
    · simp [g, above, hz]
  simp_rw [heq] at H
  have hi : Integrable (fun ω => g (translated Y d t ω)) R := by
    have hm : AEMeasurable (translated Y d t) R := aemeasurable_const.add
      (subordinator_time_aemeasurable R Y _ hY t)
    exact (translated_laplace hY d t (add_nonneg hu.le hb)).1.indicator₀
      (hm.nullMeasurableSet_preimage measurableSet_Ioi)
  have hn (z) : 0 ≤ g z := indicator_nonneg (fun _ _ => Real.exp_nonneg _) _
  unfold tail
  rw [H, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => hn _)]
  apply lintegral_congr
  intro ω
  by_cases hz : x < translated Y d t ω <;> simp [g,hz]

include h hX hu he hv hY in
theorem passage_potential (hm : ∀ t, Measurable (Y t)) (hν : ν ≠ 0) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hp : 0 < exponent d (tiltedLevy ν u) (u+b)) (hx : 0 < x) :
    (∫ ω, passageWeight η a b x ω ∂P) =
      exponent d (tiltedLevy ν u) (u+b) *
        (∫⁻ z in Ioi x, ENNReal.ofReal (Real.exp (-(u+b)*z)) ∂sampled Y R d 0).toReal := by
  have hmean := discount_mean h hX hu he hv hY hb
  rw [occupation_identity h ha hb hp hmean hν hx]
  have hi := (occupation_sum h ha hb hp hmean x).1
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => tail_nonneg _ _ _ _ _ _)
      hi.aestronglyMeasurable, ← lintegral_indicator (μ := sampled Y R d 0) (measurableSet_Ioi (a := x)),
    sampled_integral hY hm d 0 (Measurable.indicator (by fun_prop) measurableSet_Ioi)]
  simp only [neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul,
    discounted_tail h hX hu he hv hY hb]

include hu in
theorem nonarith_tilt (hn : IsNonArithmeticLevyPair d ν) :
    IsNonArithmeticLevyPair d (tiltedLevy ν u) := by
  have hle : ν ≤ tiltedLevy ν u := by
    have hl : ν.withDensity 1 ≤ tiltedLevy ν u := by
      apply withDensity_mono
      filter_upwards with z
      exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (mul_nonneg hu.le z.2.le))
    rwa [withDensity_one] at hl
  rcases hn with hn | hn | hn
  · exact Or.inl hn
  · exact Or.inr (Or.inl (top_unique (hn ▸ hle univ)))
  · exact Or.inr (Or.inr fun r hr => (lt_of_lt_of_le (pos_iff_ne_zero.mpr (hn r hr))
      (hle _)).ne')

theorem tilted_int (hd : Integrable (fun z : Ioi (0 : ℝ) => (z : ℝ) * Real.exp (u*z)) ν) :
    Integrable (fun z : Ioi (0 : ℝ) => (z : ℝ)) (tiltedLevy ν u) := by
  unfold tiltedLevy
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simpa only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), mul_comm] using hd

end

end LISPowerLaw.Proofs.Paper.Lemma25Exact

end

