module

public import LISPowerLaw.Proofs.Paper.Lemma25Exact.Quadrature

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

variable (h : IsSubordinatorWithDriftAndLevyMeasure η P d ν)
  (ha : 0 ≤ a) (hb : 0 ≤ b)

include h ha hb in
theorem discount_int (t : ℝ≥0) : Integrable (fun ω => discount a b t (η t ω)) P := by
  have := h.1
  apply Integrable.of_bound ((measurable_discount a b t).comp_aemeasurable
    (eval_meas h t)).aestronglyMeasurable 1
  filter_upwards [eval_nonneg h t] with ω hw
  simp only [Function.comp_apply, discount, Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.exp_le_one_iff]
  exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
    t.coe_nonneg).trans (mul_nonneg hb hw))

theorem tail_nonneg (P : Measure Ω) (η : ℝ≥0 → Ω → ℝ) (a b x : ℝ) (t : ℝ≥0) :
    0 ≤ tail P η a b x t := by
  apply integral_nonneg
  intro ω
  change 0 ≤ above a b x t (η t ω)
  unfold above discount
  split <;> positivity

variable {ρ : ℝ} (hp : 0 < ρ) (he : ∀ t : ℝ≥0,
  (∫ ω, discount a b t (η t ω) ∂P) = Real.exp (-ρ * (t : ℝ)))

include h ha hb hp he in
theorem occupation_sum (x : ℝ) :
    IntegrableOn (fun t : ℝ => tail P η a b x t.toNNReal) (Ioi 0) ∧
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range (n*n), tail P η a b x (passageGrid n i))
      atTop (𝓝 (∫ t : ℝ in Ioi 0, tail P η a b x t.toNNReal)) ∧
    ∀ t : ℝ≥0, tail P η a b x t ≤ Real.exp (-ρ * (t : ℝ)) := by
  let G := fun (t : ℝ≥0) ω => if η t ω ≤ x then discount a b t (η t ω) else 0
  let g := fun t : ℝ => ∫ ω, G t.toNNReal ω ∂P
  let f := fun t : ℝ => Real.exp (-ρ*t)
  have hi := discount_int h ha hb
  have hG (t) : Integrable (G t) P := by
    have hset := (eval_meas h t).nullMeasurableSet_preimage
      (measurableSet_Iic (a := x))
    exact (hi t).indicator₀ hset
  have hgn (t) : 0 ≤ g t := by
    apply integral_nonneg
    intro ω
    unfold G discount
    split <;> positivity
  have hgm : Antitone g := by
    intro s t hst
    apply integral_mono_ae (hG _) (hG _)
    filter_upwards [h.2.1] with ω hw
    have htt := Real.toNNReal_mono hst
    have hl := hw.2.1 htt
    unfold G
    split
    · next ht =>
      rw [ite_eq_left (hl.trans ht)]
      unfold discount
      exact Real.exp_le_exp.mpr (sub_le_sub
        (mul_le_mul_of_nonpos_left (NNReal.coe_le_coe.mpr htt) (neg_nonpos.mpr ha))
        (mul_le_mul_of_nonneg_left hl hb))
    · split <;> simp [discount, Real.exp_nonneg]
  have hdiff (t : ℝ≥0) : tail P η a b x t =
      Real.exp (-ρ * (t : ℝ)) - ∫ ω, G t ω ∂P := by
    rw [← he t, ← integral_sub (hi t) (hG t)]
    apply integral_congr_ae
    filter_upwards with ω
    by_cases hw : η t ω ≤ x
    · simp [above, G, hw, hw.not_gt]
    · simp [above, G, hw, lt_of_not_ge hw]
  have hfg (t : ℝ) (ht : 0 ≤ t) : tail P η a b x t.toNNReal = f t - g t := by
    rw [hdiff, Real.coe_toNNReal _ ht]
  have hfi : IntegrableOn f (Ioi 0) := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hp) _
  have hgi : IntegrableOn g (Ioi 0) := by
    refine hfi.mono' hgm.measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (hgn _)]
    exact sub_nonneg.mp ((hfg t (le_of_lt ht)) ▸ tail_nonneg P η a b x t.toNNReal)
  have hfm : Antitone f := fun _ _ hst =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hst (neg_nonpos.mpr hp.le))
  have hae : (fun t : ℝ => tail P η a b x t.toNNReal) =ᵐ[volume.restrict (Ioi 0)]
      fun t => f t - g t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hfg t (le_of_lt ht)
  refine ⟨(hfi.sub hgi).congr hae.symm, ?_, ?_⟩
  · rw [integral_congr_ae hae, integral_sub hfi hgi]
    refine ((grid_integral hfm (fun _ => Real.exp_nonneg _) hfi).sub
      (grid_integral hgm hgn hgi)).congr' ?_
    filter_upwards with n
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← hfg _ (by positivity)]
    simp [passageGrid, Real.toNNReal_div]
  · intro t
    rw [hdiff]
    apply sub_le_self
    simpa [g] using hgn (t : ℝ)

include h ha hb hp he in
theorem occupation_identity (hν : ν ≠ 0) (hx : 0 < x) :
    (∫ ω, passageWeight η a b x ω ∂P) = ρ * ∫ t : ℝ in Ioi 0, tail P η a b x t.toNNReal := by
  obtain ⟨_,hs,hbnd⟩ := occupation_sum h ha hb hp he x
  have hdec : Tendsto (fun n : ℕ => Real.exp (-ρ * (n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))
  have hl : Tendsto (fun n : ℕ => tail P η a b x n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdec
      (fun n => tail_nonneg _ _ _ _ _ _) (fun n => by simpa using hbnd n)
  have ht := hl.add ((exp_mesh ρ).mul hs)
  rw [zero_add] at ht
  refine tendsto_nhds_unique (drift_crossingSum_integral_tendsto h hν ha hb hx) (ht.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hne : (n : ℝ≥0) ≠ 0 := by positivity
  have hend : passageGrid n (n*n) = n := by simp [passageGrid, hne]
  rw [grid_identity h hx n (discount_int h ha hb), he, hend,
    NNReal.coe_inv, NNReal.coe_natCast]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp

end

end LISPowerLaw.Proofs.Paper.Lemma25Exact

end

