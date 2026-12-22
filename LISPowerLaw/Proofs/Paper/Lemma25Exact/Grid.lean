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

theorem finite_passage (h : IsSubordinatorWithDriftAndLevyMeasure η P d ν)
    (hν : ν ≠ 0) (x : ℝ) :
    ∀ᵐ ω ∂P, LISPowerLaw.firstPassageTime (fun s => η s ω) x ≠ ⊤ := by
  have hi : Integrable (fun z : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(z : ℝ))) ν := by
    simpa using (h.2.2.2 0 1 zero_le_one).2.1
  have := sigmaFinite_of_integrable_pos (by fun_prop) hi
    (fun z => sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos z.2)))
  obtain ⟨Ω', m, Q, X, _, hX⟩ := PoissonTime.exists_isSubordinatorLM hi
  let L := ∫ z, 1 - Real.exp (-(1 : ℝ) * (z : ℝ)) ∂ν
  have hL : 0 < L := subordinator_laplace_exponent_pos Q X ν hX hν 1 zero_lt_one
  have ht : Tendsto (fun n : ℕ => x - (n : ℝ) * L) atTop atBot :=
    by
      rw [tendsto_atTop_atBot]
      intro c
      obtain ⟨N,hN⟩ := exists_nat_gt ((x - c) / L)
      refine ⟨N, fun n hn => ?_⟩
      have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hL.le
      linarith [(div_lt_iff₀ hL).mp hN]
  have he : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (x - n * L))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp ht)
  rw [ae_iff]
  simp only [ne_eq, not_not]
  refine le_antisymm (ge_of_tendsto he ?_) bot_le
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hl := translated_law h hX n
  have heq := congrArg (fun m : Measure ℝ => m (Set.Iic x)) hl.map_eq
  rw [Measure.map_apply_of_aemeasurable hl.aemeasurable_fst measurableSet_Iic,
    Measure.map_apply_of_aemeasurable hl.aemeasurable_snd measurableSet_Iic] at heq
  refine le_trans (measure_mono ?_) (heq.trans_le ?_)
  · intro ω hw
    apply firstPassage_gt_time_state_le η ω x n (by exact_mod_cast hn)
    rw [show LISPowerLaw.firstPassageTime (fun s => η s ω) x = ⊤ from hw]
    exact ENNReal.coe_lt_top
  · refine le_trans (measure_mono ?_) (by
      simpa [L] using subordinator_state_lower_tail_bound Q X ν hX 1 zero_lt_one n x)
    intro ω hw
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ (d : ℝ) * (n : ℝ≥0))).trans hw

theorem drift_crossingTerm_meas (hη : IsSubordinatorWithDriftAndLevyMeasure η P d ν) (a b x : ℝ) (n i : ℕ) :
    AEMeasurable (crossingTerm η a b x n i) P := by
  let f (p : ℝ × ℝ) := if p.1 ≤ x ∧ x < p.2 then
    Real.exp (-a * (passageGrid n (i + 1) : ℝ) - b * p.2) else 0
  have hf : Measurable f := by
    apply Measurable.ite ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const measurable_snd)) <;> fun_prop
  exact hf.comp_aemeasurable ((eval_meas hη _).prodMk
    (eval_meas hη _))

/-- Right continuity suffices even when the infimum itself is not a strict crossing. -/
theorem drift_crossingSum_tendsto (hη : IsSubordinatorWithDriftAndLevyMeasure η P d ν) (hν : ν ≠ 0)
    (a b : ℝ) (hx : 0 < x) :
    ∀ᵐ ω ∂P, Tendsto (fun n => crossingSum η a b x n ω) atTop (𝓝 (passageWeight η a b x ω)) := by
  have hfin : ∀ᵐ ω ∂P, LISPowerLaw.firstPassageTime (fun s => η s ω) x ≠ ⊤ := by
    exact finite_passage hη hν x
  filter_upwards [hη.2.1, hfin] with ω hp hf
  let τ := (LISPowerLaw.firstPassageTime (fun s => η s ω) x).toNNReal
  have hτ : (τ : ℝ≥0∞) = LISPowerLaw.firstPassageTime (fun s => η s ω) x :=
    ENNReal.coe_toNNReal hf
  let F (t : ℝ≥0) := Real.exp (-a * (t : ℝ) - b * η t ω)
  have hF : Tendsto F (𝓝[≥] τ) (𝓝 (passageWeight η a b x ω)) := by
    change Tendsto F _ (𝓝 (F τ))
    exact ((tendsto_const_nhds.mul (NNReal.continuous_coe.continuousWithinAt.tendsto)).sub
      (tendsto_const_nhds.mul (hp.2.2 τ).tendsto)).rexp
  have htop : Tendsto (fun n : ℕ => (n : ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n : ℕ => τ + (n : ℝ≥0)⁻¹) atTop (𝓝 τ) := by
    simpa using (tendsto_const_nhds (x := τ)).add (tendsto_inv_atTop_zero.comp htop)
  intro U hU
  obtain ⟨v, hv, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (hF hU)
  change ∀ᶠ n in atTop, crossingSum η a b x n ω ∈ U
  filter_upwards [htop.eventually (eventually_gt_atTop τ),
    hsmall.eventually (gt_mem_nhds hv)] with n hn hnv
  have hn0 : (n : ℝ≥0) ≠ 0 := (lt_of_le_of_lt bot_le hn).ne'
  have hend : passageGrid n (n * n) = n := by
    simp [passageGrid, hn0]
  have hcross : x < η (passageGrid n (n * n)) ω := by
    apply firstPassage_state_gt_after_inf η ω x _ hp.2.1
    rw [← hτ, hend]
    exact_mod_cast hn
  obtain ⟨i, hi, hc⟩ := finite_grid_firstPassage_crossing_exists η ω (n * n)
    (passageGrid n) x (by simpa [passageGrid, hp.1] using hx.le) hcross
  have hleft : passageGrid n i ≤ τ := by
    by_contra! h
    exact hc.1.not_gt (firstPassage_state_gt_after_inf η ω x _ hp.2.1
      (by rw [← hτ]; exact_mod_cast h))
  have hright : τ ≤ passageGrid n (i + 1) := by
    have ht : 0 < passageGrid n (i + 1) := by unfold passageGrid; positivity
    have h := firstPassage_le_time_of_state_gt η ω x _ ht hc.2
    rw [← hτ] at h
    exact_mod_cast h
  change crossingSum η a b x n ω ∈ U
  rw [crossingSum_eq ω a b n i hi hp.2.1 hc]
  apply hsub (show passageGrid n (i + 1) ∈ Set.Ico τ v from ⟨hright, ?_⟩)
  rw [show passageGrid n (i + 1) = passageGrid n i + (n : ℝ≥0)⁻¹ by
    simp [passageGrid, add_div]]
  exact lt_of_le_of_lt (by gcongr) (show τ + (n : ℝ≥0)⁻¹ < v from hnv)

theorem drift_crossingSum_meas (hη : IsSubordinatorWithDriftAndLevyMeasure η P d ν) (a b x : ℝ) (n : ℕ) :
    AEMeasurable (crossingSum η a b x n) P := by
  convert (Finset.range (n*n)).aemeasurable_sum (fun i _ => drift_crossingTerm_meas hη a b x n i) using 1
  funext ω
  simp only [crossingSum, Finset.sum_apply]

theorem drift_passageWeight_meas (hη : IsSubordinatorWithDriftAndLevyMeasure η P d ν) (hν : ν ≠ 0)
    (a b : ℝ) (hx : 0 < x) : AEMeasurable (passageWeight η a b x) P :=
  aemeasurable_of_tendsto_metrizable_ae atTop (drift_crossingSum_meas hη a b x)
    (drift_crossingSum_tendsto hη hν a b hx)
/-- For nonnegative penalties the crossing sums are bounded by one. -/
theorem drift_crossingSum_integral_tendsto (hη : IsSubordinatorWithDriftAndLevyMeasure η P d ν) (hν : ν ≠ 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x) :
    Tendsto (fun n => ∫ ω, crossingSum η a b x n ω ∂P) atTop
      (𝓝 (∫ ω, passageWeight η a b x ω ∂P)) := by
  have := hη.1
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (drift_crossingSum_meas hη a b x n).aestronglyMeasurable)
    (integrable_const _) ?_ (drift_crossingSum_tendsto hη hν a b hx)
  intro n
  filter_upwards [hη.2.1] with ω hp
  rw [Real.norm_of_nonneg (crossingSum_nonneg _ _ _ _ _ _)]
  by_cases hc : ∃ i ∈ Finset.range (n*n),
      η (passageGrid n i) ω ≤ x ∧ x < η (passageGrid n (i+1)) ω
  · obtain ⟨i, hi, hc⟩ := hc
    rw [crossingSum_eq ω a b n i hi hp.2.1 hc, Real.exp_le_one_iff]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
      (NNReal.coe_nonneg _)).trans (mul_nonneg hb (hx.trans hc.2).le))
  · have hz : crossingSum η a b x n ω = 0 :=
      Finset.sum_eq_zero fun i hi => ite_eq_right fun h => hc ⟨i, hi, h⟩
    rw [hz]
    exact zero_le_one


end

end LISPowerLaw.Proofs.Paper.Lemma25Exact

end

