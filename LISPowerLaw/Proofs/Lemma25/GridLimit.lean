module

public import LISPowerLaw.Proofs.Lemma25.FirstPassageTilt

@[expose] public section

namespace LISPowerLaw.Proofs.Lemma25
open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {η : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))} {a b x : ℝ}

/-- Grid of mesh 1/n, used up to index n². -/
noncomputable def passageGrid (n i : ℕ) : ℝ≥0 := (i : ℝ≥0) / n

theorem passageGrid_mono (n : ℕ) : Monotone (passageGrid n) := by
  intro i j h
  unfold passageGrid
  gcongr

/-- Weight on the unique grid interval straddling the level, zero elsewhere. -/
noncomputable def crossingTerm (η : ℝ≥0 → Ω → ℝ) (a b x : ℝ) (n i : ℕ) (ω : Ω) :=
  if η (passageGrid n i) ω ≤ x ∧ x < η (passageGrid n (i + 1)) ω then
    Real.exp (-a * (passageGrid n (i + 1) : ℝ) - b * η (passageGrid n (i + 1)) ω)
  else 0

noncomputable def crossingSum (η : ℝ≥0 → Ω → ℝ) (a b x : ℝ) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range (n * n), crossingTerm η a b x n i ω

noncomputable def passageWeight (η : ℝ≥0 → Ω → ℝ) (a b x : ℝ) (ω : Ω) :=
  Real.exp (-a * (LISPowerLaw.firstPassageTime (fun s => η s ω) x).toReal -
    b * η (LISPowerLaw.firstPassageTime (fun s => η s ω) x).toNNReal ω)

theorem crossingTerm_meas (hη : IsSubordinatorLM η P ν) (a b x : ℝ) (n i : ℕ) :
    AEMeasurable (crossingTerm η a b x n i) P := by
  let f (p : ℝ × ℝ) := if p.1 ≤ x ∧ x < p.2 then
    Real.exp (-a * (passageGrid n (i + 1) : ℝ) - b * p.2) else 0
  have hf : Measurable f := by
    apply Measurable.ite ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const measurable_snd)) <;> fun_prop
  exact hf.comp_aemeasurable ((subordinator_time_aemeasurable P η ν hη _).prodMk
    (subordinator_time_aemeasurable P η ν hη _))

omit [MeasurableSpace Ω] in
theorem crossingSum_nonneg (η : ℝ≥0 → Ω → ℝ) (a b x : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ crossingSum η a b x n ω := by
  apply Finset.sum_nonneg
  intro i _
  unfold crossingTerm
  split <;> positivity

omit [MeasurableSpace Ω] in
theorem crossingSum_eq (ω : Ω) (a b : ℝ) (n i : ℕ) (hi : i ∈ Finset.range (n * n))
    (hm : Monotone (fun t => η t ω))
    (hc : η (passageGrid n i) ω ≤ x ∧ x < η (passageGrid n (i + 1)) ω) :
    crossingSum η a b x n ω =
      Real.exp (-a * (passageGrid n (i + 1) : ℝ) - b * η (passageGrid n (i + 1)) ω) := by
  unfold crossingSum
  rw [Finset.sum_eq_single_of_mem i hi]
  · exact ite_eq_left hc
  · intro j hj hne
    exact ite_eq_right fun hjc => hne (finite_grid_firstPassage_crossing_unique η ω
      (n * n) (passageGrid n) (fun k => passageGrid_mono n (Nat.le_succ k))
      hm x j hj i hi hjc hc)

/-- Right continuity suffices even when the infimum itself is not a strict crossing. -/
theorem crossingSum_tendsto (hη : IsSubordinatorLM η P ν) (hν : ν ≠ 0)
    (a b : ℝ) (hx : 0 < x) :
    ∀ᵐ ω ∂P, Tendsto (fun n => crossingSum η a b x n ω) atTop (𝓝 (passageWeight η a b x ω)) := by
  have hfin : ∀ᵐ ω ∂P, LISPowerLaw.firstPassageTime (fun s => η s ω) x ≠ ⊤ := by
    rw [ae_iff]
    simpa using firstPassage_finite_ae P η ν hη hν x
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

theorem crossingSum_meas (hη : IsSubordinatorLM η P ν) (a b x : ℝ) (n : ℕ) :
    AEMeasurable (crossingSum η a b x n) P := by
  convert (Finset.range (n*n)).aemeasurable_sum (fun i _ => crossingTerm_meas hη a b x n i) using 1
  funext ω
  simp only [crossingSum, Finset.sum_apply]

theorem passageWeight_meas (hη : IsSubordinatorLM η P ν) (hν : ν ≠ 0)
    (a b : ℝ) (hx : 0 < x) : AEMeasurable (passageWeight η a b x) P :=
  aemeasurable_of_tendsto_metrizable_ae atTop (crossingSum_meas hη a b x)
    (crossingSum_tendsto hη hν a b hx)

theorem crossingTerm_integrable (hη : IsSubordinatorLM η P ν)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ) (n i : ℕ) :
    Integrable (crossingTerm η a b x n i) P := by
  have := hη.1
  apply Integrable.of_bound (crossingTerm_meas hη a b x n i).aestronglyMeasurable 1
  filter_upwards [hη.2.1] with ω hp
  have hn : 0 ≤ η (passageGrid n (i + 1)) ω := by
    rw [← hp.1]; exact hp.2.1 bot_le
  unfold crossingTerm
  split
  · rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
      (NNReal.coe_nonneg _)).trans (mul_nonneg hb hn))
  · simp

/-- For nonnegative penalties the crossing sums are bounded by one. -/
theorem crossingSum_integral_tendsto (hη : IsSubordinatorLM η P ν) (hν : ν ≠ 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x) :
    Tendsto (fun n => ∫ ω, crossingSum η a b x n ω ∂P) atTop
      (𝓝 (∫ ω, passageWeight η a b x ω ∂P)) := by
  have := hη.1
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (crossingSum_meas hη a b x n).aestronglyMeasurable)
    (integrable_const _) ?_ (crossingSum_tendsto hη hν a b hx)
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

/-- Negative penalties are allowed up to the exponential tilt. Fatou's lemma
requires only the separate integrability of the grid terms. -/
theorem passageWeight_upper {aStar : ℝ} (hη : IsSubordinatorLM η P ν) (hν : ν ≠ 0)
    (ha : 0 ≤ a) (haStar : 0 < aStar)
    (hext : Integrable (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
    (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a)
    (hb : -aStar < b) (hx : 0 < x) :
    ∫⁻ ω, ENNReal.ofReal (passageWeight η a b x ω) ∂P ≤
      ENNReal.ofReal (Real.exp (-(aStar + b) * x)) := by
  let F (n : ℕ) (ω : Ω) := ENNReal.ofReal (crossingSum η a b x n ω)
  have hm (n) : AEMeasurable (F n) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (crossingSum_meas hη a b x n)
  have hlim : (fun ω => ENNReal.ofReal (passageWeight η a b x ω)) =ᵐ[P]
      fun ω => liminf (fun n => F n ω) atTop := by
    filter_upwards [crossingSum_tendsto hη hν a b hx] with ω hω
    exact (ENNReal.tendsto_ofReal hω).liminf_eq.symm
  rw [lintegral_congr_ae hlim]
  refine (lintegral_liminf_le' hm).trans (liminf_le_of_frequently_le'
    (Eventually.frequently (Eventually.of_forall fun n => ?_)))
  have hi (i) : Integrable (crossingTerm η a b x n i) P := by
    let t := passageGrid n (i + 1)
    apply (exponential_moment_subordinator P η ν hη haStar hext hval t).1.mono'
      (crossingTerm_meas hη a b x n i).aestronglyMeasurable
    filter_upwards with ω
    unfold crossingTerm
    split
    · next h =>
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
      have ht : 0 < η t ω := hx.trans h.2
      change -a * (t : ℝ) - b * η t ω ≤ aStar * η t ω
      linarith [mul_nonneg ha t.coe_nonneg, mul_pos (show 0 < aStar + b by linarith) ht]
    · simpa using Real.exp_nonneg (aStar * η t ω)
  have his : Integrable (crossingSum η a b x n) P :=
    integrable_finsetSum _ fun i _ => hi i
  unfold F
  rw [← ofReal_integral_eq_lintegral_ofReal his
    (ae_of_all _ (crossingSum_nonneg η a b x n))]
  apply ENNReal.ofReal_le_ofReal
  unfold crossingSum
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact finite_tilt_grid_firstPassage_weight_integral_le P η ν hη ha haStar hext hval
    (n*n) (passageGrid n) (passageGrid n (n*n))
    (fun i => passageGrid_mono n (Nat.le_succ i))
    (fun _ hi => passageGrid_mono n hi) x b (by linarith)

end LISPowerLaw.Proofs.Lemma25

end
