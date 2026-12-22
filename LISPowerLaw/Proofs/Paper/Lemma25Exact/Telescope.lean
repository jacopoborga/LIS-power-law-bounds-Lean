module

public import LISPowerLaw.Proofs.Paper.Lemma25Exact.Grid

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Lemma25Exact

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
  LISPowerLaw.Proofs.Lemma25
open scoped unitInterval ENNReal NNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {η : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))} {d : ℝ≥0}
  {a b x k : ℝ}

variable (h : IsSubordinatorWithDriftAndLevyMeasure η P d ν)

include h in
theorem state_independent (s t : ℝ≥0) :
    IndepFun (η s) (fun ω => η (s+t) ω - η s ω) P := by
  let starts : Fin 2 → ℝ≥0 := ![0, s]
  let ends : Fin 2 → ℝ≥0 := ![s, s + t]
  have hle : ∀ i, starts i ≤ ends i := by
    intro i
    fin_cases i <;> simp [starts, ends]
  have hdisj : ∀ i j, i ≠ j → ends i ≤ starts j ∨ ends j ≤ starts i := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [starts, ends]
  have hInc := h.2.2.1.2 2 starts ends hle hdisj
  have hPair : IndepFun (fun ω => η s ω - η 0 ω)
      (fun ω => η (s + t) ω - η s ω) P := by
    simpa [starts, ends] using
      hInc.indepFun (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  have hfirst : (fun ω => η s ω - η 0 ω) =ᵐ[P] fun ω => η s ω := by
    filter_upwards [h.2.1] with ω hω
    rcases hω with ⟨hzero, _, _⟩
    simp [hzero]
  have hsecond : (fun ω => η (s + t) ω - η s ω) =ᵐ[P]
      fun ω => η (s + t) ω - η s ω := Filter.EventuallyEq.rfl
  apply hPair.congr hfirst hsecond

def above (a b x : ℝ) (t : ℝ≥0) (z : ℝ) := if x < z then discount a b t z else 0

def tail (P : Measure Ω) (η : ℝ≥0 → Ω → ℝ) (a b x : ℝ) (t : ℝ≥0) :=
  ∫ ω, above a b x t (η t ω) ∂P

theorem above_meas (a b x : ℝ) (t : ℝ≥0) : Measurable (above a b x t) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_discount a b t) measurable_const

theorem above_le (a b x : ℝ) (t : ℝ≥0) (z : ℝ) :
    ‖above a b x t z‖ ≤ discount a b t z := by
  unfold above discount
  split <;> simp [abs_of_pos, Real.exp_pos, Real.exp_nonneg]

include h in
theorem crossing_step (s t : ℝ≥0) (x : ℝ)
    (hi : ∀ t, Integrable (fun ω => discount a b t (η t ω)) P) :
    (∫ ω, (if η s ω ≤ x ∧ x < η (s+t) ω then discount a b (s+t) (η (s+t) ω)
      else 0) ∂P) =
      tail P η a b x (s+t) - tail P η a b x s * (∫ ω, discount a b t (η t ω) ∂P) := by
  have := h.1
  let F := above a b x s
  let G := discount a b t
  let D := fun ω => η (s+t) ω - η s ω
  have hd := h.2.2.1.1 s t
  have hf := above_meas a b x s
  have hg := measurable_discount a b t
  have hm := eval_meas h s
  have hfac := (state_independent h s t).integral_fun_comp_mul_comp hm
    hd.aemeasurable hf.aestronglyMeasurable hg.aestronglyMeasurable
  have hG : (∫ ω, discount a b t (η (s+t) ω - η s ω) ∂P) = ∫ ω, discount a b t (η t ω) ∂P :=
    (hd.integral_comp hg.aestronglyMeasurable).trans (integral_map (eval_meas h t) hg.aestronglyMeasurable)
  rw [hG] at hfac
  have halg (ω : Ω) : discount a b s (η s ω) * G (D ω) = discount a b (s+t) (η (s+t) ω) := by
    simp only [G, D, discount, NNReal.coe_add, ← Real.exp_add]
    congr 1
    ring
  have hi₁ := (hi (s+t)).mono'
    ((above_meas a b x (s+t)).comp_aemeasurable (eval_meas h (s+t))).aestronglyMeasurable
    (ae_of_all _ fun ω => above_le a b x (s+t) (η (s+t) ω))
  have hi₂ : Integrable (fun ω => F (η s ω) * G (D ω)) P := by
    apply (hi (s+t)).mono' ((hf.comp_aemeasurable hm).mul
      (hg.comp_aemeasurable hd.aemeasurable)).aestronglyMeasurable
    filter_upwards with ω
    change ‖F (η s ω) * G (D ω)‖ ≤ _
    rw [← halg, norm_mul, Real.norm_of_nonneg (show 0 ≤ G (D ω) from Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right (above_le _ _ _ _ _) (Real.exp_nonneg _)
  unfold tail
  rw [← hfac]
  refine Eq.trans ?_ (integral_sub hi₁ hi₂)
  apply integral_congr_ae
  filter_upwards [h.2.1] with ω hw
  change _ = above a b x (s+t) (η (s+t) ω) - F (η s ω) * G (D ω)
  by_cases hx : x < η s ω
  · have ht := hx.trans_le (hw.2.1 (le_self_add : s ≤ s+t))
    simp only [F, above, hx, ht, not_le.mpr hx, false_and, ite_false, ite_true, halg, sub_self]
  · simp [F, above, hx, le_of_not_gt hx]

include h in
theorem grid_identity (hx : 0 < x) (n : ℕ)
    (hi : ∀ t, Integrable (fun ω => discount a b t (η t ω)) P) :
    (∫ ω, crossingSum η a b x n ω ∂P) =
      tail P η a b x (passageGrid n (n*n)) +
      (1 - ∫ ω, discount a b (n : ℝ≥0)⁻¹ (η (n : ℝ≥0)⁻¹ ω) ∂P) *
      ∑ i ∈ Finset.range (n*n), tail P η a b x (passageGrid n i) := by
  let T (i : ℕ) := tail P η a b x (passageGrid n i)
  let c := ∫ ω, discount a b (n : ℝ≥0)⁻¹ (η (n : ℝ≥0)⁻¹ ω) ∂P
  have hz : T 0 = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h.2.1] with ω hw
    simp [above, passageGrid, hw.1, hx.not_gt]
  have hi' (i) : Integrable (crossingTerm η a b x n i) P := by
    apply (hi (passageGrid n (i+1))).mono' (drift_crossingTerm_meas h a b x n i).aestronglyMeasurable
    filter_upwards with ω
    unfold crossingTerm discount
    split <;> simp [abs_of_pos, Real.exp_pos, Real.exp_nonneg]
  have he (i : ℕ) : (∫ ω, crossingTerm η a b x n i ω ∂P) =
      (T (i+1) - T i) + (1-c) * T i := by
    have ht := crossing_step h (passageGrid n i) (n : ℝ≥0)⁻¹ x hi
    rw [show passageGrid n i + (n : ℝ≥0)⁻¹ = passageGrid n (i+1) by
      simp [passageGrid, add_div]] at ht
    refine ht.trans ?_
    dsimp [T, c]
    ring
  unfold crossingSum
  rw [integral_finsetSum _ (fun i _ => hi' i)]
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_range_sub, hz, sub_zero, ← Finset.mul_sum]


end

end LISPowerLaw.Proofs.Paper.Lemma25Exact

end

