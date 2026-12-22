module

public import LISPowerLaw.Proofs.Paper.Lemma25Exact.Telescope

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Lemma25Exact

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
  LISPowerLaw.Proofs.Lemma25
open scoped unitInterval ENNReal NNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {η : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))} {d : ℝ≥0}
  {a b x k : ℝ}

variable {u : ℝ} (h : IsSubordinatorWithDriftAndLevyMeasure η P d ν)
  (hν : ν ≠ 0) (hx : 0 < x)
  (hm : ∀ t, Integrable (fun ω => discount a (-u) t (η t ω)) P ∧
    (∫ ω, discount a (-u) t (η t ω) ∂P) = 1)

include h hν hx hm in
theorem stopped_density :
    Integrable (passageWeight η a (-u) x) P ∧
    (∫ ω, passageWeight η a (-u) x ω ∂P) ≤ 1 := by
  have hi (n i : ℕ) : Integrable (crossingTerm η a (-u) x n i) P := by
    apply (hm (passageGrid n (i+1))).1.mono'
      (drift_crossingTerm_meas h a (-u) x n i).aestronglyMeasurable
    filter_upwards with ω
    unfold crossingTerm discount
    split <;> simp [abs_of_pos, Real.exp_pos, Real.exp_nonneg]
  have hb (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (crossingSum η a (-u) x n ω) ∂P) ≤ 1 := by
    have hs : Integrable (crossingSum η a (-u) x n) P :=
      integrable_finsetSum _ fun i _ => hi n i
    rw [← ofReal_integral_eq_lintegral_ofReal hs (ae_of_all _ (crossingSum_nonneg _ _ _ _ _)),
      grid_identity h hx n (fun t => (hm t).1), (hm _).2, sub_self, zero_mul, add_zero]
    apply ENNReal.ofReal_le_one.mpr
    let t := passageGrid n (n*n)
    have hit : Integrable (fun ω => above a (-u) x t (η t ω)) P :=
      (hm t).1.mono' ((above_meas _ _ _ _).comp_aemeasurable
        (eval_meas h t)).aestronglyMeasurable (ae_of_all _ fun _ => above_le _ _ _ _ _)
    refine (integral_mono hit (hm t).1 ?_).trans_eq (hm t).2
    exact fun ω => (le_abs_self _).trans (above_le _ _ _ _ _)
  let F (n : ℕ) (ω : Ω) := ENNReal.ofReal (crossingSum η a (-u) x n ω)
  have hf (n) : AEMeasurable (F n) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (drift_crossingSum_meas h a (-u) x n)
  have hl : (fun ω => ENNReal.ofReal (passageWeight η a (-u) x ω)) =ᵐ[P]
      fun ω => liminf (fun n => F n ω) atTop := by
    filter_upwards [drift_crossingSum_tendsto h hν a (-u) hx] with ω hw
    exact (ENNReal.tendsto_ofReal hw).liminf_eq.symm
  have hle : (∫⁻ ω, ENNReal.ofReal (passageWeight η a (-u) x ω) ∂P) ≤ 1 := by
    rw [lintegral_congr_ae hl]
    exact (lintegral_liminf_le' hf).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hb).frequently)
  have hn : 0 ≤ᵐ[P] passageWeight η a (-u) x := ae_of_all _ fun _ => Real.exp_nonneg _
  have hint := (lintegral_ofReal_ne_top_iff_integrable
    (drift_passageWeight_meas h hν a (-u) hx).aestronglyMeasurable hn).mp
      (hle.trans_lt ENNReal.one_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hint hn] at hle
  exact ⟨hint, ENNReal.ofReal_le_one.mp hle⟩

include h hν hx hm in
theorem passage_upper (hb : -u < b) :
    Integrable (passageWeight η a b x) P ∧
    (∫ ω, passageWeight η a b x ω ∂P) ≤ Real.exp (-(u + b) * x) := by
  obtain ⟨hi, hle⟩ := stopped_density h hν hx hm
  let c := Real.exp (-(u+b) * x)
  have hmaj : ∀ᵐ ω ∂P, ‖passageWeight η a b x ω‖ ≤ c * passageWeight η a (-u) x ω := by
    filter_upwards [h.2.1, finite_passage h hν x] with ω hw hf
    have hs := firstPassage_state_ge_level_of_ne_top η ω x hw.2.1 hw.2.2 hf
    unfold c passageWeight
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add, Real.exp_le_exp]
    linarith [mul_nonneg (show 0 ≤ u+b by linarith) (sub_nonneg.mpr hs)]
  have hi' := (hi.const_mul c).mono'
    (drift_passageWeight_meas h hν a b hx).aestronglyMeasurable hmaj
  refine ⟨hi', (integral_mono_ae hi' (hi.const_mul c)
    (hmaj.mono fun _ hw => (le_abs_self _).trans hw)).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_of_le_one_right (Real.exp_nonneg _) hle

end

end LISPowerLaw.Proofs.Paper.Lemma25Exact

end

