module

public import LISPowerLaw.Proofs.Paper.HausdorffDim.Cover
public import LISPowerLaw.Proofs.Paper.HausdorffDim.Holder

/-! Countable window covers and Brownian time reversal. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.HausdorffDim

open LISPowerLaw MeasureTheory ProbabilityTheory Filter Topology Set
open scoped unitInterval ENNReal NNReal

noncomputable section

open BridgeLaw Regularity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ}

def rightBad (f : I → ℝ) : Set I :=
  {t | ¬ ∀ ε : ℝ, 0 < ε → ∃ s : I, t < s ∧ (s : ℝ) < t + ε ∧ f s < f t}

theorem rightBad_subset (f : I → ℝ) : rightBad f ⊆ {1} ∪ ⋃ n, rightMin f (mesh n) := by
  intro t ht
  by_cases h : t = 1
  · exact Or.inl h
  have ht1 : (t : ℝ) < 1 := t.2.2.lt_of_ne fun he => h (Subtype.ext he)
  change ¬ ∀ ε : ℝ, 0 < ε → ∃ s : I, t < s ∧ (s : ℝ) < t + ε ∧ f s < f t at ht
  push Not at ht
  obtain ⟨ε,hε,hdrop⟩ := ht
  obtain ⟨n,hn⟩ := (mesh_limit.eventually (gt_mem_nhds
    (show 0 < min ε (1-(t : ℝ)) / 2 by have := sub_pos.mpr ht1; positivity))).exists
  have h₁ := min_le_left ε (1-(t : ℝ))
  have h₂ := min_le_right ε (1-(t : ℝ))
  refine Or.inr (mem_iUnion.mpr ⟨n, by linarith, fun s hts hs => ?_⟩)
  rcases hts.eq_or_lt with rfl | hts
  · exact le_rfl
  exact hdrop s hts (by linarith)

omit [IsProbabilityMeasure P] in
theorem unit_meas (hW : IsBrownianReal W P) (hc : ∀ ω, Continuous fun t => W t ω) :
    AEMeasurable (brownianUnitPath W hc) P :=
  aemeasurable_continuous_path (X := fun ω t => W (t : ℝ).toNNReal ω)
    (fun _ => hW.aemeasurable _) (fun ω => (brownianUnitPath W hc ω).continuous)

theorem ae_dimH_rightBad (hW : IsBrownianReal W P) (hc : ∀ ω, Continuous fun t => W t ω)
    {r : ℝ≥0} (hr : 0 < r) (hr' : (r : ℝ) < 1/2) :
    ∀ᵐ f : C(I, ℝ) ∂P.map (brownianUnitPath W hc), dimH (rightBad f) ≤ ENNReal.ofNNReal (1 - r) := by
  have hh : ∀ᵐ f : C(I, ℝ) ∂P.map (brownianUnitPath W hc), ∃ C, HolderWith C r f :=
    (ae_map_iff (unit_meas hW hc) (measurableSet_holder r)).mpr (ae_holder_unit hW hc hr hr')
  have hd : ∀ᵐ f : C(I, ℝ) ∂P.map (brownianUnitPath W hc), ∀ n : ℕ,
      dimH (rightMin f (mesh n)) ≤ ENNReal.ofNNReal (1 - r) := by
    apply ae_all_iff.mpr
    intro n
    have hm := mesh_pos n
    exact ae_dimH_rightMin hm (A := dropConstant (mesh n))
      (fun u _ hx => measure_smallDrop hW hc u hm hx) (by linarith) hh
  filter_upwards [hd] with f hf
  refine (dimH_mono (rightBad_subset f)).trans ?_
  rw [dimH_union, dimH_singleton, dimH_iUnion]
  exact max_le bot_le (iSup_le hf)

def reversePath (f : C(I, ℝ)) : C(I, ℝ) :=
  ⟨fun t => f (unitInterval.symm t) - f 1,
    (f.continuous.comp unitInterval.continuous_symm).sub continuous_const⟩

theorem measurable_reversePath : Measurable reversePath := by
  exact ContinuousMap.measurable_iff_eval.mpr fun t => (continuous_eval_const (unitInterval.symm t)).measurable.sub
    (continuous_eval_const 1).measurable

theorem reverse_dimH (f : C(I, ℝ)) :
    dimH (exceptional f) ≤ max (dimH (rightBad f)) (dimH (rightBad (reversePath f))) := by
  have hi : Isometry unitInterval.symm := by
    apply Isometry.of_dist_eq
    intro x y
    change |(unitInterval.symm x : ℝ) - unitInterval.symm y| = |(x : ℝ) - y|
    rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq, sub_sub_sub_cancel_left, abs_sub_comm]
  rw [← hi.dimH_image (rightBad (reversePath f)), ← dimH_union]
  apply dimH_mono
  intro t ht
  by_contra h
  have hr : ∀ ε : ℝ, 0 < ε → ∃ s : I, t < s ∧ (s : ℝ) < t + ε ∧ f s < f t :=
    not_not.mp (fun hb => h (Or.inl hb))
  have hl : unitInterval.symm t ∉ rightBad (reversePath f) :=
    fun hb => h (Or.inr ⟨_, hb, unitInterval.symm_symm t⟩)
  unfold rightBad at hl
  simp only [mem_ofPred_eq, not_not] at hl
  apply ht
  intro ε hε
  obtain ⟨s,hs,hst,hf⟩ := hl ε hε
  refine ⟨⟨unitInterval.symm s, ?_, ?_, ?_⟩, hr ε hε⟩
  · rw [unitInterval.coe_symm_eq] at hst ⊢
    linarith
  · simpa using unitInterval.strictAnti_symm hs
  · simpa [reversePath] using hf

theorem ae_dimH_unit (hW : IsBrownianReal W P) (hc : ∀ ω, Continuous fun t => W t ω)
    {r : ℝ≥0} (hr : 0 < r) (hr' : (r : ℝ) < 1/2) :
    ∀ᵐ f : C(I, ℝ) ∂P.map (brownianUnitPath W hc),
      dimH (exceptional f) ≤ ENNReal.ofNNReal (1 - r) := by
  let V : ℝ≥0 → Ω → ℝ := fun t ω => -brownianTimeReverseAt W 1 t ω
  have hV : IsBrownianReal V P := (isBrownianReal_brownianTimeReverseAt hW 1).neg
  have hv : ∀ ω, Continuous fun t => V t ω := by
    intro ω
    apply Continuous.neg
    have hleft : Continuous fun t : ℝ≥0 => W 1 ω - W (1 - t) ω :=
      continuous_const.sub ((hc ω).comp (continuous_const.sub continuous_id))
    have hright : Continuous fun t : ℝ≥0 => W t ω - W 0 ω :=
      (hc ω).sub continuous_const
    apply hleft.if _ hright
    intro t ht
    have he : t = 1 := frontier_Iic_subset _ ht
    simp [he]
  have heq : reversePath ∘ brownianUnitPath W hc = brownianUnitPath V hv := by
    funext ω
    ext t
    have ht : (t : ℝ).toNNReal ≤ 1 := by simpa using Real.toNNReal_le_toNNReal t.2.2
    have hs : (unitInterval.symm t : ℝ).toNNReal = 1 - (t : ℝ).toNNReal := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (unitInterval.symm t).2.1, unitInterval.coe_symm_eq,
        NNReal.coe_sub ht, NNReal.coe_one, Real.coe_toNNReal _ t.2.1]
    change W (unitInterval.symm t : ℝ).toNNReal ω - W (1 : ℝ).toNNReal ω =
      -brownianTimeReverseAt W 1 (t : ℝ).toNNReal ω
    rw [hs, Real.toNNReal_one, brownianTimeReverseAt, ite_eq_left ht, neg_sub]
  have hmap : (P.map (brownianUnitPath W hc)).map reversePath =
      P.map (brownianUnitPath V hv) := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_reversePath.aemeasurable (unit_meas hW hc), heq]
  have hl := ae_dimH_rightBad hV hv hr hr'
  rw [← hmap] at hl
  filter_upwards [ae_dimH_rightBad hW hc hr hr',
    ae_of_ae_map measurable_reversePath.aemeasurable hl] with f hf hg
  exact (reverse_dimH f).trans (max_le hf hg)

end

end LISPowerLaw.Proofs.Paper.HausdorffDim

end
