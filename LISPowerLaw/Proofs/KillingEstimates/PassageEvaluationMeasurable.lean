module

public import Mathlib
public import LISPowerLaw.Proofs.KillingEstimates.FirstPassageMeasurable

/-! Measurability of a monotone right-continuous process at a positive random time. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped ENNReal NNReal

namespace LISPowerLaw.Proofs.KillingEstimates

/-- A process value is the supremum of rational levels whose first passage has occurred. -/
theorem process_value_eq_rational_firstPassage_sup
    (ξ : ℝ≥0 → ℝ) (τ : ℝ≥0)
    (hmono : Monotone ξ)
    (hrc : ContinuousWithinAt ξ (Set.Ici τ) τ)
    (hτ : 0 < τ) :
    (ξ τ : EReal) = ⨆ q : ℚ,
      if firstPassageTime ξ (q : ℝ) ≤ (τ : ℝ≥0∞) then ((q : ℝ) : EReal) else ⊥ := by
  let V : EReal := ⨆ q : ℚ,
    if firstPassageTime ξ (q : ℝ) ≤ (τ : ℝ≥0∞) then ((q : ℝ) : EReal) else ⊥
  have hVle : V ≤ (ξ τ : EReal) := by
    apply iSup_le
    intro q
    by_cases hq : firstPassageTime ξ (q : ℝ) ≤ (τ : ℝ≥0∞)
    · have hqv := firstPassageTime_le_time_imp_level_le_value_of_rightContinuous
        ξ (q : ℝ) τ hmono hrc hq
      simpa [hq] using EReal.coe_le_coe hqv
    · simp [hq]
  have hqbelow : ∃ q : ℚ, (q : ℝ) < ξ τ ∧
      firstPassageTime ξ (q : ℝ) ≤ (τ : ℝ≥0∞) := by
    obtain ⟨q, hq⟩ := exists_rat_lt (ξ τ)
    have hpass := firstPassageTime_le_of_crossing_at_time ξ (q : ℝ)
      (τ : ℝ≥0∞) ENNReal.coe_ne_top (by exact_mod_cast hτ) hq
    exact ⟨q, hq, hpass⟩
  have hVbot : V ≠ ⊥ := by
    obtain ⟨q, hq, hpass⟩ := hqbelow
    have hqV : ((q : ℝ) : EReal) ≤ V := by
      exact le_iSup_of_le q (by simp [hpass])
    intro h
    rw [h] at hqV
    have hqbot : ((q : ℝ) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
    exact hqbot (le_bot_iff.mp hqV)
  have hVtop : V ≠ ⊤ := by
    intro h
    rw [h] at hVle
    have htop_le : ⊤ ≤ (ξ τ : EReal) := hVle
    simp at htop_le
  have hVreal : (V.toReal : EReal) = V := EReal.coe_toReal hVtop hVbot
  have hξle : ξ τ ≤ V.toReal := by
    apply le_of_forall_lt
    intro y hy
    obtain ⟨q, hqy, hqξ⟩ := exists_rat_btwn hy
    have hpass := firstPassageTime_le_of_crossing_at_time ξ (q : ℝ)
      (τ : ℝ≥0∞) ENNReal.coe_ne_top (by exact_mod_cast hτ) hqξ
    have hqV : ((q : ℝ) : EReal) ≤ V := le_iSup_of_le q (by simp [hpass])
    rw [← hVreal] at hqV
    have hqVreal : (q : ℝ) ≤ V.toReal := EReal.coe_le_coe_iff.mp hqV
    exact lt_of_lt_of_le hqy hqVreal
  apply le_antisymm
  · calc
      (ξ τ : EReal) ≤ (V.toReal : EReal) := EReal.coe_le_coe hξle
      _ = V := hVreal
  · exact hVle

/-- If the process has a.e. measurable fixed-time values and a.e. monotone right-continuous
paths, its value at any a.e. measurable positive random time is a.e. measurable. -/
theorem aemeasurable_process_at_positive_random_time
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0)
    (hξ : ∀ t, AEMeasurable (fun ω => ξ t ω) P)
    (hmono : ∀ᵐ ω ∂P, Monotone (fun t => ξ t ω))
    (hrc : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => ξ s ω) (Set.Ici t) t)
    (hτ : AEMeasurable τ P)
    (hτpos : ∀ᵐ ω ∂P, 0 < τ ω) :
    AEMeasurable (fun ω => ξ (τ ω) ω) P := by
  let V : Ω → EReal := fun ω => ⨆ q : ℚ,
    if firstPassageTime (fun t => ξ t ω) (q : ℝ) ≤ (τ ω : ℝ≥0∞) then
      ((q : ℝ) : EReal) else ⊥
  have hV : AEMeasurable V P := by
    apply AEMeasurable.iSup
    intro q
    have hpass : AEMeasurable
        (fun ω => firstPassageTime (fun t => ξ t ω) (q : ℝ)) P :=
      aemeasurable_firstPassageTime P ξ (q : ℝ) hmono hξ
    have hpair : AEMeasurable
        (fun ω => (firstPassageTime (fun t => ξ t ω) (q : ℝ), (τ ω : ℝ≥0∞))) P :=
      hpass.prodMk (measurable_coe_nnreal_ennreal.comp_aemeasurable hτ)
    let g : ℝ≥0∞ × ℝ≥0∞ → EReal := fun z =>
      if z.1 ≤ z.2 then ((q : ℝ) : EReal) else ⊥
    have hg : Measurable g := by
      apply Measurable.ite
      · exact measurableSet_le measurable_fst measurable_snd
      · exact measurable_const
      · exact measurable_const
    have hcomp := hg.comp_aemeasurable hpair
    change AEMeasurable
      (fun ω => g (firstPassageTime (fun t => ξ t ω) (q : ℝ),
        (τ ω : ℝ≥0∞))) P
    exact hcomp
  have hEq : V =ᵐ[P] fun ω => (ξ (τ ω) ω : EReal) := by
    filter_upwards [hmono, hrc, hτpos] with ω hmonoω hrcω hτω
    simpa [V] using (process_value_eq_rational_firstPassage_sup
      (fun t => ξ t ω) (τ ω) hmonoω (hrcω (τ ω)) hτω).symm
  simpa using (hV.congr hEq).ereal_toReal

/-- For a subordinator with positive first-passage level, evaluation at its finite passage
time is a.e. measurable. -/
theorem aemeasurable_subordinator_value_at_firstPassageTime
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (x : ℝ) (hx : 0 < x)
    (hsub : IsSubordinatorWithLevyMeasure ξ P ν)
    (hfinite : P {ω | firstPassageTime (fun t => ξ t ω) x = ⊤} = 0) :
    AEMeasurable
      (fun ω => ξ (firstPassageTime (fun t => ξ t ω) x).toNNReal ω) P := by
  have hmono : ∀ᵐ ω ∂P, Monotone (fun t => ξ t ω) := by
    filter_upwards [hsub.2.1] with ω hω
    exact hω.2.1
  have hrc : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => ξ s ω) (Set.Ici t) t := by
    filter_upwards [hsub.2.1] with ω hω
    exact hω.2.2
  have hξ : ∀ t, AEMeasurable (fun ω => ξ t ω) P := by
    intro t
    have hinc : HasLaw (fun ω => ξ (0 + t) ω - ξ 0 ω) (P.map (ξ t)) P :=
      hsub.2.2.1 0 t
    have hdiff : AEMeasurable (fun ω => ξ (0 + t) ω - ξ 0 ω) P := hinc.aemeasurable
    have hEq : (fun ω => ξ (0 + t) ω - ξ 0 ω) =ᵐ[P] fun ω => ξ t ω := by
      filter_upwards [hsub.2.1] with ω hω
      simp [hω.1]
    exact hdiff.congr hEq
  let T : Ω → ℝ≥0∞ := fun ω => firstPassageTime (fun t => ξ t ω) x
  let τ : Ω → ℝ≥0 := fun ω => (T ω).toNNReal
  have hT : AEMeasurable T P := aemeasurable_firstPassageTime P ξ x hmono hξ
  have hτ : AEMeasurable τ P :=
    ENNReal.measurable_toNNReal.comp_aemeasurable hT
  have hτpos : ∀ᵐ ω ∂P, 0 < τ ω := by
    have hfiniteAE : ∀ᵐ ω ∂P, T ω ≠ ⊤ := by
      rw [ae_iff]
      simpa [T] using hfinite
    filter_upwards [hsub.2.1, hfiniteAE] with ω hω hωfin
    have hstart : ξ 0 ω < x := by rw [hω.1]; exact hx
    have hpos := firstPassageTime_pos_of_rightContinuous_start
      (fun t => ξ t ω) x hstart (hω.2.2 0)
    have hcoe : ((T ω).toNNReal : ℝ≥0∞) = T ω := ENNReal.coe_toNNReal hωfin
    have hpos' : 0 < T ω := by simpa [T] using hpos
    rw [← hcoe] at hpos'
    exact ENNReal.coe_pos.mp hpos'
  exact aemeasurable_process_at_positive_random_time P ξ τ hξ hmono hrc hτ hτpos

/-- The passage time together with an exponential weight of the process at passage is a
measurable function on path space. -/
theorem measurable_rational_passage_weight_pair (x ζ : ℝ) :
    Measurable (fun ξ : ℝ≥0 → ℝ =>
      (rationalFirstPassageTime ξ x,
        ENNReal.ofReal (Real.exp (-ζ *
          (⨆ q : ℚ, if rationalFirstPassageTime ξ (q : ℝ) ≤
              rationalFirstPassageTime ξ x then ((q : ℝ) : EReal) else ⊥).toReal)))) := by
  let V : (ℝ≥0 → ℝ) → EReal := fun ξ =>
    ⨆ q : ℚ, if rationalFirstPassageTime ξ (q : ℝ) ≤
      rationalFirstPassageTime ξ x then ((q : ℝ) : EReal) else ⊥
  have hV : Measurable V := by
    apply Measurable.iSup
    intro q
    have hpair : Measurable (fun ξ : ℝ≥0 → ℝ =>
        (rationalFirstPassageTime ξ (q : ℝ), rationalFirstPassageTime ξ x)) :=
      (measurable_rationalFirstPassageTime (q : ℝ)).prodMk
        (measurable_rationalFirstPassageTime x)
    let g : ℝ≥0∞ × ℝ≥0∞ → EReal := fun z =>
      if z.1 ≤ z.2 then ((q : ℝ) : EReal) else ⊥
    have hg : Measurable g := by
      apply Measurable.ite
      · exact measurableSet_le measurable_fst measurable_snd
      · exact measurable_const
      · exact measurable_const
    change Measurable (fun ξ => g
      (rationalFirstPassageTime ξ (q : ℝ), rationalFirstPassageTime ξ x))
    exact hg.comp hpair
  have hW : Measurable (fun v : EReal =>
      ENNReal.ofReal (Real.exp (-ζ * v.toReal))) := by
    fun_prop
  have hW' := hW.comp hV
  exact (measurable_rationalFirstPassageTime x).prodMk hW'

/-- Independence of a full right-continuous subordinator path from a killing variable passes
to the passage time and its exponential overshoot weight. -/
theorem indepFun_firstPassage_weight_of_indep_path
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (K : Ω → ℝ≥0∞) (x ζ : ℝ) (hx : 0 < x)
    (hsub : IsSubordinatorWithLevyMeasure ξ P ν)
    (hfinite : P {ω | firstPassageTime (fun t => ξ t ω) x = ⊤} = 0)
    (hInd : IndepFun K (fun ω t => ξ t ω) P) :
    IndepFun
      (fun ω => (firstPassageTime (fun t => ξ t ω) x,
        ENNReal.ofReal (Real.exp (-ζ *
          ξ (firstPassageTime (fun t => ξ t ω) x).toNNReal ω))))
      K P := by
  let path : Ω → ℝ≥0 → ℝ := fun ω t => ξ t ω
  let T : Ω → ℝ≥0∞ := fun ω => firstPassageTime (path ω) x
  let W : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (-ζ * ξ (T ω).toNNReal ω))
  let F : (ℝ≥0 → ℝ) → ℝ≥0∞ × ℝ≥0∞ := fun f =>
    (rationalFirstPassageTime f x,
      ENNReal.ofReal (Real.exp (-ζ *
        (⨆ q : ℚ, if rationalFirstPassageTime f (q : ℝ) ≤
          rationalFirstPassageTime f x then ((q : ℝ) : EReal) else ⊥).toReal)))
  have hF : Measurable F := measurable_rational_passage_weight_pair x ζ
  have hcomp := hInd.comp measurable_id hF
  have hmono : ∀ᵐ ω ∂P, Monotone (path ω) := by
    filter_upwards [hsub.2.1] with ω hω
    exact hω.2.1
  have hrc : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (path ω) (Set.Ici t) t := by
    filter_upwards [hsub.2.1] with ω hω
    exact hω.2.2
  have hfiniteAE : ∀ᵐ ω ∂P, T ω ≠ ⊤ := by
    rw [ae_iff]
    simpa [T, path] using hfinite
  have hposAE : ∀ᵐ ω ∂P, 0 < T ω := by
    filter_upwards [hsub.2.1] with ω hω
    have hstart : ξ 0 ω < x := by rw [hω.1]; exact hx
    exact firstPassageTime_pos_of_rightContinuous_start (path ω) x hstart
      (hω.2.2 0)
  have hEval : (fun ω => F (path ω)) =ᵐ[P] fun ω => (T ω, W ω) := by
    filter_upwards [hmono, hrc, hfiniteAE, hposAE] with ω hmonoω hrcω hfin hpos
    have hrat (y : ℝ) : rationalFirstPassageTime (path ω) y =
        firstPassageTime (path ω) y := by
      dsimp [path]
      exact (firstPassageTime_eq_ratInf_of_monotone (path ω) y hmonoω).symm
    have hτcoe : ((T ω).toNNReal : ℝ≥0∞) = T ω := ENNReal.coe_toNNReal hfin
    have hτposENN : 0 < ((T ω).toNNReal : ℝ≥0∞) := by
      rw [hτcoe]
      exact hpos
    have hτpos : 0 < (T ω).toNNReal := ENNReal.coe_pos.mp hτposENN
    have hvalue := process_value_eq_rational_firstPassage_sup
      (path ω) (T ω).toNNReal hmonoω (hrcω (T ω).toNNReal) hτpos
    have hvalue' : (path ω (T ω).toNNReal : EReal) =
        ⨆ q : ℚ, if firstPassageTime (path ω) (q : ℝ) ≤ T ω then
          ((q : ℝ) : EReal) else ⊥ := by
      simpa [hτcoe] using hvalue
    have hsup : (⨆ q : ℚ, if rationalFirstPassageTime (path ω) (q : ℝ) ≤
        rationalFirstPassageTime (path ω) x then ((q : ℝ) : EReal) else ⊥) =
        (path ω (T ω).toNNReal : EReal) := by
      simpa only [hrat, T] using hvalue'.symm
    have hsupReal := congrArg EReal.toReal hsup
    have hsupReal' : (⨆ q : ℚ, if rationalFirstPassageTime (path ω) (q : ℝ) ≤
        rationalFirstPassageTime (path ω) x then ((q : ℝ) : EReal) else ⊥).toReal =
        ξ (firstPassageTime (fun t => ξ t ω) x).toNNReal ω := by
      simpa [path, T] using hsupReal
    have hsupReal'' : (⨆ q : ℚ, if firstPassageTime (fun t => ξ t ω) (q : ℝ) ≤
        firstPassageTime (fun t => ξ t ω) x then ((q : ℝ) : EReal) else ⊥).toReal =
        ξ (firstPassageTime (fun t => ξ t ω) x).toNNReal ω := by
      simpa only [hrat] using hsupReal'
    simp [F, path, T, W, hrat, hsupReal'']
  have hcomp' := hcomp.symm
  apply hcomp'.congr'
  · simpa [Function.comp_def, path, T, W] using hEval
  · filter_upwards with ω
    rfl

end LISPowerLaw.Proofs.KillingEstimates

end
