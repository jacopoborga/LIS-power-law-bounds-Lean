module

public import LISPowerLaw.Proofs.TwoTagBranching.T155JointLaw

/-! Bound joint survival on distinct hitting cells using the two independent children. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TwoTagBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

noncomputable section

universe u

private abbrev Test := (((I → ℝ) × (ℕ → Sign → Prop) × I) × ℝ) → Prop

private def childPass (A : Test) (ε x : ℝ) (z : ChildState) : Prop :=
  A ((z.1.1, (z.1.2, z.2)), ε / x)

private def passSet (A : Test) (ε : ℝ) : Set ((ℝ × ℝ) × ChildState × ChildState) :=
  {z | (0 < z.1.1 ∧ 0 < z.1.2) ∧
    childPass A ε z.1.1 z.2.1 ∧ childPass A ε z.1.2 z.2.2}

private theorem pass_of_survival (A : Test)
    (htrace : ∀ (f : C(I, ℝ)) (R : ℕ → Sign → Prop) (t : I) (δ : Set.Ioi (0 : ℝ)),
      A ((↑f, (R, t)), (δ : ℝ)) ↔ (taggedHittingTime f t δ : EReal) <
        taggedKillingHeight f (t155_sequenceFromCellSignRelation R) t)
    (f : C(I, ℝ)) (s : ℕ → Sign) (t : I) (a : ℝ) (ε : Set.Ioi (0 : ℝ))
    (ht : t ∈ excursionFragment f a) (ha : a ≤ taggedHittingTime f t ε)
    (hs : (taggedHittingTime f t ε : EReal) < taggedKillingHeight f s t) :
    0 < taggedFragmentLength f t a ∧
    childPass A ε (taggedFragmentLength f t a) (projectChild (childAt f s t a)) := by
  have hn : (taggedCell f t a).Nonempty := ⟨t, mem_connectedComponentIn ht⟩
  have hlt := taggedCell_endpoint_length_pos_of_nonempty f t a hn
  obtain ⟨g, w, δ, hg, hw, hδ, hsurv⟩ := t155_survive_child f s t a hlt
    (taggedCell_eq_Ioo_endpoints f t a hn) ε ha hs
  refine ⟨ENNReal.toReal_pos (FragmentCells.volume_taggedCell_pos ht).ne' (measure_ne_top _ _), ?_⟩
  unfold childAt
  rw [dite_eq_left hlt]
  simp only [childPass, projectChild, cellChild, ← hg, ← hw, ← hδ, Set.projIcc_val]
  exact (htrace g _ w δ).mpr hsurv

private theorem passSet_mem (A : Test)
    (htrace : ∀ (f : C(I, ℝ)) (R : ℕ → Sign → Prop) (t : I) (δ : Set.Ioi (0 : ℝ)),
      A ((↑f, (R, t)), (δ : ℝ)) ↔ (taggedHittingTime f t δ : EReal) <
        taggedKillingHeight f (t155_sequenceFromCellSignRelation R) t)
    (f : C(I, ℝ)) (s : ℕ → Sign) (u v : I) (ε : Set.Ioi (0 : ℝ))
    (hg : twoTagSeparatingGuard f u v ∧ 0 < twoTagIntervalMinimum f u v)
    (hs : (taggedHittingTime f u ε : EReal) < taggedKillingHeight f s u ∧
      (taggedHittingTime f v ε : EReal) < taggedKillingHeight f s v)
    (hne : taggedCell f u (taggedHittingTime f u ε) ≠
      taggedCell f v (taggedHittingTime f v ε)) :
    (splitLengths f u v, childPair f s u v) ∈ passSet A ε := by
  obtain ⟨ha, hu, hv, _, hpre⟩ := t155_split_facts f u v hg.1 hg.2
  obtain ⟨h₁, h₂⟩ := t155_hit_after_split f u v _ hpre ε hne
  have hp := pass_of_survival A htrace f s u _ ε hu h₁ hs.1
  have hq := pass_of_survival A htrace f s v _ ε hv h₂ hs.2
  simp only [splitLengths, childPair, ha]
  exact ⟨⟨hp.1, hq.1⟩, hp.2, hq.2⟩

theorem t155_distinct_bound
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U V : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P) (hV : HasLaw V (volume : Measure I) P)
    (hUV : IndepFun U V P)
    (hUVind : IndepFun (fun ω => (U ω, V ω)) (fun ω => ((fun t => e ω t), s ω)) P)
    (h128 : GateStatements.excursion_strong_branching.{u})
    (h153 : GateStatements.prop_estimate_killing.{u})
    (h156 : GateStatements.survival_measurableSet)
    (hUm : Measurable U) (hVm : Measurable V) (ε : Set.Ioi (0 : ℝ)) :
    P ({ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (U ω)) ∧
        ((taggedHittingTime (e ω) (V ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (V ω))} ∩
        {ω | taggedCell (e ω) (U ω) (taggedHittingTime (e ω) (U ω) ε) ≠
          taggedCell (e ω) (V ω) (taggedHittingTime (e ω) (V ω) ε)}) ≤
      ENNReal.ofReal ((ε : ℝ) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩)) *
        ∫⁻ ω, splitWeight (lambdaLower ⟨p, hp0, hp1⟩)
          (splitLengths (e ω) (U ω) (V ω)) ∂P := by
  let l := lambdaLower ⟨p, hp0, hp1⟩
  let μ := P.map fun ω => fullState (e ω) (s ω)
  let Q : Measure ChildState := μ.prod volume
  let X := fun ω => splitLengths (e ω) (U ω) (V ω)
  have hem := ContinuousMap.measurable_iff_eval.mpr he_meas
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (aemeasurable_t155_randomFullCellState
      P e s hem hs.aemeasurable)).2 inferInstance
  have hQ : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have hX : Measurable X := measurable_t155_twoTagStoppedCellLengths e U V hem hUm hVm
  obtain ⟨Y, hY, heq, hjoint⟩ := t155_joint_law P p hp0 hp1 e s U V he_meas he hs hes
    hU hV hUV hUVind h128 hUm hVm
  obtain ⟨A, hA, htrace, hfiber⟩ := t155_two_child_state_survival_bound P p hp0 hp1
    e s U he_meas he hs hes hU (twoTag_indep_state hUVind).1 h153 h156
  have hE : MeasurableSet (passSet A ε) :=
    ((measurableSet_lt measurable_const measurable_fst.fst).inter
      (measurableSet_lt measurable_const measurable_fst.snd)).inter
      (measurableSet_t155_two_child_variable_scaled_event A hA Prod.fst Prod.snd
        measurable_fst measurable_snd ε)
  have hf (x : ℝ × ℝ) : Q.prod Q {z | (x, z) ∈ passSet A ε} ≤
      ENNReal.ofReal ((ε : ℝ) ^ (2 * l) * (x.1 * x.2) ^ (-l)) := by
    by_cases hx : 0 < x.1 ∧ 0 < x.2
    · refine le_trans (measure_mono ?_) (hfiber ε x.1 x.2 ε.2 hx.1 hx.2)
      exact fun _ h => h.2
    · simp [passSet, hx]
  have hb := t155_restricted_joint_two_child_bound P Set.univ X Y (P.map X) Q (passSet A ε)
    hE (hX.prodMk hY) (by rw [Measure.restrict_univ]; exact hjoint)
    ε l Prod.fst Prod.snd hf
  refine le_trans (measure_mono_ae ?_) (le_trans hb (le_of_eq ?_))
  · filter_upwards [ae_t155_good_branch P e s U V he_meas he hs.aemeasurable
      hU hV hUV hUVind, heq] with ω hg hω
    rintro ⟨hs', hne⟩
    refine ⟨Set.mem_univ _, ?_⟩
    change (X ω, Y ω) ∈ passSet A ε
    rw [hω]
    exact passSet_mem A htrace _ _ _ _ ε hg hs' hne
  · have hpow := Real.rpow_nonneg ε.2.le (2 * l)
    simp only [ENNReal.ofReal_mul hpow]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact congrArg (ENNReal.ofReal ((ε : ℝ) ^ (2 * l)) * ·)
      (lintegral_map (measurable_splitWeight l) hX)

end

end LISPowerLaw.Proofs.TwoTagBranching

end
