module

public import LISPowerLaw.Proofs.TwoTagBranching.T155Stopping

/-! Sign-sequence reconstruction facts needed to consume the T128 child law. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TwoTagBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

universe u

/-- A measurable sequence representative of a sign relation, choosing `plus` when recorded and
`minus` otherwise. -/
noncomputable def t155_sequenceFromCellSignRelation
    (R : ℕ → Sign → Prop) : ℕ → Sign := by
  classical
  exact fun j => if R j Sign.plus then Sign.plus else Sign.minus

/-- Coordinate evaluation makes the chosen sequence representative measurable. -/
theorem measurable_t155_sequenceFromCellSignRelation :
    Measurable (fun R : ℕ → Sign → Prop => t155_sequenceFromCellSignRelation R) := by
  classical
  apply Measurable.of_eval
  intro j
  dsimp [t155_sequenceFromCellSignRelation]
  have hcond : Measurable (fun R : ℕ → Sign → Prop => R j Sign.plus) :=
    (measurable_pi_apply Sign.plus).comp (measurable_pi_apply j)
  exact Measurable.ite (measurableSet_setOfPred.mpr hcond)
    measurable_const measurable_const

/-- If two sign sequences assign the same signs to every local minimum, they define the same
tagged killing height. -/
theorem t155_taggedKillingHeight_eq_of_MinSign_iff
    (f : C(I, ℝ)) (s₁ s₂ : ℕ → Sign) (t : I)
    (hmin : ∀ m : I, m ∈ Set.Ioo (0 : I) 1 → ∀ sg : Sign,
      MinSign f s₁ m sg ↔ MinSign f s₂ m sg) :
    taggedKillingHeight f s₁ t = taggedKillingHeight f s₂ t := by
  have hset : {h : ℝ | h ∈ branchingHeights f s₁ Sign.minus ∧
      taggedFragmentLength f t h < taggedFragmentLengthLeft f t h -
        taggedFragmentLength f t h} =
      {h : ℝ | h ∈ branchingHeights f s₂ Sign.minus ∧
      taggedFragmentLength f t h < taggedFragmentLengthLeft f t h -
        taggedFragmentLength f t h} := by
    ext h
    simp only [Set.mem_ofPred_eq, branchingHeights]
    constructor
    · rintro ⟨⟨m, hm, hsg, hEq⟩, hlen⟩
      exact ⟨⟨m, hm, (hmin m hm Sign.minus).mp hsg, hEq⟩, hlen⟩
    · rintro ⟨⟨m, hm, hsg, hEq⟩, hlen⟩
      exact ⟨⟨m, hm, (hmin m hm Sign.minus).mpr hsg, hEq⟩, hlen⟩
  unfold taggedKillingHeight
  rw [hset]

/-- The survival event is invariant under changing a sign sequence away from all local minima. -/
theorem t155_taggedSurvival_iff_of_MinSign_iff
    (f : C(I, ℝ)) (s₁ s₂ : ℕ → Sign) (t : I) (ε : Set.Ioi (0 : ℝ))
    (hmin : ∀ m : I, m ∈ Set.Ioo (0 : I) 1 → ∀ sg : Sign,
      MinSign f s₁ m sg ↔ MinSign f s₂ m sg) :
    ((taggedHittingTime f t ε : EReal) < taggedKillingHeight f s₁ t) ↔
      ((taggedHittingTime f t ε : EReal) < taggedKillingHeight f s₂ t) := by
  rw [t155_taggedKillingHeight_eq_of_MinSign_iff f s₁ s₂ t hmin]

/-- The full-interval child relation reconstructs exactly the signs on the interior minima. -/
theorem t155_fullCellRelation_reconstructs_MinSign
    (f : C(I, ℝ)) (s s' : ℕ → Sign)
    (hrep : ∀ j sg,
      cellSignRelation f s 0 1 (by norm_num : (0 : I) < 1) 0 j sg → s' j = sg) :
    ∀ m : I, m ∈ Set.Ioo (0 : I) 1 → ∀ sg : Sign,
      MinSign f s m sg ↔ MinSign f s' m sg := by
  intro m hm sg
  have hsub : subExcursion f 0 1 (by norm_num : (0 : I) < 1) 0 = (fun t : I => f t) := by
    ext t
    simp [subExcursion]
  constructor
  · rintro ⟨j, hj, hjleast, hseq⟩
    have hrel : cellSignRelation f s 0 1 (by norm_num : (0 : I) < 1) 0 j sg := by
      refine ⟨m, m, hm, ?_, ?_, ⟨j, hj, hjleast, hseq⟩⟩
      · simpa [hsub] using hj
      · simp
    exact ⟨j, hj, hjleast, hrep j sg hrel⟩
  · rintro ⟨j, hj, hjleast, hseq⟩
    let sg₀ : Sign := s j
    have hparent : MinSign f s m sg₀ := ⟨j, hj, hjleast, rfl⟩
    have hrel : cellSignRelation f s 0 1 (by norm_num : (0 : I) < 1) 0 j sg₀ := by
      refine ⟨m, m, hm, ?_, ?_, hparent⟩
      · simpa [hsub] using hj
      · simp
    have hseq' : s' j = sg₀ := hrep j sg₀ hrel
    exact ⟨j, hj, hjleast, hseq'.symm.trans hseq⟩
/-- The measurable sign-sequence selector represents every sign in the full-cell relation. -/
theorem t155_sequenceFromFullCellRelation_represents
    (f : C(I, ℝ)) (s : ℕ → Sign) :
    ∀ j sg,
      cellSignRelation f s 0 1 (by norm_num : (0 : I) < 1) 0 j sg →
        t155_sequenceFromCellSignRelation
          (cellSignRelation f s 0 1 (by norm_num : (0 : I) < 1) 0) j = sg := by
  intro j sg hsg
  by_cases hp : cellSignRelation f s 0 1 (by norm_num : (0 : I) < 1) 0 j Sign.plus
  · have hplus : sg = Sign.plus := by
      exact (cellSignRelation_unique_sign f s 0 1 (by norm_num) 0 j hp hsg).symm
    subst sg
    simp [t155_sequenceFromCellSignRelation, hp]
  · have hminus : sg = Sign.minus := by
      cases sg with
      | plus => exact (hp hsg).elim
      | minus => rfl
    subst sg
    simp [t155_sequenceFromCellSignRelation, hp]

/-- Replacing the original sequence by the measurable selector from its full-cell relation
preserves every tagged survival event. -/
theorem t155_taggedSurvival_eq_of_fullCellRelation
    (f : C(I, ℝ)) (s : ℕ → Sign) (t : I) (ε : Set.Ioi (0 : ℝ)) :
    ((taggedHittingTime f t ε : EReal) < taggedKillingHeight f s t) ↔
      ((taggedHittingTime f t ε : EReal) < taggedKillingHeight f
        (t155_sequenceFromCellSignRelation
          (cellSignRelation f s 0 1 (by norm_num : (0 : I) < 1) 0)) t) := by
  exact t155_taggedSurvival_iff_of_MinSign_iff f s
    (t155_sequenceFromCellSignRelation
      (cellSignRelation f s 0 1 (by norm_num : (0 : I) < 1) 0)) t ε
    (t155_fullCellRelation_reconstructs_MinSign f s _
      (t155_sequenceFromFullCellRelation_represents f s))

/-- The T153 upper bound remains valid when survival is read from the measurable sequence
selected out of the full-cell sign relation. -/
theorem t155_fullCellRelation_survival_bound
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P)
    (h153 : GateStatements.prop_estimate_killing.{u})
    (ε : Set.Ioi (0 : ℝ)) :
    P {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
      taggedKillingHeight (e ω)
        (t155_sequenceFromCellSignRelation
          (cellSignRelation (e ω) (s ω) 0 1 (by norm_num : (0 : I) < 1) 0))
        (U ω))} ≤
      ENNReal.ofReal ((ε : ℝ) ^ lambdaLower ⟨p, hp0, hp1⟩) := by
  have hbound := (h153 P p hp0 hp1 e s U he_meas he hs hes hU hUind).1 ε
  have hEq : {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
      taggedKillingHeight (e ω)
        (t155_sequenceFromCellSignRelation
          (cellSignRelation (e ω) (s ω) 0 1 (by norm_num : (0 : I) < 1) 0))
        (U ω))} = {ω | ((taggedHittingTime (e ω) (U ω) ε : EReal) <
      taggedKillingHeight (e ω) (s ω) (U ω))} := by
    ext ω
    exact (t155_taggedSurvival_eq_of_fullCellRelation (e ω) (s ω) (U ω) ε).symm
  rw [hEq]
  exact hbound

/-- T156's variable-cutoff extension pulls back measurably to the relation-valued child state via
the measurable sequence selector. -/
theorem exists_measurable_fullCellRelation_survival_extension
    (h156 : GateStatements.survival_measurableSet) :
    ∃ A : (((I → ℝ) × (ℕ → Sign → Prop) × I) × ℝ) → Prop,
      MeasurableSet {z | A z} ∧
      ∀ (f : C(I, ℝ)) (R : ℕ → Sign → Prop) (t : I)
        (ε : Set.Ioi (0 : ℝ)),
        A ((↑f, (R, t)), (ε : ℝ)) ↔
          ((taggedHittingTime f t ε : EReal) <
            taggedKillingHeight f (t155_sequenceFromCellSignRelation R) t) := by
  obtain ⟨Aseq, hAseq, htrace⟩ :=
    exists_measurable_variable_survival_extension h156
  let F : ((I → ℝ) × (ℕ → Sign → Prop) × I) × ℝ →
      (((I → ℝ) × (ℕ → Sign) × I) × ℝ) := fun z =>
    ((z.1.1, (t155_sequenceFromCellSignRelation z.1.2.1, z.1.2.2)), z.2)
  let A : (((I → ℝ) × (ℕ → Sign → Prop) × I) × ℝ) → Prop := fun z => F z ∈ Aseq
  have hF : Measurable F := by
    dsimp [F]
    exact ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_t155_sequenceFromCellSignRelation.comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_fst)))).prodMk measurable_snd
  refine ⟨A, ?_, ?_⟩
  · exact hAseq.preimage hF
  · intro f R t ε
    exact htrace f (t155_sequenceFromCellSignRelation R) t ε

end LISPowerLaw.Proofs.TwoTagBranching

end
