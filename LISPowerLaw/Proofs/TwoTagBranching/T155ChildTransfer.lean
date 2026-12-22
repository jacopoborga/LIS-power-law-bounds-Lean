module

public import LISPowerLaw.Proofs.TwoTagBranching.T155ChildLaw
public import LISPowerLaw.Proofs.TwoTagBranching.T155ProductBound
public import LISPowerLaw.Proofs.TwoTagBranching.T155StateMeasurable

/-! Transfer the one-child T153 estimate to the measurable child-state product law of T128. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TwoTagBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

universe u

/-- A T153 bound for the original excursion and an independent uniform tag transfers to the
product law of the excursion's full-cell state and a uniform child location. -/
theorem t155_child_state_survival_bound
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
    (h156 : GateStatements.survival_measurableSet) :
    ∃ A : (((I → ℝ) × (ℕ → Sign → Prop) × I) × ℝ) → Prop,
      MeasurableSet {w | A w} ∧
      (∀ (f : C(I, ℝ)) (R : ℕ → Sign → Prop) (t : I)
        (ε : Set.Ioi (0 : ℝ)),
        A ((↑f, (R, t)), (ε : ℝ)) ↔
          ((taggedHittingTime f t ε : EReal) <
            taggedKillingHeight f (t155_sequenceFromCellSignRelation R) t)) ∧
      ∀ δ : Set.Ioi (0 : ℝ),
        (P.map (fun ω => ((fun t => e ω t : I → ℝ),
          cellSignRelation (e ω) (s ω) 0 1 zero_lt_one 0))).prod (volume : Measure I)
          {z | A ((z.1.1, (z.1.2, z.2)), (δ : ℝ))} ≤
            ENNReal.ofReal ((δ : ℝ) ^ lambdaLower ⟨p, hp0, hp1⟩) := by
  obtain ⟨A, hA, htrace⟩ := exists_measurable_fullCellRelation_survival_extension h156
  let X : Ω → (I → ℝ) × (ℕ → Sign → Prop) := fun ω =>
    ((fun t => e ω t), cellSignRelation (e ω) (s ω) 0 1 zero_lt_one 0)
  have hState : AEMeasurable X P :=
    aemeasurable_t155_randomFullCellState P e s
      (ContinuousMap.measurable_iff_eval.mpr he_meas) hs.aemeasurable
  have hStateInd := indepFun_t155_fullCellState_of_raw_indep
    (P := P) e s U hUind
  have hX : HasLaw X (P.map X) P := hasLaw_map hState
  have hmap := t155_map_pair_eq_prod_of_hasLaw_of_indep P X U
    (P.map X) (volume : Measure I) hX hU hStateInd hState hU.aemeasurable
  have hpair : HasLaw (fun ω => (X ω, U ω)) ((P.map X).prod (volume : Measure I)) P :=
    { aemeasurable := hState.prodMk hU.aemeasurable
      map_eq := hmap }
  refine ⟨A, hA, htrace, ?_⟩
  intro δ
  let S : Set (((I → ℝ) × (ℕ → Sign → Prop)) × I) :=
    {z | A ((z.1.1, (z.1.2, z.2)), (δ : ℝ))}
  have hK : Measurable (fun z : ((I → ℝ) × (ℕ → Sign → Prop)) × I =>
      ((z.1.1, (z.1.2, z.2)), (δ : ℝ))) := by fun_prop
  have hS : MeasurableSet S := hA.preimage hK
  have hmeasure := hpair.measure_eq hS
  have hsource : {ω | A (((X ω).1, ((X ω).2, U ω)), (δ : ℝ))} =
      {ω | ((taggedHittingTime (e ω) (U ω) δ : EReal) <
        taggedKillingHeight (e ω)
          (t155_sequenceFromCellSignRelation
            (cellSignRelation (e ω) (s ω) 0 1 zero_lt_one 0)) (U ω))} := by
    ext ω
    exact htrace (e ω) (cellSignRelation (e ω) (s ω) 0 1 zero_lt_one 0) (U ω) δ
  have hbound := t155_fullCellRelation_survival_bound P p hp0 hp1 e s U
    he_meas he hs hes hU hUind h153 δ
  calc
    (P.map X).prod (volume : Measure I) S =
        P {ω | A (((X ω).1, ((X ω).2, U ω)), (δ : ℝ))} := hmeasure.symm
    _ = P {ω | ((taggedHittingTime (e ω) (U ω) δ : EReal) <
        taggedKillingHeight (e ω)
          (t155_sequenceFromCellSignRelation
            (cellSignRelation (e ω) (s ω) 0 1 zero_lt_one 0)) (U ω))} := by
      rw [hsource]
    _ ≤ ENNReal.ofReal ((δ : ℝ) ^ lambdaLower ⟨p, hp0, hp1⟩) := hbound

end LISPowerLaw.Proofs.TwoTagBranching

end
