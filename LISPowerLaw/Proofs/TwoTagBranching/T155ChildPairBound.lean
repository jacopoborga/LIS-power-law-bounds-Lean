module

public import LISPowerLaw.Proofs.TwoTagBranching.T155ChildTransfer

/-! The fixed stopped-length fiber estimate for two independent T128 children. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TwoTagBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

universe u

/-- Under the product child law, T153 at the two fixed scaled cutoffs gives the inverse-length
factor required for the T126 compensation bound. The measurable extension is common to all
cutoffs. -/
theorem t155_two_child_state_survival_bound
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
        (δ : Set.Ioi (0 : ℝ)),
        A ((↑f, (R, t)), (δ : ℝ)) ↔
          ((taggedHittingTime f t δ : EReal) <
            taggedKillingHeight f (t155_sequenceFromCellSignRelation R) t)) ∧
      ∀ (ε F₁ F₂ : ℝ), 0 < ε → 0 < F₁ → 0 < F₂ →
        ((P.map (fun ω => ((fun t => e ω t : I → ℝ),
          cellSignRelation (e ω) (s ω) 0 1 zero_lt_one 0))).prod (volume : Measure I)).prod
          ((P.map (fun ω => ((fun t => e ω t : I → ℝ),
            cellSignRelation (e ω) (s ω) 0 1 zero_lt_one 0))).prod (volume : Measure I))
          ({z | A ((z.1.1, (z.1.2, z.2)), (ε / F₁ : ℝ))} ×ˢ
            {z | A ((z.1.1, (z.1.2, z.2)), (ε / F₂ : ℝ))}) ≤
          ENNReal.ofReal (ε ^ (2 * lambdaLower ⟨p, hp0, hp1⟩) *
            (F₁ * F₂) ^ (-lambdaLower ⟨p, hp0, hp1⟩)) := by
  obtain ⟨A, hA, htrace, hbound⟩ := t155_child_state_survival_bound
    P p hp0 hp1 e s U he_meas he hs hes hU hUind h153 h156
  let X : Ω → (I → ℝ) × (ℕ → Sign → Prop) := fun ω =>
    ((fun t => e ω t), cellSignRelation (e ω) (s ω) 0 1 zero_lt_one 0)
  let μ : Measure ((I → ℝ) × (ℕ → Sign → Prop)) := P.map X
  let Q : Measure (((I → ℝ) × (ℕ → Sign → Prop)) × I) := μ.prod (volume : Measure I)
  refine ⟨A, hA, htrace, ?_⟩
  intro ε F₁ F₂ hε hF₁ hF₂
  let δ₁ : Set.Ioi (0 : ℝ) := ⟨ε / F₁, div_pos hε hF₁⟩
  let δ₂ : Set.Ioi (0 : ℝ) := ⟨ε / F₂, div_pos hε hF₂⟩
  let S₁ : Set (((I → ℝ) × (ℕ → Sign → Prop)) × I) :=
    {z | A ((z.1.1, (z.1.2, z.2)), (δ₁ : ℝ))}
  let S₂ : Set (((I → ℝ) × (ℕ → Sign → Prop)) × I) :=
    {z | A ((z.1.1, (z.1.2, z.2)), (δ₂ : ℝ))}
  have hS₁ : MeasurableSet S₁ := by
    apply hA.preimage
    fun_prop
  have hS₂ : MeasurableSet S₂ := by
    apply hA.preimage
    fun_prop
  have hQ₁ : Q S₁ ≤ ENNReal.ofReal ((ε / F₁) ^ lambdaLower ⟨p, hp0, hp1⟩) := by
    simpa [Q, μ, S₁, δ₁] using hbound δ₁
  have hQ₂ : Q S₂ ≤ ENNReal.ofReal ((ε / F₂) ^ lambdaLower ⟨p, hp0, hp1⟩) := by
    simpa [Q, μ, S₂, δ₂] using hbound δ₂
  have hprod := t155_two_child_scaled_survival_bound Q Q S₁ S₂ ε F₁ F₂
    (lambdaLower ⟨p, hp0, hp1⟩)
    hS₁ hS₂ hε hF₁ hF₂ hQ₁ hQ₂
  simpa [Q, S₁, S₂, δ₁, δ₂] using hprod

/-- The joint length and child-state survival test with variable inverse-length cutoffs is
measurable. This is the test function needed when the T128 rectangle identity is extended to
the stopped-length/child product law. -/
theorem measurableSet_t155_two_child_variable_scaled_event
    (A : (((I → ℝ) × (ℕ → Sign → Prop) × I) × ℝ) → Prop)
    (hA : MeasurableSet {w | A w})
    (F₁ F₂ : ℝ × ℝ → ℝ) (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (ε : ℝ) :
    MeasurableSet {w : (ℝ × ℝ) ×
        ((((I → ℝ) × (ℕ → Sign → Prop)) × I) ×
          (((I → ℝ) × (ℕ → Sign → Prop)) × I)) |
      A ((w.2.1.1.1, (w.2.1.1.2, w.2.1.2)), (ε / F₁ w.1 : ℝ)) ∧
      A ((w.2.2.1.1, (w.2.2.1.2, w.2.2.2)), (ε / F₂ w.1 : ℝ))} := by
  have h₁ : Measurable fun w : (ℝ × ℝ) ×
      ((((I → ℝ) × (ℕ → Sign → Prop)) × I) ×
        (((I → ℝ) × (ℕ → Sign → Prop)) × I)) =>
      ((w.2.1.1.1, (w.2.1.1.2, w.2.1.2)), (ε / F₁ w.1 : ℝ)) := by
    fun_prop
  have h₂ : Measurable fun w : (ℝ × ℝ) ×
      ((((I → ℝ) × (ℕ → Sign → Prop)) × I) ×
        (((I → ℝ) × (ℕ → Sign → Prop)) × I)) =>
      ((w.2.2.1.1, (w.2.2.1.2, w.2.2.2)), (ε / F₂ w.1 : ℝ)) := by
    fun_prop
  have h₁' : MeasurableSet {w : (ℝ × ℝ) ×
      ((((I → ℝ) × (ℕ → Sign → Prop)) × I) ×
        (((I → ℝ) × (ℕ → Sign → Prop)) × I)) |
      A ((w.2.1.1.1, (w.2.1.1.2, w.2.1.2)), (ε / F₁ w.1 : ℝ))} :=
    hA.preimage h₁
  have h₂' : MeasurableSet {w : (ℝ × ℝ) ×
      ((((I → ℝ) × (ℕ → Sign → Prop)) × I) ×
        (((I → ℝ) × (ℕ → Sign → Prop)) × I)) |
      A ((w.2.2.1.1, (w.2.2.1.2, w.2.2.2)), (ε / F₂ w.1 : ℝ))} :=
    hA.preimage h₂
  exact measurableSet_setOfPred.mpr
    ((measurableSet_setOfPred.mp h₁').and (measurableSet_setOfPred.mp h₂'))

/-- A uniform bound on every fixed length fiber integrates to the corresponding bound against the
stopped-length marginal. -/
theorem t155_lintegral_two_child_fiber_bound
    {α : Type*} [MeasurableSpace α]
    (ν : Measure (ℝ × ℝ)) (Q : Measure α) [IsProbabilityMeasure Q]
    (E : Set ((ℝ × ℝ) × (α × α))) (hE : MeasurableSet E)
    (ε lam : ℝ) (F₁ F₂ : ℝ × ℝ → ℝ)
    (hFiber : ∀ x,
      (Q.prod Q) {z | (x, z) ∈ E} ≤
        ENNReal.ofReal (ε ^ (2 * lam) * (F₁ x * F₂ x) ^ (-lam))) :
    ∫⁻ w, E.indicator (fun _ => (1 : ℝ≥0∞)) w ∂(ν.prod (Q.prod Q)) ≤
      ∫⁻ x, ENNReal.ofReal (ε ^ (2 * lam) *
        (F₁ x * F₂ x) ^ (-lam)) ∂ν := by
  let Ψ : (ℝ × ℝ) × (α × α) → ℝ≥0∞ := fun w =>
    E.indicator (fun _ => (1 : ℝ≥0∞)) w
  have hΨ : Measurable Ψ := measurable_const.indicator hE
  have hinner : ∀ x, ∫⁻ z, Ψ (x, z) ∂(Q.prod Q) ≤
      ENNReal.ofReal (ε ^ (2 * lam) * (F₁ x * F₂ x) ^ (-lam)) := by
    intro x
    have hsection : MeasurableSet {z : α × α | (x, z) ∈ E} := by
      apply hE.preimage
      fun_prop
    rw [show (fun z : α × α => Ψ (x, z)) =
      ({z : α × α | (x, z) ∈ E}).indicator (fun _ => (1 : ℝ≥0∞)) by
        funext z
        by_cases hz : (x, z) ∈ E <;> simp [Ψ, hz]]
    rw [lintegral_indicator hsection]
    simpa using hFiber x
  simpa only [Ψ] using
    t155_lintegral_prod_le_of_inner_bound ν (Q.prod Q) Ψ hΨ
      (fun x => ENNReal.ofReal (ε ^ (2 * lam) *
        (F₁ x * F₂ x) ^ (-lam))) hinner

/-- A joint stopped-data law transfers the fixed-length fiber estimate back to the original
branch event. -/
theorem t155_restricted_joint_two_child_bound
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) (A : Set Ω) (X : Ω → ℝ × ℝ) (Y : Ω → α × α)
    (ν : Measure (ℝ × ℝ)) (Q : Measure α) [IsProbabilityMeasure Q]
    (E : Set ((ℝ × ℝ) × (α × α))) (hE : MeasurableSet E)
    (hXY : Measurable fun ω => (X ω, Y ω))
    (hjoint : Measure.map (fun ω => (X ω, Y ω)) (P.restrict A) =
      ν.prod (Q.prod Q))
    (ε lam : ℝ) (F₁ F₂ : ℝ × ℝ → ℝ)
    (hFiber : ∀ x, (Q.prod Q) {z | (x, z) ∈ E} ≤
      ENNReal.ofReal (ε ^ (2 * lam) * (F₁ x * F₂ x) ^ (-lam))) :
    P (A ∩ {ω | (X ω, Y ω) ∈ E}) ≤
      ∫⁻ x, ENNReal.ofReal (ε ^ (2 * lam) *
        (F₁ x * F₂ x) ^ (-lam)) ∂ν := by
  let W : Ω → (ℝ × ℝ) × (α × α) := fun ω => (X ω, Y ω)
  have hpre : MeasurableSet (W ⁻¹' E) := hE.preimage hXY
  have hprob : P (A ∩ {ω | (X ω, Y ω) ∈ E}) =
      Measure.map W (P.restrict A) E := by
    rw [Measure.map_apply hXY hE, Measure.restrict_apply hpre, Set.inter_comm]
    change P ({ω | (X ω, Y ω) ∈ E} ∩ A) =
      P ({ω | (X ω, Y ω) ∈ E} ∩ A)
    rfl
  calc
    P (A ∩ {ω | (X ω, Y ω) ∈ E}) = Measure.map W (P.restrict A) E := hprob
    _ = (ν.prod (Q.prod Q)) E := by rw [hjoint]
    _ = ∫⁻ w, E.indicator (fun _ => (1 : ℝ≥0∞)) w ∂(ν.prod (Q.prod Q)) :=
      (lintegral_indicator_one hE).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (ε ^ (2 * lam) *
        (F₁ x * F₂ x) ^ (-lam)) ∂ν :=
      t155_lintegral_two_child_fiber_bound ν Q E hE ε lam F₁ F₂ hFiber

end LISPowerLaw.Proofs.TwoTagBranching

end
