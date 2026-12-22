module

public import LISPowerLaw.Proofs.LawTransfer.MeasurableSort
public import LISPowerLaw.Frozen.D07_IsCondIIDSample

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal

namespace LISPowerLaw.Proofs.LawTransfer

open LISPowerLaw

/-- Brownian motions on different probability spaces have the same finite-dimensional laws. -/
theorem brownian_finiteDim_map_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} (W : NNReal → Ω → ℝ) (W' : NNReal → Ω' → ℝ)
    (hW : ProbabilityTheory.IsBrownianReal W P)
    (hW' : ProbabilityTheory.IsBrownianReal W' P') (J : Finset NNReal) :
    P.map (fun ω => J.restrict (W · ω)) = P'.map (fun ω' => J.restrict (W' · ω')) := by
  rw [hW.toIsPreBrownianReal.hasLaw J |>.map_eq,
    hW'.toIsPreBrownianReal.hasLaw J |>.map_eq]

/-- Conditional iid sampling identifies the law of the induced permutation with the integral of
its finite product-law probabilities. -/
theorem condIID_inducedPerm_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (M : Ω → ProbabilityMeasure (I × I))
    (Z : ℕ → Ω → I × I) (hZ : IsCondIIDSample P M Z) (n : ℕ)
    (A : Set (Equiv.Perm (Fin n))) :
    P {ω | inducedPerm (fun i : Fin n => Z i ω) ∈ A} =
      ∫⁻ ω, Measure.pi (fun _ : Fin n => ((M ω : Measure (I × I))))
        {z : Fin n → I × I | inducedPerm z ∈ A} ∂P := by
  let T : Set (Fin n → I × I) := {z | inducedPerm z ∈ A}
  have hT : MeasurableSet T := by
    classical
    rw [show T = ⋃ perm : Equiv.Perm (Fin n),
      {z | inducedPerm z = perm ∧ perm ∈ A} from by
        ext z
        simp [T]]
    exact MeasurableSet.iUnion fun perm => by
      by_cases hperm : perm ∈ A
      · simpa [hperm] using measurableSet_inducedPerm_fiber n perm
      · simp [hperm]
  have hcond := hZ n T hT Set.univ MeasurableSet.univ
  change P {ω | M ω ∈ (Set.univ : Set (ProbabilityMeasure (I × I))) ∧
    (fun i : Fin n => Z i ω) ∈ T} =
      ∫⁻ ω in M ⁻¹' (Set.univ : Set (ProbabilityMeasure (I × I))),
        Measure.pi (fun _ : Fin n => ((M ω : Measure (I × I)))) T ∂P at hcond
  simpa [T] using hcond

/-- Independent pairs are determined in law by their two marginal laws. -/
theorem map_pair_eq_of_indepFun {Ω Ω' X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure P']
    (F : Ω → X) (G : Ω → Y)
    (F' : Ω' → X) (G' : Ω' → Y)
    (hF : AEMeasurable F P) (hG : AEMeasurable G P)
    (hF' : AEMeasurable F' P') (hG' : AEMeasurable G' P')
    (hind : IndepFun F G P) (hind' : IndepFun F' G' P')
    (hFlaw : P.map F = P'.map F') (hGlaw : P.map G = P'.map G') :
    P.map (fun ω => (F ω, G ω)) = P'.map (fun ω => (F' ω, G' ω)) := by
  calc
    P.map (fun ω => (F ω, G ω)) = (P.map F).prod (P.map G) :=
      (indepFun_iff_map_prod_eq_prod_map_map hF hG).1 hind
    _ = (P'.map F').prod (P'.map G') := by rw [hFlaw, hGlaw]
    _ = P'.map (fun ω => (F' ω, G' ω)) :=
      ((indepFun_iff_map_prod_eq_prod_map_map hF' hG').1 hind').symm

/-- The induced-permutation law is determined by the law of the conditional sampling
permuton. -/
theorem condIID_inducedPerm_event_eq_of_parameter_law_eq {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (M : Ω → ProbabilityMeasure (I × I)) (Z : ℕ → Ω → I × I)
    (hZ : IsCondIIDSample P M Z) (hM : AEMeasurable M P)
    (M' : Ω' → ProbabilityMeasure (I × I)) (Z' : ℕ → Ω' → I × I)
    (hZ' : IsCondIIDSample P' M' Z') (hM' : AEMeasurable M' P')
    (n : ℕ) (A : Set (Equiv.Perm (Fin n)))
    (hMlaw : P.map M = P'.map M') :
    P {ω | inducedPerm (fun i : Fin n => Z i ω) ∈ A} =
      P' {ω | inducedPerm (fun i : Fin n => Z' i ω) ∈ A} := by
  let T : Set (Fin n → I × I) := {z | inducedPerm z ∈ A}
  have hT : MeasurableSet T := by
    rw [show T = ⋃ perm : Equiv.Perm (Fin n),
      {z | inducedPerm z = perm ∧ perm ∈ A} from by
        ext z
        simp [T]]
    exact MeasurableSet.iUnion fun perm => by
      by_cases hperm : perm ∈ A
      · simpa [hperm] using measurableSet_inducedPerm_fiber n perm
      · simp [hperm]
  have hpi : Measurable fun μ : ProbabilityMeasure (I × I) =>
      Measure.pi (fun _ : Fin n => (μ : Measure (I × I))) := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (generateFrom_pi (α := fun _ : Fin n => I × I)).symm isPiSystem_pi
    intro B hB
    rcases hB with ⟨b, hb, rfl⟩
    simp only [Measure.pi_pi]
    classical
    let eval : Fin n → ProbabilityMeasure (I × I) → ℝ≥0∞ :=
      fun i μ => (μ : Measure (I × I)) (b i)
    have heval : ∀ i, Measurable (eval i) := fun i =>
      (Measure.measurable_coe (hb i (Set.mem_univ i))).comp measurable_subtypeVal
    have hprod : ∀ s : Finset (Fin n), Measurable fun μ => s.prod (fun i => eval i μ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        have heq : (fun μ => ∏ j ∈ insert i s, eval j μ) =
            fun μ => eval i μ * ∏ j ∈ s, eval j μ := by
          funext μ
          rw [Finset.prod_insert hi]
        rw [heq]
        exact (heval i).mul ih
    simpa [eval] using hprod Finset.univ
  let g : ProbabilityMeasure (I × I) → ℝ≥0∞ := fun μ =>
    (Measure.pi (fun _ : Fin n => (μ : Measure (I × I)))) T
  have hg : Measurable g := by
    exact (Measure.measurable_coe hT).comp hpi
  rw [condIID_inducedPerm_event M Z hZ n A,
    condIID_inducedPerm_event M' Z' hZ' n A]
  change (∫⁻ ω, g (M ω) ∂P) = ∫⁻ ω, g (M' ω) ∂P'
  calc
    (∫⁻ ω, g (M ω) ∂P) = ∫⁻ μ, g μ ∂(P.map M) := by
      exact (lintegral_map' hg.aemeasurable hM).symm
    _ = ∫⁻ μ, g μ ∂(P'.map M') := by rw [hMlaw]
    _ = ∫⁻ ω, g (M' ω) ∂P' := by
      exact lintegral_map' hg.aemeasurable hM'

end LISPowerLaw.Proofs.LawTransfer

end
