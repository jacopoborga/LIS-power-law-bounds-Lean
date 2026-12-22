module

public import LISPowerLaw.Proofs.TwoTagBranching.T155BranchingSubset

/-! Turning T128's rectangle formula on a restricted branch into a joint product law. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TwoTagBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- Rectangle integral identities on a branch imply that the restricted joint law of stopped
length data and child data is the product of its length marginal and the child law. -/
theorem t155_restricted_branch_map_eq_prod_of_rectangle_tests
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure Ω) (A : Set Ω) (X : Ω → α) (Y : Ω → β)
    (ν : Measure α) (γ : Measure β)
    [IsFiniteMeasure (Measure.map (fun ω => (X ω, Y ω)) (P.restrict A))]
    [SFinite γ]
    (hXY : Measurable fun ω => (X ω, Y ω))
    (hrect : ∀ C D, MeasurableSet C → MeasurableSet D →
      ∫⁻ ω in A ∩ {ω | X ω ∈ C},
        D.indicator (fun _ => (1 : ℝ≥0∞)) (Y ω) ∂P = ν C * γ D) :
    Measure.map (fun ω => (X ω, Y ω)) (P.restrict A) = ν.prod γ := by
  apply t155_map_eq_prod_of_rectangle_indicator_integrals
    (μ := P.restrict A) (g := fun ω => (X ω, Y ω)) ν γ
  · exact hXY
  · intro C D hC hD
    have hX : Measurable X := measurable_fst.comp hXY
    have hCpre : MeasurableSet {ω | X ω ∈ C} := hC.preimage hX
    calc
      ∫⁻ ω, (C ×ˢ D).indicator (fun _ => (1 : ℝ≥0∞))
          ((X ω, Y ω)) ∂P.restrict A
        = ∫⁻ ω in A,
            (C ×ˢ D).indicator (fun _ => (1 : ℝ≥0∞)) ((X ω, Y ω)) ∂P := rfl
      _ = ∫⁻ ω in A,
            {ω | X ω ∈ C}.indicator
              (fun ω => D.indicator (fun _ => (1 : ℝ≥0∞)) (Y ω)) ω ∂P := by
              congr 1
              funext ω
              by_cases hXω : X ω ∈ C <;> by_cases hYω : Y ω ∈ D <;>
                simp [hXω, hYω]
      _ = ∫⁻ ω in A ∩ {ω | X ω ∈ C},
            D.indicator (fun _ => (1 : ℝ≥0∞)) (Y ω) ∂P := by
              rw [setLIntegral_indicator hCpre
                (fun ω => D.indicator (fun _ => (1 : ℝ≥0∞)) (Y ω))]
              rw [Set.inter_comm]
      _ = ν C * γ D := hrect C D hC hD
/-- T128's formula for all measurable length strata and child tests yields the joint product
law, with the child law pushed through the measurable encoding used by the test. -/
theorem t155_branch_product_from_T128_tests
    {Ω α β ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace ζ]
    (P : Measure Ω) (A : Set Ω) (X : Ω → α) (Y : Ω → β)
    (ν : Measure α) (η : Measure ζ) (ψ : ζ → β)
    [IsFiniteMeasure (Measure.map (fun ω => (X ω, Y ω)) (P.restrict A))]
    [SFinite (Measure.map ψ η)]
    (hXY : Measurable fun ω => (X ω, Y ω)) (hψ : Measurable ψ)
    (hν : ∀ C, MeasurableSet C → ν C = P (A ∩ {ω | X ω ∈ C}))
    (hT128 : ∀ C, MeasurableSet C → ∀ φ : β → ℝ≥0∞, Measurable φ →
      ∫⁻ ω in A ∩ {ω | X ω ∈ C}, φ (Y ω) ∂P =
        P (A ∩ {ω | X ω ∈ C}) * ∫⁻ z, φ (ψ z) ∂η) :
    Measure.map (fun ω => (X ω, Y ω)) (P.restrict A) =
      ν.prod (Measure.map ψ η) := by
  apply t155_restricted_branch_map_eq_prod_of_rectangle_tests
    P A X Y ν (Measure.map ψ η) hXY
  intro C D hC hD
  have htest : Measurable (D.indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hD
  have hpush :
      (∫⁻ z, D.indicator (fun _ => (1 : ℝ≥0∞)) (ψ z) ∂η) =
        (Measure.map ψ η) D := by
    calc
      _ = ∫⁻ y, D.indicator (fun _ => (1 : ℝ≥0∞)) y ∂Measure.map ψ η :=
        (lintegral_map htest hψ).symm
      _ = (Measure.map ψ η) D := lintegral_indicator_one hD
  calc
    ∫⁻ ω in A ∩ {ω | X ω ∈ C},
        D.indicator (fun _ => (1 : ℝ≥0∞)) (Y ω) ∂P
      = P (A ∩ {ω | X ω ∈ C}) *
          ∫⁻ z, D.indicator (fun _ => (1 : ℝ≥0∞)) (ψ z) ∂η :=
        hT128 C hC _ htest
    _ = ν C * (Measure.map ψ η) D := by
      rw [hν C hC, hpush]

/-- T128's length-stratified child tests give the joint law with the restricted length marginal;
the marginal identity follows from the definition of `Measure.map`. -/
theorem t155_branch_product_from_T128_tests_of_restricted_marginal
    {Ω α β ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace ζ]
    (P : Measure Ω) (A : Set Ω) (X : Ω → α) (Y : Ω → β)
    (η : Measure ζ) (ψ : ζ → β)
    [IsFiniteMeasure (Measure.map (fun ω => (X ω, Y ω)) (P.restrict A))]
    [SFinite (Measure.map ψ η)]
    (hX : Measurable X) (hXY : Measurable fun ω => (X ω, Y ω))
    (hψ : Measurable ψ)
    (hT128 : ∀ C, MeasurableSet C → ∀ φ : β → ℝ≥0∞, Measurable φ →
      ∫⁻ ω in A ∩ {ω | X ω ∈ C}, φ (Y ω) ∂P =
        P (A ∩ {ω | X ω ∈ C}) * ∫⁻ z, φ (ψ z) ∂η) :
    Measure.map (fun ω => (X ω, Y ω)) (P.restrict A) =
      (Measure.map X (P.restrict A)).prod (Measure.map ψ η) := by
  apply t155_branch_product_from_T128_tests
    P A X Y (Measure.map X (P.restrict A)) η ψ hXY hψ
  · intro C hC
    calc
      Measure.map X (P.restrict A) C = (P.restrict A) (X ⁻¹' C) :=
        Measure.map_apply hX hC
      _ = P (X ⁻¹' C ∩ A) := Measure.restrict_apply (hC.preimage hX)
      _ = P (A ∩ {ω | X ω ∈ C}) := by
        congr 1
        ext ω
        simp [and_comm]
  · exact hT128

/-- T128's child tests are unchanged when the sampled child vector is replaced by an almost
everywhere equal measurable version. -/
theorem t155_T128_tests_congr_ae_child
    {Ω α β ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace ζ]
    (P : Measure Ω) (A : Set Ω) (X : Ω → α) (Y Y' : Ω → β)
    (η : Measure ζ) (ψ : ζ → β)
    (hA : MeasurableSet A) (hX : Measurable X)
    (hYY' : Y =ᵐ[P] Y')
    (hT128 : ∀ C, MeasurableSet C → ∀ φ : β → ℝ≥0∞, Measurable φ →
      ∫⁻ ω in A ∩ {ω | X ω ∈ C}, φ (Y ω) ∂P =
        P (A ∩ {ω | X ω ∈ C}) * ∫⁻ z, φ (ψ z) ∂η) :
    ∀ C, MeasurableSet C → ∀ φ : β → ℝ≥0∞, Measurable φ →
      ∫⁻ ω in A ∩ {ω | X ω ∈ C}, φ (Y' ω) ∂P =
        P (A ∩ {ω | X ω ∈ C}) * ∫⁻ z, φ (ψ z) ∂η := by
  intro C hC φ hφ
  have hS : MeasurableSet (A ∩ {ω | X ω ∈ C}) := hA.inter (hC.preimage hX)
  calc
    ∫⁻ ω in A ∩ {ω | X ω ∈ C}, φ (Y' ω) ∂P =
        ∫⁻ ω in A ∩ {ω | X ω ∈ C}, φ (Y ω) ∂P := by
      apply setLIntegral_congr_fun_ae hS
      filter_upwards [hYY'] with ω hω
      intro _
      rw [hω]
    _ = P (A ∩ {ω | X ω ∈ C}) * ∫⁻ z, φ (ψ z) ∂η := hT128 C hC φ hφ
/-- Mapping two independent coordinates through the same child-state map gives the product of
the one-child laws. -/
theorem t155_two_coordinate_child_law_eq_prod
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α × β → γ) (hf : Measurable f) :
    Measure.map (fun z : (Fin 2 → α) × (Fin 2 → β) =>
        (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => γ))
          (fun i => f (z.1 i, z.2 i)))
      ((Measure.pi fun _ : Fin 2 => μ).prod (Measure.pi fun _ : Fin 2 => ν)) =
      (Measure.map f (μ.prod ν)).prod (Measure.map f (μ.prod ν)) := by
  let e : MeasurableEquiv ((Fin 2 → α × β))
      ((Fin 2 → α) × (Fin 2 → β)) :=
    MeasurableEquiv.arrowProdEquivProdArrow α β (Fin 2)
  have hReindex : MeasurePreserving e
      (Measure.pi fun _ : Fin 2 => μ.prod ν)
      ((Measure.pi fun _ : Fin 2 => μ).prod (Measure.pi fun _ : Fin 2 => ν)) := by
    exact MeasureTheory.measurePreserving_arrowProdEquivProdArrow α β (Fin 2)
      (fun _ => μ) (fun _ => ν)
  have hPiMap : Measure.map (fun w : Fin 2 → α × β => fun i => f (w i))
      (Measure.pi fun _ : Fin 2 => μ.prod ν) =
      Measure.pi fun _ : Fin 2 => Measure.map f (μ.prod ν) := by
    exact Measure.pi_map_pi (μ := fun _ : Fin 2 => μ.prod ν)
      (f := fun _ => f) (fun _ => hf.aemeasurable)
  have hG : Measurable (fun w : Fin 2 → α × β => fun i => f (w i)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact hf.comp (measurable_pi_apply i)
  have hFinTwo : MeasurePreserving
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => γ))
      (Measure.pi fun _ : Fin 2 => Measure.map f (μ.prod ν))
      ((Measure.map f (μ.prod ν)).prod (Measure.map f (μ.prod ν))) := by
    exact MeasureTheory.measurePreserving_piFinTwo
      (fun _ : Fin 2 => Measure.map f (μ.prod ν))
  calc
    Measure.map (fun z : (Fin 2 → α) × (Fin 2 → β) =>
        (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => γ))
          (fun i => f (z.1 i, z.2 i)))
      ((Measure.pi fun _ : Fin 2 => μ).prod (Measure.pi fun _ : Fin 2 => ν)) =
      Measure.map (fun z : (Fin 2 → α) × (Fin 2 → β) =>
        (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => γ))
          (fun i => f (z.1 i, z.2 i)))
          (Measure.map e (Measure.pi fun _ : Fin 2 => μ.prod ν)) := by
            rw [hReindex.map_eq]
    _ = Measure.map (fun w : Fin 2 → α × β =>
          (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => γ)) (fun i => f (w i)))
          (Measure.pi fun _ : Fin 2 => μ.prod ν) := by
            rw [Measure.map_map (by fun_prop) e.measurable]
            rfl
    _ = Measure.map (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => γ))
          (Measure.pi fun _ : Fin 2 => Measure.map f (μ.prod ν)) := by
            calc
              _ = Measure.map (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => γ))
                    (Measure.map (fun w : Fin 2 → α × β => fun i => f (w i))
                      (Measure.pi fun _ : Fin 2 => μ.prod ν)) := by
                    convert (Measure.map_map
                      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => γ)).measurable
                      hG).symm using 1; rfl
              _ = _ := congrArg
                (Measure.map (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => γ))) hPiMap
    _ = (Measure.map f (μ.prod ν)).prod (Measure.map f (μ.prod ν)) := hFinTwo.map_eq
end LISPowerLaw.Proofs.TwoTagBranching

end
