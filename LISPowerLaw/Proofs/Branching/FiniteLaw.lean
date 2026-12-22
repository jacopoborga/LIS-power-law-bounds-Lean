module

public import Mathlib

/-! The coordinate replacement test for an unnormalized finite product law. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Branching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal
open Classical

noncomputable section

variable {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype ι]
    {μ : Measure Ω} {ν : Measure α}

theorem event_factor {D : Set Ω} (hD : MeasurableSet D)
    {T : Set α} (hT : MeasurableSet T) {X : Ω → α} (hX : Measurable X)
    (he : (∫⁻ x, T.indicator 1 (X x) *
        D.indicator 1 x ∂μ) =
      (∫⁻ w, T.indicator 1 w ∂ν) *
        ∫⁻ x, D.indicator 1 x ∂μ) :
    μ (D ∩ X ⁻¹' T) = ν T * μ D := by
  rw [lintegral_indicator_one hD,lintegral_indicator_one hT] at he
  rw [← he,← lintegral_indicator_one (hD.inter (hT.preimage hX))]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ D <;> by_cases ht : X x ∈ T <;> simp [Set.indicator,hx,ht]

theorem map_restrict_pi (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure α)
    [IsProbabilityMeasure ν] (A : Set Ω) (hA : MeasurableSet A)
    (X : ι → Ω → α) (hX : ∀ i, Measurable (X i))
    (hstep : ∀ (i : ι) (D : Set Ω), MeasurableSet D → D ⊆ A →
      (∀ x ∈ D, ∀ y ∈ A, (∀ j, j ≠ i → X j x = X j y) → y ∈ D) →
      ∀ T : Set α, MeasurableSet T → μ (D ∩ X i ⁻¹' T) = ν T * μ D) :
    (μ.restrict A).map (fun x i => X i x) = μ A • Measure.pi (fun _ : ι => ν) := by
  let C := Set.pi Set.univ '' Set.pi Set.univ (fun _ : ι => {s : Set α | MeasurableSet s})
  have hC : (inferInstance : MeasurableSpace (ι → α)) = MeasurableSpace.generateFrom C :=
    generateFrom_pi.symm
  have hu : Set.univ ∈ C :=
    ⟨fun _ => Set.univ,fun _ _ => MeasurableSet.univ,Set.pi_univ _⟩
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ => Set.univ) hC
    (IsPiSystem.pi fun _ => MeasurableSpace.isPiSystem_measurableSet) (by ext x; simp) (fun _ => hu)
    (fun _ => measure_ne_top _ _) ?_
  rintro _ ⟨S,hS,rfl⟩
  have hs : ∀ i, MeasurableSet (S i) := fun i => hS i (Set.mem_univ _)
  let E := fun L : Finset ι => {x | x ∈ A ∧ ∀ j ∈ L, X j x ∈ S j}
  have hm (L : Finset ι) : MeasurableSet (E L) := by
    have he : E L = A ∩ ⋂ j ∈ L, X j ⁻¹' S j := by ext; simp [E]
    rw [he]
    exact hA.inter (MeasurableSet.biInter L.countable_toSet (fun j _ => (hs j).preimage (hX j)))
  have hprod (L : Finset ι) : μ (E L) = (∏ j ∈ L, ν (S j)) * μ A := by
    induction L using Finset.induction_on with
    | empty => simp [E]
    | @insert i L hi ih =>
      have he : E (insert i L) = E L ∩ X i ⁻¹' S i := by
        ext x
        simp only [E,Set.mem_ofPred_eq,Finset.forall_mem_insert,Set.mem_inter_iff,
          Set.mem_preimage]
        tauto
      have hstable : ∀ x ∈ E L, ∀ y ∈ A, (∀ j, j ≠ i → X j x = X j y) → y ∈ E L := by
        intro x hx y hy heq
        refine ⟨hy,fun j hj => ?_⟩
        rw [← heq j (by rintro rfl; contradiction)]
        exact hx.2 j hj
      rw [he,hstep i (E L) (hm L) (fun _ hx => hx.1) hstable _ (hs i),
        ih,Finset.prod_insert hi,mul_assoc]
  rw [Measure.map_apply (measurable_pi_iff.mpr hX)
    (MeasurableSet.pi Set.countable_univ fun i _ => hs i),
    Measure.restrict_apply' hA,smul_apply,smul_eq_mul,Measure.pi_pi,mul_comm]
  have he : (fun x i => X i x) ⁻¹' Set.pi Set.univ S ∩ A = E Finset.univ := by
    ext x
    simp [E,Set.mem_pi,and_comm]
  rw [he,hprod]

end

end LISPowerLaw.Proofs.Branching

end
