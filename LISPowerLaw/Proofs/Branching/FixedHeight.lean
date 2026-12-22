module

public import LISPowerLaw.Proofs.Branching.JointTest

public import LISPowerLaw.Proofs.Branching.ExtraData
public import LISPowerLaw.Proofs.Branching.CellUniformRescale
public import LISPowerLaw.Proofs.Branching.CellConstancy
public import LISPowerLaw.Proofs.Branching.SignIndices
public import LISPowerLaw.Proofs.Branching.ChildMinima
public import LISPowerLaw.Proofs.Branching.ChildEnumeration
public import LISPowerLaw.Proofs.Branching.ChildEnumerationGoodSet
public import LISPowerLaw.Proofs.TagBranching.FixedHeight
public import LISPowerLaw.Proofs.PoissonMarking.Reindex
public import LISPowerLaw.Frozen.D100_cellChild
public import LISPowerLaw.Frozen.D101_branchingPast

/- BR1 proof plan
   1. Move the path, all tags and all marks to their product law using SampleLaw.
   2. Represent the event by the past observations and the specified live-cell pattern.
      OutsideInvariant proves invariance under changes inside a single cell.
   3. At fixed path and tags, ChildSigns reindexes the distinct minimum marks away from
      exterior marks. OutsideFactor and StateIntegral then apply the one-tag identity.
   4. PositionIntegral integrates a tag over the countable partition into open cells.
   5. FiniteLaw and JointLaw iterate these identities for one representative per label
      and one position per tag. JointTest pulls the product law back to all original tags.
-/

/-! BR1: fixed-height one-tag branching, with independent finite tag/sign data. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Branching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal
/-- BR-fixed: gate 10 at a deterministic height (the input of the stopping-height upgrade). -/
theorem excursion_branching_fixed
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (k : ℕ) (U : Fin k → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw (fun ω i => U i ω) (Measure.pi fun _ : Fin k => (volume : Measure I)) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P)
    (h : ℝ) (hh : 0 ≤ h)
    (J : Finset (Fin k)) (π : Fin k → Fin k) (A : Set Ω)
    (hA : MeasurableSet[branchingPast e s U ⟨h, hh⟩] A)
    (hAJ : ∀ ω ∈ A, (∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω) h) ∧
      ∀ i ∈ J, ∀ j ∈ J, (U j ω ∈ taggedCell (e ω) (U i ω) h ↔ π i = π j))
    (φ : (J → ((I → ℝ) × (ℕ → Sign → Prop)) × ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ ω in A, φ (fun i =>
        if hlt : sInf (taggedCell (e ω) (U i ω) h) < sSup (taggedCell (e ω) (U i ω) h) then
          cellChild (e ω) (s ω) _ _ hlt h (U i ω)
        else ((0, fun _ _ => False), 0)) ∂P =
      P A * ∫⁻ z, φ (fun i => (z.1 (π i), z.2 i))
        ∂((Measure.pi fun _ : Fin k => P.map fun ω =>
            ((fun t => e ω t : I → ℝ), cellSignRelation (e ω) (s ω) 0 1 zero_lt_one 0)).prod
          (Measure.pi fun _ : J => (volume : Measure ℝ).restrict (Set.Icc 0 1))) := by
  let weight : I := ⟨(p : ℝ), hp0.le, hp1.le⟩
  have hem : Measurable e := Regularity.measurable_continuous_sample he_meas
  let Q := P.map e
  have hprob : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
    hem.aemeasurable).mpr inferInstance
  have hQ : IsBrownianExcursion id Q :=
    excursion_transport hem he measurable_id (Measure.map_id)
  let X : Ω → Sample k := fun ω => ((e ω,fun i => U i ω),s ω)
  obtain ⟨hX,hfull⟩ := sample_laws P weight e s (fun ω i => U i ω) hem hs hes hU hU_ind
  have hA' : MeasurableSet[MeasurableSpace.comap (fun ω => past h (X ω)) inferInstance] A :=
    hA
  obtain ⟨B,hB,hpre⟩ := MeasurableSpace.measurableSet_comap.mp hA'
  have halive (ω : Ω) (hω : ω ∈ A) (i : J) : live (e ω) (U i ω) h :=
    TagBranching.cellOf_subset_superlevel _ _ _
      (((hAJ ω hω).2 i i.property i i.property).mpr rfl)
  have hstr : X ⁻¹' stratum h J π B = A := by
    ext ω
    constructor
    · intro hx
      rw [← hpre]
      exact hx.1
    · intro hω
      refine ⟨?_,halive ω hω,fun i j => (hAJ ω hω).2 i i.property j j.property⟩
      exact show ω ∈ (fun ω => past h (X ω)) ⁻¹' B by rwa [hpre]
  have htest := pullback_test P weight hQ hh J π hB X hX A hstr φ hφ
  change _ = P A * ∫⁻ z, φ (fun i => (z.1 (π i), z.2 i))
    ∂((Measure.pi fun _ : Fin k => P.map (fun ω => full (e ω) (s ω))).prod
      (Measure.pi fun _ : J => uniformReal))
  rw [hfull]
  apply htest
  intro ω hω
  funext i
  have ht := halive ω hω i
  have hw : sInf (taggedCell (e ω) (U i ω) h) < sSup (taggedCell (e ω) (U i ω) h) :=
    ht.width
  rw [dite_eq_left hw]
  exact Prod.ext (ht.state_eq (s ω)).symm rfl

end LISPowerLaw.Proofs.Branching

end
