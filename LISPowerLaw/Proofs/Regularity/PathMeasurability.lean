module

public import Mathlib

/-! A continuous-path process with a.e.-measurable coordinates defines an a.e.-measurable
random variable with values in the continuous-map space. -/

@[expose] public section

open MeasureTheory

namespace LISPowerLaw.Proofs.Regularity

instance countablyGenerated_continuousPathSubtype :
    MeasurableSpace.CountablyGenerated
      {g : Set.Icc (0 : ℝ) 1 → ℝ //
        g ∈ ({g : Set.Icc (0 : ℝ) 1 → ℝ | Continuous g} : Set _)} := by
  change MeasurableSpace.CountablyGenerated
    {g : Set.Icc (0 : ℝ) 1 → ℝ // Continuous g}
  let e : C(Set.Icc (0 : ℝ) 1, ℝ) ≃ᵐ
      {g : Set.Icc (0 : ℝ) 1 → ℝ // Continuous g} :=
    MeasurableEquiv.continuousMapToFun (Set.Icc (0 : ℝ) 1) ℝ
  have hC : MeasurableSpace.CountablyGenerated C(Set.Icc (0 : ℝ) 1, ℝ) := inferInstance
  have hcomap := MeasurableSpace.CountablyGenerated.comap e.symm
  rw [e.symm.measurableEmbedding.comap_eq] at hcomap
  exact hcomap

/-- Coordinatewise a.e. measurability suffices for an everywhere-continuous path-valued process.
The proof first obtains null measurability into the product space, then uses the countably
 generated measurable space on continuous paths. -/
theorem aemeasurable_continuous_path {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Set.Icc (0 : ℝ) 1 → ℝ}
    (hX : ∀ t, AEMeasurable (fun ω => X ω t) P)
    (hcont : ∀ ω, Continuous (X ω)) :
    AEMeasurable (fun ω => (⟨X ω, hcont ω⟩ : C(Set.Icc (0 : ℝ) 1, ℝ))) P := by
  have hXnull : NullMeasurable X P := by
    rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply nullMeasurable_generateFrom
    rintro s ⟨t, A, hA, rfl⟩
    exact (hX t).nullMeasurable hA
  have hXae : AEMeasurable X P :=
    hXnull.aemeasurable_of_aerange
      (t := {g : Set.Icc (0 : ℝ) 1 → ℝ | Continuous g}) (by
      filter_upwards [] with ω
      exact hcont ω)
  let XT : Ω → {g : Set.Icc (0 : ℝ) 1 → ℝ // Continuous g} :=
    fun ω => ⟨X ω, hcont ω⟩
  have hXT : AEMeasurable XT P := hXae.subtype_mk
    (s := {g : Set.Icc (0 : ℝ) 1 → ℝ | Continuous g})
    (hfs := fun ω => hcont ω)
  let e : C(Set.Icc (0 : ℝ) 1, ℝ) ≃ᵐ
      {g : Set.Icc (0 : ℝ) 1 → ℝ // Continuous g} :=
    MeasurableEquiv.continuousMapToFun (Set.Icc (0 : ℝ) 1) ℝ
  have heq : (fun ω => e.symm (XT ω)) =
      (fun ω => (⟨X ω, hcont ω⟩ : C(Set.Icc (0 : ℝ) 1, ℝ))) := by
    funext ω
    apply ContinuousMap.ext
    intro t
    rfl
  rw [← heq]
  exact e.symm.measurable.comp_aemeasurable hXT

/-- An a.e.-measurable raw path that is continuous almost surely has a measurable version valued in
the continuous-map space. -/
theorem exists_measurable_continuous_path_version {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set.Icc (0 : ℝ) 1 → ℝ}
    (hX : AEMeasurable X P)
    (hcont : ∀ᵐ ω ∂P, Continuous (X ω)) :
    ∃ G : Ω → C(Set.Icc (0 : ℝ) 1, ℝ), Measurable G ∧
      ∀ᵐ ω ∂P, (G ω : Set.Icc (0 : ℝ) 1 → ℝ) = X ω := by
  let T : Set (Set.Icc (0 : ℝ) 1 → ℝ) := {g | Continuous g}
  obtain ⟨g, hg, hrange, hXg⟩ :=
    hX.exists_ae_eq_range_subset (t := T) hcont ⟨fun _ => 0, continuous_const⟩
  let gT : Ω → {g : Set.Icc (0 : ℝ) 1 → ℝ // g ∈ T} :=
    fun ω => ⟨g ω, hrange ⟨ω, rfl⟩⟩
  have hgT : Measurable gT := hg.subtype_mk (h := fun ω => hrange ⟨ω, rfl⟩)
  let e : C(Set.Icc (0 : ℝ) 1, ℝ) ≃ᵐ
      {g : Set.Icc (0 : ℝ) 1 → ℝ // g ∈ T} :=
    MeasurableEquiv.continuousMapToFun (Set.Icc (0 : ℝ) 1) ℝ
  let G : Ω → C(Set.Icc (0 : ℝ) 1, ℝ) := fun ω => e.symm (gT ω)
  refine ⟨G, e.symm.measurable.comp hgT, ?_⟩
  filter_upwards [hXg] with ω hω
  funext t
  change g ω t = X ω t
  rw [← hω]

/-- Laws of continuous-path random variables are determined by their laws as raw product-space
valued processes. This follows because evaluation cylinders generate the Borel space on `C(I,ℝ)`. -/
theorem map_eq_of_raw_path_map_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {e : Ω → C(Set.Icc (0 : ℝ) 1, ℝ)} {v : Ω' → C(Set.Icc (0 : ℝ) 1, ℝ)}
    (he : AEMeasurable e P) (hv : AEMeasurable v P')
    (hlaw : P.map (fun ω => (e ω : Set.Icc (0 : ℝ) 1 → ℝ)) =
      P'.map (fun ω => (v ω : Set.Icc (0 : ℝ) 1 → ℝ))) :
    P.map e = P'.map v := by
  let c : C(Set.Icc (0 : ℝ) 1, ℝ) → Set.Icc (0 : ℝ) 1 → ℝ := fun f => f
  let Cyl : Set (Set C(Set.Icc (0 : ℝ) 1, ℝ)) :=
    (fun s : Set (Set.Icc (0 : ℝ) 1 → ℝ) => c ⁻¹' s) ''
      measurableCylinders (fun _ : Set.Icc (0 : ℝ) 1 => ℝ)
  have hgen : (inferInstance : MeasurableSpace C(Set.Icc (0 : ℝ) 1, ℝ)) =
      MeasurableSpace.generateFrom Cyl := by
    calc
      (inferInstance : MeasurableSpace C(Set.Icc (0 : ℝ) 1, ℝ)) =
          MeasurableSpace.comap c (inferInstance : MeasurableSpace
            (Set.Icc (0 : ℝ) 1 → ℝ)) := by
            rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
            simp [MeasurableSpace.pi, c, MeasurableSpace.comap_iSup,
              Function.comp_def]
      _ = MeasurableSpace.comap c
          (MeasurableSpace.generateFrom
            (measurableCylinders (fun _ : Set.Icc (0 : ℝ) 1 => ℝ))) := by
            rw [generateFrom_measurableCylinders]
      _ = MeasurableSpace.generateFrom Cyl := MeasurableSpace.comap_generateFrom
  have hpi : IsPiSystem Cyl := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ _
    refine ⟨s ∩ t, inter_mem_measurableCylinders hs ht, ?_⟩
    ext f
    simp [c]
  let μ : Measure C(Set.Icc (0 : ℝ) 1, ℝ) := P.map e
  let ν : Measure C(Set.Icc (0 : ℝ) 1, ℝ) := P'.map v
  have hCyl : ∀ s ∈ Cyl, μ s = ν s := by
    rintro s ⟨t, ht, rfl⟩
    have htmeas : MeasurableSet t := MeasurableSet.of_mem_measurableCylinders ht
    have hc : Measurable c := by
      apply Measurable.of_eval
      intro x
      exact (continuous_eval_const x).measurable
    have heRaw : AEMeasurable (fun ω => (e ω : Set.Icc (0 : ℝ) 1 → ℝ)) P :=
      hc.comp_aemeasurable he
    have hvRaw : AEMeasurable (fun ω => (v ω : Set.Icc (0 : ℝ) 1 → ℝ)) P' :=
      hc.comp_aemeasurable hv
    calc
      μ (c ⁻¹' t) = P ((fun ω => (e ω : Set.Icc (0 : ℝ) 1 → ℝ)) ⁻¹' t) := by
        change (P.map e) (c ⁻¹' t) = _
        rw [Measure.map_apply_of_aemeasurable he (htmeas.preimage hc)]
        rfl
      _ = P' ((fun ω => (v ω : Set.Icc (0 : ℝ) 1 → ℝ)) ⁻¹' t) := by
        have := congrArg (fun m : Measure (Set.Icc (0 : ℝ) 1 → ℝ) => m t) hlaw
        simpa only [Measure.map_apply_of_aemeasurable heRaw htmeas,
          Measure.map_apply_of_aemeasurable hvRaw htmeas] using this
      _ = ν (c ⁻¹' t) := by
        change _ = (P'.map v) (c ⁻¹' t)
        rw [Measure.map_apply_of_aemeasurable hv (htmeas.preimage hc)]
        rfl
  have huniv : μ Set.univ = ν Set.univ := by
    simp [μ, ν]
  exact ext_of_generate_finite Cyl hgen hpi hCyl huniv

end LISPowerLaw.Proofs.Regularity

end
