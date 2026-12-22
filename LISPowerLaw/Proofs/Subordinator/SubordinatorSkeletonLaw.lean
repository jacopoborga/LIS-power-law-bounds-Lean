module

public import LISPowerLaw.Proofs.Subordinator.SubordinatorSkeleton

import Mathlib.Probability.ProductMeasure

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

set_option linter.style.haveILetI false in
theorem IsSubordinatorLM.hasLaw_ratSkeleton_of_same_levy
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    (hX : IsSubordinatorLM X P ν) (hY : IsSubordinatorLM Y P' ν) :
    HasLaw (fun (ω : Ω) (q : ℚ≥0) => X q ω)
      (P'.map (fun (ω : Ω') (q : ℚ≥0) => Y q ω)) P := by
  let SX : Ω → (ℚ≥0 → ℝ) := fun ω q => X q ω
  let SY : Ω' → (ℚ≥0 → ℝ) := fun ω q => Y q ω
  have hSX : AEMeasurable SX P := IsSubordinatorLM.aemeasurable_ratSkeleton hX
  have hSY : AEMeasurable SY P' := IsSubordinatorLM.aemeasurable_ratSkeleton hY
  let μX : Measure (ℚ≥0 → ℝ) := P.map SX
  let μY : Measure (ℚ≥0 → ℝ) := P'.map SY
  letI : IsFiniteMeasure μX := Measure.isFiniteMeasure_map P SX
  have hCyl : ∀ s ∈ MeasureTheory.measurableCylinders (fun _ : ℚ≥0 => ℝ),
      μX s = μY s := by
    intro C hC
    obtain ⟨S, B, hB, rfl⟩ := (MeasureTheory.mem_measurableCylinders C).mp hC
    let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
    let FX : Ω → (S → ℝ) := fun ω i => X i.1 ω
    let FY : Ω' → (S → ℝ) := fun ω i => Y i.1 ω
    let F : Ω → (Fin S.card → ℝ) := fun ω j => X (e j).1 ω
    let G : Ω' → (Fin S.card → ℝ) := fun ω j => Y (e j).1 ω
    let R : (Fin S.card → ℝ) → (S → ℝ) := fun f i => f (e.symm i)
    have hR : Measurable R := by fun_prop
    have hFin := IsSubordinatorLM.hasLaw_finiteVector_of_same_levy hX hY
      S.card (fun j => (e j).1)
    have hF : AEMeasurable F P := hFin.1
    have hG : AEMeasurable G P' := by
      exact aemeasurable_pi_iff.mpr fun j => IsSubordinatorLM.aemeasurable_eval hY (e j).1
    have hFX : FX = fun ω => R (F ω) := by
      funext ω i
      simp [FX, R, F]
    have hFY : FY = fun ω => R (G ω) := by
      funext ω i
      simp [FY, R, G]
    have hFXae : (R ∘ F) =ᵐ[P] FX := by
      filter_upwards [] with ω
      exact congrFun hFX.symm ω
    have hFYae : (R ∘ G) =ᵐ[P'] FY := by
      filter_upwards [] with ω
      exact congrFun hFY.symm ω
    have hFXmeas : AEMeasurable FX P :=
      (hR.aemeasurable.comp_aemeasurable hF).congr hFXae
    have hFYmeas : AEMeasurable FY P' :=
      (hR.aemeasurable.comp_aemeasurable hG).congr hFYae
    have hRestrMap : P.map FX = P'.map FY := by
      calc
        P.map FX = P.map (R ∘ F) := by rw [hFX]; rfl
        _ = (P.map F).map R := (hR.aemeasurable.map_map_of_aemeasurable hF).symm
        _ = (P'.map G).map R := congrArg (fun μ : Measure (Fin S.card → ℝ) => μ.map R) hFin.2
        _ = P'.map (R ∘ G) := hR.aemeasurable.map_map_of_aemeasurable hG
        _ = P'.map FY := by rw [hFY]; rfl
    have hXpre : SX ⁻¹' MeasureTheory.cylinder S B = FX ⁻¹' B := by
      ext ω
      change (S.restrict (fun q => X q ω)) ∈ B ↔ FX ω ∈ B
      change (fun i : S => X i.1 ω) ∈ B ↔ (fun i : S => X i.1 ω) ∈ B
      rfl
    have hYpre : SY ⁻¹' MeasureTheory.cylinder S B = FY ⁻¹' B := by
      ext ω
      change (S.restrict (fun q => Y q ω)) ∈ B ↔ FY ω ∈ B
      change (fun i : S => Y i.1 ω) ∈ B ↔ (fun i : S => Y i.1 ω) ∈ B
      rfl
    have hXcyl : μX (MeasureTheory.cylinder S B) = (P.map FX) B := by
      rw [Measure.map_apply_of_aemeasurable hSX (MeasurableSet.cylinder S hB),
        hXpre, ← Measure.map_apply_of_aemeasurable hFXmeas hB]
    have hYcyl : μY (MeasureTheory.cylinder S B) = (P'.map FY) B := by
      rw [Measure.map_apply_of_aemeasurable hSY (MeasurableSet.cylinder S hB),
        hYpre, ← Measure.map_apply_of_aemeasurable hFYmeas hB]
    rw [hXcyl, hRestrMap, ← hYcyl]
  have htotal : μX Set.univ = μY Set.univ := by
    simp [μX, μY, Measure.map_apply_of_aemeasurable hSX MeasurableSet.univ,
      Measure.map_apply_of_aemeasurable hSY MeasurableSet.univ]
  have hμeq : μX = μY := MeasureTheory.ext_of_generate_finite
    (MeasureTheory.measurableCylinders (fun _ : ℚ≥0 => ℝ))
    MeasureTheory.generateFrom_measurableCylinders.symm
    MeasureTheory.isPiSystem_measurableCylinders hCyl htotal
  refine ⟨hSX, ?_⟩
  simpa [SX, SY, μX, μY] using hμeq

/-- Every measurable statistic of the rational skeleton has a law fixed by the Lévy measure. -/
theorem IsSubordinatorLM.hasLaw_ratSkeleton_statistic_of_same_levy
    {Ω Ω' α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    (hX : IsSubordinatorLM X P ν) (hY : IsSubordinatorLM Y P' ν)
    (F : (ℚ≥0 → ℝ) → α) (hF : Measurable F) :
    HasLaw (fun ω => F (fun q => X q ω))
      (P'.map (fun ω => F (fun q => Y q ω))) P := by
  let SX : Ω → (ℚ≥0 → ℝ) := fun ω q => X q ω
  let SY : Ω' → (ℚ≥0 → ℝ) := fun ω q => Y q ω
  have hSX : AEMeasurable SX P := IsSubordinatorLM.aemeasurable_ratSkeleton hX
  have hSY : AEMeasurable SY P' := IsSubordinatorLM.aemeasurable_ratSkeleton hY
  have hskel := IsSubordinatorLM.hasLaw_ratSkeleton_of_same_levy hX hY
  refine ⟨(hF.aemeasurable.comp_aemeasurable hSX), ?_⟩
  calc
    P.map (fun ω => F (SX ω)) = (P.map SX).map F :=
      (hF.aemeasurable.map_map_of_aemeasurable hSX).symm
    _ = (P'.map SY).map F := congrArg (fun μ : Measure (ℚ≥0 → ℝ) => μ.map F) hskel.2
    _ = P'.map (fun ω => F (SY ω)) := hF.aemeasurable.map_map_of_aemeasurable hSY

end LISPowerLaw.Proofs.Subordinator

end
