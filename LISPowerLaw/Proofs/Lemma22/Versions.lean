module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D07_IsCondIIDSample

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

namespace LISPowerLaw.Proofs.Lemma22

open LISPowerLaw

/-- The Borel information in a continuous path is exactly the information in all its evaluations.
This lets independence stated for the path as a function-valued process be used for its
continuous-map representation. -/
theorem indepContinuousPath_of_indepEvaluations
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → ℕ → I)
    (hInd : (fun ω => ((fun t : I => e ω t), s ω)) ⟂ᵢ[P] U) :
    (fun ω => (e ω, s ω)) ⟂ᵢ[P] U := by
  have hpath : (borel C(I, ℝ)).comap e =
      (inferInstance : MeasurableSpace (I → ℝ)).comap (fun ω t => e ω t) := by
    change (ContinuousMap.measurableSpace : MeasurableSpace C(I, ℝ)).comap e = _
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rfl
  have hpair : (inferInstance : MeasurableSpace (C(I, ℝ) × (ℕ → Sign))).comap
      (fun ω => (e ω, s ω)) =
      ((inferInstance : MeasurableSpace ((I → ℝ) × (ℕ → Sign))).comap
          (fun ω => ((fun t : I => e ω t), s ω))) := by
    change ((borel C(I, ℝ)).prod (inferInstance : MeasurableSpace (ℕ → Sign))).comap
        (fun ω => (e ω, s ω)) =
      ((inferInstance : MeasurableSpace (I → ℝ)).prod
        (inferInstance : MeasurableSpace (ℕ → Sign))).comap
          (fun ω => ((fun t : I => e ω t), s ω))
    rw [MeasurableSpace.comap_prodMk, MeasurableSpace.comap_prodMk, hpath]
  rw [IndepFun_iff_Indep] at hInd ⊢
  rw [hpair]
  exact hInd

/-- Measurable versions of the signs and uniform sequence preserve their laws and their
independence from the excursion/sign pair. This packages the null-modification step needed before
applying the conditional-iid construction. -/
theorem measurableVersions_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {e : Ω → C(I, ℝ)} {s : Ω → ℕ → Sign} {U : ℕ → Ω → I}
    {μs : Measure (ℕ → Sign)} {μU : Measure (ℕ → I)}
    (hs : HasLaw s μs P)
    (hU : HasLaw (fun ω i => U i ω) μU P)
    (hInd : (fun ω => (e ω, s ω)) ⟂ᵢ[P] (fun ω i => U i ω)) :
    ∃ s' : Ω → ℕ → Sign, ∃ U' : Ω → ℕ → I,
      Measurable s' ∧ Measurable U' ∧
      s =ᵐ[P] s' ∧ (fun ω i => U i ω) =ᵐ[P] U' ∧
      HasLaw s' μs P ∧ HasLaw U' μU P ∧
      (fun ω => (e ω, s' ω)) ⟂ᵢ[P] U' := by
  let s' := hs.aemeasurable.mk s
  let Useq := fun ω i => U i ω
  let U' := hU.aemeasurable.mk Useq
  have hsmeas : Measurable s' := hs.aemeasurable.measurable_mk
  have hUseq_meas : Measurable U' := hU.aemeasurable.measurable_mk
  have hseq : s =ᵐ[P] s' := hs.aemeasurable.ae_eq_mk
  have hUseq : Useq =ᵐ[P] U' := hU.aemeasurable.ae_eq_mk
  have hs' : HasLaw s' μs P := hs.congr hseq.symm
  have hU' : HasLaw U' μU P := hU.congr hUseq.symm
  have hpair : (fun ω => (e ω, s ω)) =ᵐ[P] (fun ω => (e ω, s' ω)) := by
    filter_upwards [hseq] with ω hω
    simp [hω]
  have hInd' : (fun ω => (e ω, s' ω)) ⟂ᵢ[P] U' :=
    hInd.congr hpair hUseq
  exact ⟨s', U', hsmeas, hUseq_meas, hseq, hUseq, hs', hU', hInd'⟩

end LISPowerLaw.Proofs.Lemma22

end
