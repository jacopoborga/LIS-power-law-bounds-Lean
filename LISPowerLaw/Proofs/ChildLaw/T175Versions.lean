module

public import Mathlib
public import LISPowerLaw.Frozen.D98_cellSignRelation

@[expose] public section

namespace LISPowerLaw.Proofs.ChildLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- The cone of nonnegative continuous paths is a Borel subset of the continuous-map space. -/
theorem measurableSet_nonnegativeContinuousPaths :
    MeasurableSet {f : C(I, ℝ) | ∀ x : I, 0 ≤ f x} := by
  let K : Set C(I, ℝ) := {f | ∀ x : I, 0 ≤ f x}
  have hK : IsClosed K := by
    rw [show K = ⋂ x : I, (fun f : C(I, ℝ) => f x) ⁻¹' Set.Ici (0 : ℝ) by
      ext f
      simp [K]]
    exact isClosed_iInter fun x => isClosed_Ici.preimage (continuous_eval_const x)
  change MeasurableSet K
  exact hK.measurableSet

/-- Modify a continuous-path-valued process on its null exceptional set so every sample path is
nonnegative, preserving measurability and its almost-sure values. -/
theorem exists_measurable_nonnegative_path_version {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (e : Ω → C(I, ℝ))
    (heval : ∀ t : I, Measurable fun ω => e ω t)
    (hpath : ∀ᵐ ω ∂P, ∀ x : I, 0 ≤ e ω x) :
    ∃ e' : Ω → C(I, ℝ), Measurable e' ∧ e' =ᵐ[P] e ∧
      ∀ ω x, 0 ≤ e' ω x := by
  classical
  have he : Measurable e := ContinuousMap.measurable_iff_eval.mpr heval
  have hK : MeasurableSet {ω | ∀ x : I, 0 ≤ e ω x} :=
    measurableSet_preimage he measurableSet_nonnegativeContinuousPaths
  let e' : Ω → C(I, ℝ) := fun ω => if hω : ∀ x : I, 0 ≤ e ω x then e ω else 0
  have he' : Measurable e' := by
    change Measurable (fun ω => if ω ∈ {ω | ∀ x : I, 0 ≤ e ω x} then e ω else 0)
    exact Measurable.ite hK he measurable_const
  have heq : e' =ᵐ[P] e := by
    filter_upwards [hpath] with ω hω
    simp [e', hω]
  refine ⟨e', he', heq, ?_⟩
  intro ω x
  by_cases hω : ∀ x : I, 0 ≤ e ω x
  · change 0 ≤ (if h : ∀ x : I, 0 ≤ e ω x then e ω else 0) x
    rw [dite_eq_left hω]
    exact hω x
  · change 0 ≤ (if h : ∀ x : I, 0 ≤ e ω x then e ω else 0) x
    rw [dite_eq_right hω]
    exact le_rfl

/-- Brownian-excursion law is unchanged by replacing the continuous path with an almost-surely
equal continuous path. -/
theorem isBrownianExcursion_congr_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (e e' : Ω → C(I, ℝ)) (he : IsBrownianExcursion e P)
    (hee : e =ᵐ[P] e') : IsBrownianExcursion e' P := by
  rcases he with ⟨Ω', mΩ', P', W, hW, hP, hP', hBrown, hE, hV, hmap⟩
  have hcoerce : (fun ω => (e ω : I → ℝ)) =ᵐ[P] fun ω => (e' ω : I → ℝ) := by
    filter_upwards [hee] with ω hω
    exact congrArg (fun f : C(I, ℝ) => (f : I → ℝ)) hω
  have hE' : AEMeasurable (fun ω => (e' ω : I → ℝ)) P := hE.congr hcoerce
  have hmap' : P.map (fun ω => (e' ω : I → ℝ)) =
      P'.map (fun ω' => vervaat (bridgePath W hW ω')) := by
    calc
      P.map (fun ω => (e' ω : I → ℝ)) = P.map (fun ω => (e ω : I → ℝ)) :=
        Measure.map_congr hcoerce.symm
      _ = P'.map (fun ω' => vervaat (bridgePath W hW ω')) := hmap
  exact ⟨Ω', mΩ', P', W, hW, hP, hP', hBrown, hE', hV, hmap'⟩

/-- Replace the sign sequence, distinguished uniform tag, and iid uniform tag sequence by
measurable versions while preserving their laws and all independence relations used by T128. -/
theorem exists_measurable_T175_versions {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (p : I) (e : Ω → C(I, ℝ))
    (s : Ω → ℕ → Sign) (T : Ω → I) (V : Ω → ℕ → I)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hT : HasLaw T (volume : Measure I) P)
    (hV : HasLaw V (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hTind : IndepFun T (fun ω => ((fun t => e ω t : I → ℝ), s ω)) P)
    (hTV : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω, T ω)) V P) :
    ∃ s' : Ω → ℕ → Sign, ∃ T' : Ω → I, ∃ V' : Ω → ℕ → I,
      Measurable s' ∧ Measurable T' ∧ Measurable V' ∧
      s =ᵐ[P] s' ∧ T =ᵐ[P] T' ∧ V =ᵐ[P] V' ∧
      HasLaw s' (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P ∧
      HasLaw T' (volume : Measure I) P ∧
      HasLaw V' (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P ∧
      IndepFun (fun ω t => e ω t) s' P ∧
      IndepFun T' (fun ω => ((fun t => e ω t : I → ℝ), s' ω)) P ∧
      IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s' ω, T' ω)) V' P := by
  let s' := hs.aemeasurable.mk s
  let T' := hT.aemeasurable.mk T
  let V' := hV.aemeasurable.mk V
  have hsmeas : Measurable s' := hs.aemeasurable.measurable_mk
  have hTmeas : Measurable T' := hT.aemeasurable.measurable_mk
  have hVmeas : Measurable V' := hV.aemeasurable.measurable_mk
  have hseq : s =ᵐ[P] s' := hs.aemeasurable.ae_eq_mk
  have hTeq : T =ᵐ[P] T' := hT.aemeasurable.ae_eq_mk
  have hVeq : V =ᵐ[P] V' := hV.aemeasurable.ae_eq_mk
  have hslaw : HasLaw s' (Measure.infinitePi fun _ : ℕ =>
      bernoulliMeasure Sign.plus Sign.minus p) P := hs.congr hseq.symm
  have hTlaw : HasLaw T' (volume : Measure I) P := hT.congr hTeq.symm
  have hVlaw : HasLaw V' (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P :=
    hV.congr hVeq.symm
  have hes' : IndepFun (fun ω t => e ω t) s' P := hes.congr Filter.EventuallyEq.rfl hseq
  have hEpair : (fun ω => ((fun t => e ω t : I → ℝ), s ω)) =ᵐ[P]
      (fun ω => ((fun t => e ω t : I → ℝ), s' ω)) := by
    filter_upwards [hseq] with ω hω
    simp [hω]
  have hTind' : IndepFun T' (fun ω => ((fun t => e ω t : I → ℝ), s' ω)) P :=
    hTind.congr hTeq hEpair
  have hTriple : (fun ω => ((fun t => e ω t : I → ℝ), s ω, T ω)) =ᵐ[P]
      (fun ω => ((fun t => e ω t : I → ℝ), s' ω, T' ω)) := by
    filter_upwards [hseq, hTeq] with ω hsω hTω
    simp [hsω, hTω]
  have hTV' : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s' ω, T' ω)) V' P :=
    hTV.congr hTriple hVeq
  exact ⟨s', T', V', hsmeas, hTmeas, hVmeas, hseq, hTeq, hVeq,
    hslaw, hTlaw, hVlaw, hes', hTind', hTV'⟩

end LISPowerLaw.Proofs.ChildLaw

end
