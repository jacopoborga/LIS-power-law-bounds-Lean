module

public import LISPowerLaw.Proofs.TagBranching.BridgeLevelTest

/-! Factor arbitrary stopped outer-path tests from the retained bridge path. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

/-- Independent Brownian processes give independent outer paths and retained bridge. -/
theorem indepFun_brownianOuterPaths_bridgePath
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : Fin 3 → ℝ≥0 → Ω → ℝ)
    (hW : ∀ i ω, Continuous fun t => W i t ω)
    (hB : ∀ i, IsBrownianReal (W i) P)
    (hind : iIndepFun (fun i ω t => W i t ω) P) :
    IndepFun
      (fun ω => ((⟨fun t => W 1 t ω, hW 1 ω⟩ : C(ℝ≥0, ℝ)),
        (⟨fun t => W 2 t ω, hW 2 ω⟩ : C(ℝ≥0, ℝ))))
      (fun ω => bridgePath (W 0) (hW 0) ω) P := by
  let Cpath : Fin 3 → Ω → C(ℝ≥0, ℝ) := fun i ω =>
    ⟨fun t => W i t ω, hW i ω⟩
  have hle : ∀ i,
      MeasurableSpace.comap (Cpath i) (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) ≤
        MeasurableSpace.comap (fun ω t => W i t ω)
          (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) := by
    intro i
    let m : MeasurableSpace Ω := MeasurableSpace.comap
      (fun ω t => W i t ω) (inferInstance : MeasurableSpace (ℝ≥0 → ℝ))
    have hYm : @Measurable Ω C(ℝ≥0, ℝ) m _ (Cpath i) := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro t
      have heval : (fun ω => Cpath i ω t) =
          (fun w : ℝ≥0 → ℝ => w t) ∘ (fun ω t => W i t ω) := by
        funext ω
        rfl
      rw [measurable_iff_comap_le]
      change MeasurableSpace.comap (fun ω => Cpath i ω t) inferInstance ≤ m
      rw [heval]
      exact MeasurableSpace.comap_le_comap_of_eq_comp
        (fun w : ℝ≥0 → ℝ => w t) (measurable_pi_apply t) rfl
    exact hYm.comap_le
  have hprocInd := (iIndepFun_iff_iIndep _ (fun i ω t => W i t ω) P).mp hind
  have hpathInd := iIndep_of_iIndep_of_le hprocInd hle
  have hCpathInd : iIndepFun Cpath P :=
    (iIndepFun_iff_iIndep _ Cpath P).mpr hpathInd
  have hCpathMeas : ∀ i, AEMeasurable (Cpath i) P := by
    intro i
    apply aemeasurable_continuous_path_locallyCompact
    intro t
    exact (hB i).toIsPreBrownianReal.aemeasurable t
  have houterInd : IndepFun (fun ω => (Cpath 1 ω, Cpath 2 ω))
      (Cpath 0) P :=
    hCpathInd.indepFun_prodMk₀ hCpathMeas 1 2 0 (by decide) (by decide)
  let bridgeFromPath : C(ℝ≥0, ℝ) → C(I, ℝ) := fun f =>
    ⟨fun t => f (t : ℝ).toNNReal - (t : ℝ) * f 1, by fun_prop⟩
  have hbridgeFromPath : Measurable bridgeFromPath := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    dsimp [bridgeFromPath]
    fun_prop
  have hresult := houterInd.comp measurable_id hbridgeFromPath
  have hbridgeEq : (fun ω => bridgeFromPath (Cpath 0 ω)) =
      (fun ω => bridgePath (W 0) (hW 0) ω) := by
    funext ω
    apply ContinuousMap.ext
    intro t
    rfl
  have hbridgeAE : (bridgeFromPath ∘ Cpath 0) =ᵐ[P]
      (fun ω => bridgePath (W 0) (hW 0) ω) := by
    filter_upwards [] with ω
    exact congrFun hbridgeEq ω
  exact hresult.congr (Filter.EventuallyEq.rfl) hbridgeAE

/-- Independent Brownian processes give independent stopped outer paths and retained bridge. -/
theorem indepFun_brownianStoppedPaths_bridgePath
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : Fin 3 → ℝ≥0 → Ω → ℝ)
    (hW : ∀ i ω, Continuous fun t => W i t ω)
    (hB : ∀ i, IsBrownianReal (W i) P)
    (hind : iIndepFun (fun i ω t => W i t ω) P)
    (y : ℝ) :
    IndepFun
      (fun ω => (stopBelow (W 1 · ω) y, stopBelow (W 2 · ω) y))
      (fun ω => bridgePath (W 0) (hW 0) ω) P := by
  let Cpath : Fin 3 → Ω → C(ℝ≥0, ℝ) := fun i ω =>
    ⟨fun t => W i t ω, hW i ω⟩
  let stopPair : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) →
      (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) := fun z =>
    (stopBelow (fun t => z.1 t) y, stopBelow (fun t => z.2 t) y)
  have hstopPair : Measurable stopPair := by
    exact (measurable_stopBelow y).comp measurable_fst |>.prodMk
      ((measurable_stopBelow y).comp measurable_snd)
  have hresult := (indepFun_brownianOuterPaths_bridgePath W hW hB hind).comp
    hstopPair measurable_id
  have hstopEq : (fun ω => stopPair (Cpath 1 ω, Cpath 2 ω)) =
      (fun ω => (stopBelow (W 1 · ω) y, stopBelow (W 2 · ω) y)) := by
    funext ω
    rfl
  exact hresult.congr (Filter.EventuallyEq.of_eq hstopEq) Filter.EventuallyEq.rfl
end LISPowerLaw.Proofs.TagBranching

end
