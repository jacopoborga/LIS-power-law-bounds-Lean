module

public import LISPowerLaw.Proofs.TagBranching.BridgeLevelX3

/-! Apply the X3 bridge-level measure identity to arbitrary measurable tests. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- The X3 measure identity gives the weighted test-integral identity at every positive bridge
level. Keeping this step at the measure level allows later child/outside observables to be
substituted as measurable tests. -/
theorem lintegral_bridgeLevel_test
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : Fin 3 → ℝ≥0 → Ω → ℝ)
    (hW : ∀ i ω, Continuous fun t => W i t ω)
    (hB : ∀ i, IsBrownianReal (W i) P)
    (hind : iIndepFun (fun i ω t => W i t ω) P)
    (y : ℝ) (hy : 0 < y)
    (G : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (I → ℝ) → ℝ≥0∞)
    (hG : Measurable G) :
    ∫⁻ ω in bridgeLevelEvent W hW y,
        G (bridgeLevelPieces W hW y ω) ∂P =
      ∫⁻ ω, bridgeLevelDensity W y ω *
        G (bridgeLevelStoppedPieces W hW y ω) ∂P := by
  have hpieces : AEMeasurable (bridgeLevelPieces W hW y)
      (P.restrict (bridgeLevelEvent W hW y)) :=
    (aemeasurable_bridgeLevelPieces W hW hB y).restrict
  have hstopped : AEMeasurable (bridgeLevelStoppedPieces W hW y) P := by
    have hpath₁ : AEMeasurable
        (fun ω => (⟨fun t => W 1 t ω, hW 1 ω⟩ : C(ℝ≥0, ℝ))) P := by
      apply aemeasurable_continuous_path_locallyCompact
      intro t
      exact (hB 1).toIsPreBrownianReal.aemeasurable t
    have hpath₂ : AEMeasurable
        (fun ω => (⟨fun t => W 2 t ω, hW 2 ω⟩ : C(ℝ≥0, ℝ))) P := by
      apply aemeasurable_continuous_path_locallyCompact
      intro t
      exact (hB 2).toIsPreBrownianReal.aemeasurable t
    have hstop₁ : AEMeasurable
        (fun ω => LISPowerLaw.Proofs.BridgeDecomp.stopBelow (W 1 · ω) y) P := by
      have hm := (LISPowerLaw.Proofs.BridgeDecomp.measurable_stopBelow y).comp_aemeasurable
        hpath₁
      change AEMeasurable (fun ω =>
        LISPowerLaw.Proofs.BridgeDecomp.stopBelow (W 1 · ω) y) P
      exact hm
    have hstop₂ : AEMeasurable
        (fun ω => LISPowerLaw.Proofs.BridgeDecomp.stopBelow (W 2 · ω) y) P := by
      have hm := (LISPowerLaw.Proofs.BridgeDecomp.measurable_stopBelow y).comp_aemeasurable
        hpath₂
      change AEMeasurable (fun ω =>
        LISPowerLaw.Proofs.BridgeDecomp.stopBelow (W 2 · ω) y) P
      exact hm
    have hbridgeRaw : AEMeasurable
        (fun ω => (LISPowerLaw.bridgePath (W 0) (hW 0) ω : I → ℝ)) P := by
      have hraw : Measurable (fun f : C(I, ℝ) => (f : I → ℝ)) := by
        apply Measurable.of_eval
        intro t
        exact continuous_eval.measurable.comp
          (measurable_id.prodMk measurable_const)
      exact hraw.comp_aemeasurable
        (LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath
          (hB 0) (hW 0))
    change AEMeasurable (fun ω =>
      (LISPowerLaw.Proofs.BridgeDecomp.stopBelow (W 1 · ω) y,
        LISPowerLaw.Proofs.BridgeDecomp.stopBelow (W 2 · ω) y,
        (LISPowerLaw.bridgePath (W 0) (hW 0) ω : I → ℝ))) P
    exact hstop₁.prodMk (hstop₂.prodMk hbridgeRaw)
  have hstoppedDensity : AEMeasurable (bridgeLevelStoppedPieces W hW y)
      (P.withDensity (bridgeLevelDensity W y)) :=
    hstopped.mono_ac
      (MeasureTheory.withDensity_absolutelyContinuous P (bridgeLevelDensity W y))
  have hdensity : AEMeasurable (bridgeLevelDensity W y) P :=
    aemeasurable_bridgeLevelDensity W hB hW y
  have hlaw := bridge_twoSided_level_map_eq W hW hB hind y hy
  calc
    ∫⁻ ω in bridgeLevelEvent W hW y,
        G (bridgeLevelPieces W hW y ω) ∂P =
      ∫⁻ z, G z ∂(P.restrict (bridgeLevelEvent W hW y)).map
        (bridgeLevelPieces W hW y) := by
          exact (lintegral_map' hG.aemeasurable hpieces).symm
    _ = ∫⁻ z, G z ∂(P.withDensity (bridgeLevelDensity W y)).map
          (bridgeLevelStoppedPieces W hW y) := by rw [hlaw]
    _ = ∫⁻ ω, G (bridgeLevelStoppedPieces W hW y ω)
          ∂P.withDensity (bridgeLevelDensity W y) :=
            lintegral_map' hG.aemeasurable hstoppedDensity
    _ = ∫⁻ ω, bridgeLevelDensity W y ω *
          G (bridgeLevelStoppedPieces W hW y ω) ∂P := by
            exact lintegral_withDensity_eq_lintegral_mul₀' hdensity
              (hG.aemeasurable.comp_aemeasurable hstoppedDensity)

end LISPowerLaw.Proofs.TagBranching

end
