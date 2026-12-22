module

public import LISPowerLaw.Proofs.TagBranching.DeterminingTests
public import LISPowerLaw.Proofs.TagBranching.FixedHeightIntegration

/-! The integrated Vervaat disintegration determines every right-hand slice. Identify the
restricted joint law on coordinate rectangles before integrating arbitrary measurable tests. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

theorem slice_live {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I) (hm : ∀ t : I, Measurable fun ω => e ω t)
    (hU : HasLaw U (volume : Measure I) P) (h : ℝ)
    {φ : ChildSpace → ℝ≥0∞} {ψ : OutsideSpace → ℝ≥0∞}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    slice (P.map (fun ω => ((e ω : I → ℝ), U ω))) φ ψ h =
      ∫⁻ ω in {ω | h < e ω (U ω)}, φ (childPath (e ω) (U ω) h, childTag (e ω) (U ω) h) *
        ψ (outside (e ω) (U ω) h) ∂P := by
  have hp := (ContinuousMap.measurable_iff_eval.mpr hm).aemeasurable.prodMk hU.aemeasurable
  rw [(slice_representation e U hm hU hφ hψ h).1,
    ← lintegral_indicator₀ (nullMeasurableSet_liveTag e U h hp)]
  apply lintegral_congr
  intro ω
  by_cases hl : h < e ω (U ω) <;> simp [liveProduct, Set.indicator, hl]

/-- At a fixed positive level, the normalized child excursion is independent of the outside data
under the tagged survival measure. -/
theorem lintegral_child_mul_outside (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P)
    (h : ℝ) (hh : 0 < h)
    (φ : (I → ℝ) × I → ℝ≥0∞) (hφ : Measurable φ)
    (ψ : ℝ × ℝ × (I → ℝ) → ℝ≥0∞) (hψ : Measurable ψ) :
    ∫⁻ ω in {ω | h < e ω (U ω)},
        φ (childPath (e ω) (U ω) h, childTag (e ω) (U ω) h) *
          ψ (outside (e ω) (U ω) h) ∂P =
      (∫⁻ ω, φ (⇑(e ω), U ω) ∂P) *
        ∫⁻ ω in {ω | h < e ω (U ω)}, ψ (outside (e ω) (U ω) h) ∂P := by
  have hX := aemeasurable_rawPathTag_of_uniformTag e U he_meas hU
  have hY := aemeasurable_outside_of_uniformTag e U h he_meas hU
  have hXY := aemeasurable_childOutside_liveTag e U h he_meas hU
  apply lintegral_child_mul_outside_of_jointLaw P e U h φ hφ ψ hψ hX hY hXY
  apply child_outside_law_ext
  intro f g hf hg
  have hm : Measurable (fun z : ChildSpace × OutsideSpace => f z.1 * g z.2) :=
    (hf.meas.comp measurable_fst).mul (hg.meas.comp measurable_snd)
  rw [lintegral_map' hm.aemeasurable hXY, lintegral_map' hf.meas.aemeasurable hX,
    lintegral_map' hg.meas.aemeasurable hY]
  have hs := slice_factor e U he_meas he hU hU_ind hf hg hh
  dsimp only at hs
  rw [slice_live e U he_meas hU h hf.meas hg.meas,
    slice_live e U he_meas hU h unitTest_one.meas hg.meas] at hs
  simpa only [one_mul] using hs

end LISPowerLaw.Proofs.TagBranching

end
