module

public import LISPowerLaw.Proofs.TagBranching.DyadicStop

/-! Strong branching at a stopping height, via dyadic approximation and a monotone class. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- One-tag branching at a stopping height whose stopped event is measurable in the path-only
one-tag past. -/
theorem lintegral_child_stopping (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P)
    (τ : Ω → ℝ) (hτ0 : ∀ ω, 0 ≤ τ ω)
    (A : Set Ω) (hA : MeasurableSet A)
    (hAτ : ∀ h : ℝ, ∀ hh : 0 ≤ h,
      MeasurableSet[oneTagPast e U ⟨h, hh⟩] (A ∩ {ω | τ ω ≤ h}))
    (hAalive : ∀ ω ∈ A, τ ω < e ω (U ω))
    (φ : (I → ℝ) × I → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ ω in A,
        φ (childPath (e ω) (U ω) (τ ω), childTag (e ω) (U ω) (τ ω)) ∂P =
      P A * ∫⁻ ω, φ (⇑(e ω), U ω) ∂P := by
  have hX := aemeasurable_stopped_child e U he_meas hU τ hτ0 A hA hAτ hAalive
  have hY := aemeasurable_rawPathTag_of_uniformTag e U he_meas hU
  rw [← lintegral_map' hφ.aemeasurable hX,
    stopped_child_law e U he_meas he hU hU_ind τ hτ0 A hA hAτ hAalive,
    lintegral_smul_measure, lintegral_map' hφ.aemeasurable hY, smul_eq_mul]

end LISPowerLaw.Proofs.TagBranching

end
