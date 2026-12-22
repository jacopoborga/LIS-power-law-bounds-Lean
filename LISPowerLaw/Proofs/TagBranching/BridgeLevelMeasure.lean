module

public import Mathlib

/-! Turn a levelwise test-integral decomposition into the corresponding equality of measures. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- If all measurable tests of a restricted path-piece law agree with the corresponding
density-weighted stopped-path law, then the two measures are equal. This is the measure-level
form needed to apply a fixed-level bridge decomposition before testing against outside data. -/
theorem map_restrict_eq_map_withDensity_of_lintegral
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (E : Set Ω)
    (L R : Ω → α) (w : Ω → ℝ≥0∞)
    (hL : AEMeasurable L (μ.restrict E))
    (hw : AEMeasurable w μ)
    (hR : AEMeasurable R (μ.withDensity w))
    (hTest : ∀ g : α → ℝ≥0∞, Measurable g →
      ∫⁻ ω, g (L ω) ∂(μ.restrict E) =
        ∫⁻ ω, w ω * g (R ω) ∂μ) :
    (μ.restrict E).map L = (μ.withDensity w).map R := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map' hg.aemeasurable hL]
  calc
    ∫⁻ ω in E, g (L ω) ∂μ = ∫⁻ ω, w ω * g (R ω) ∂μ := hTest g hg
    _ = ∫⁻ ω, g (R ω) ∂μ.withDensity w := by
      symm
      exact lintegral_withDensity_eq_lintegral_mul₀' hw
        (hg.aemeasurable.comp_aemeasurable hR)
    _ = ∫⁻ z, g z ∂(μ.withDensity w).map R := by
      symm
      exact lintegral_map' hg.aemeasurable hR

end LISPowerLaw.Proofs.TagBranching

end
