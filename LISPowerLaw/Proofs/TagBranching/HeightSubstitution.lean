module

public import Mathlib

/-! Lebesgue-height substitution by reflection about the excursion maximum. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Reflecting the integration variable by `y = ζ - h` preserves Lebesgue measure on the
height interval `(0, ζ)`. -/
theorem lintegral_reflect_height_interval (ζ : ℝ) (F : ℝ → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ h in Set.Ioo (0 : ℝ) ζ, F (ζ - h) ∂(volume : Measure ℝ) =
      ∫⁻ y in Set.Ioo (0 : ℝ) ζ, F y ∂(volume : Measure ℝ) := by
  let R : ℝ ≃ᵐ ℝ := MeasurableEquiv.subLeft ζ
  let S : Set ℝ := Set.Ioo (0 : ℝ) ζ
  have hpre : R ⁻¹' S = S := by
    ext x
    change ζ - x ∈ Set.Ioo (0 : ℝ) ζ ↔ x ∈ Set.Ioo (0 : ℝ) ζ
    simp only [Set.mem_Ioo]
    constructor <;> intro hx <;> constructor <;> linarith
  have hpres : MeasurePreserving R (volume : Measure ℝ) volume :=
    volume.measurePreserving_sub_left ζ
  have hmap : ((volume : Measure ℝ).restrict S).map R =
      (volume : Measure ℝ).restrict S := by
    calc
      ((volume : Measure ℝ).restrict S).map R =
          ((volume : Measure ℝ).map R).restrict S := by
            symm
            rw [R.measurableEmbedding.restrict_map volume S, hpre]
      _ = (volume : Measure ℝ).restrict S := by rw [hpres.map_eq]
  calc
    ∫⁻ h in Set.Ioo (0 : ℝ) ζ, F (ζ - h) ∂(volume : Measure ℝ) =
        ∫⁻ h, F (R h) ∂(volume : Measure ℝ).restrict S := rfl
    _ = ∫⁻ y, F y ∂(volume : Measure ℝ).restrict S := by
      rw [← lintegral_map hF R.measurable, hmap]

/-- The same height reflection can be applied fiberwise when the excursion maximum depends on
the sample point. -/
theorem lintegral_reflect_random_height {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ζ : Ω → ℝ) (F : Ω → ℝ → ℝ≥0∞)
    (hF : Measurable (fun z : Ω × ℝ => F z.1 z.2)) :
    ∫⁻ ω, ∫⁻ h in Set.Ioo (0 : ℝ) (ζ ω), F ω (ζ ω - h) ∂(volume : Measure ℝ) ∂μ =
      ∫⁻ ω, ∫⁻ y in Set.Ioo (0 : ℝ) (ζ ω), F ω y ∂(volume : Measure ℝ) ∂μ := by
  apply lintegral_congr
  intro ω
  have hFω : Measurable (F ω) := by
    exact hF.comp (measurable_const.prodMk measurable_id)
  exact lintegral_reflect_height_interval (ζ ω) (F ω) hFω
end LISPowerLaw.Proofs.TagBranching

end
