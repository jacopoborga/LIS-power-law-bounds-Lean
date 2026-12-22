module

public import LISPowerLaw.Proofs.Branching.ChildEnumeration

/-! Null-set-safe measurable enumerations for sub-excursion minima. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Branching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open Classical
open scoped unitInterval ENNReal NNReal
/-- The affine image of measurable interval-valued endpoint and parameter maps is measurable. -/
theorem measurable_affineIntervalParam {Ω : Type*} [MeasurableSpace Ω]
    (a c u : Ω → I) (ha : Measurable a) (hc : Measurable c) (hu : Measurable u) :
    Measurable fun ω =>
      LISPowerLaw.Proofs.ExcursionRegularity.affineIntervalParam (a ω) (c ω) (u ω) := by
  have hcoord : Measurable fun ω =>
      (1 - (u ω : ℝ)) * (a ω : ℝ) + (u ω : ℝ) * (c ω : ℝ) := by
    fun_prop
  have hbound (ω : Ω) :
      (1 - (u ω : ℝ)) * (a ω : ℝ) + (u ω : ℝ) * (c ω : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    (LISPowerLaw.Proofs.ExcursionRegularity.affineIntervalParam
      (a ω) (c ω) (u ω)).property
  have hpoint : Measurable fun ω =>
      (⟨(1 - (u ω : ℝ)) * (a ω : ℝ) + (u ω : ℝ) * (c ω : ℝ), hbound ω⟩ : I) := by
    exact hcoord.subtype_mk
  convert hpoint using 1
  funext ω
  apply Subtype.ext
  rfl
end LISPowerLaw.Proofs.Branching

end
