module

public import Mathlib
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Extension from bounded continuous test functions to arbitrary measurable nonnegative tests. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal BoundedContinuousFunction

namespace LISPowerLaw.Proofs.StrongBranching

/-- On a Borel pseudo-metrizable space, equality of integrals for bounded continuous
nonnegative tests determines finite measures, hence all nonnegative measurable integrals. -/
theorem lintegral_eq_of_boundedContinuous_tests
    {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [HasOuterApproxClosed Ω] [BorelSpace Ω]
    {μ ν : Measure Ω} [IsFiniteMeasure μ]
    (htest : ∀ f : Ω →ᵇ ℝ≥0, ∫⁻ x, f x ∂μ = ∫⁻ x, f x ∂ν)
    (g : Ω → ℝ≥0∞) :
    ∫⁻ x, g x ∂μ = ∫⁻ x, g x ∂ν := by
  have hμν : μ = ν :=
    ext_of_forall_lintegral_eq_of_IsFiniteMeasure htest
  rw [hμν]

end LISPowerLaw.Proofs.StrongBranching

end
