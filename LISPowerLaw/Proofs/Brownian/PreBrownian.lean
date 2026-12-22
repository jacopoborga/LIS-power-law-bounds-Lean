module

public import Mathlib
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

/-! Provider of `LISPowerLaw.Gates.gate_exists_preBrownianReal` (frozen in `LISPowerLaw/Frozen/T195_gate_exists_preBrownianReal.lean`). Proof work goes here; this module must
never import the frozen anchor. -/

/-! Plan: `P = projectiveLimit projectiveFamily`; the law of the restriction of `ω` to `I` is
`projectiveFamily I` by `isProjectiveLimit_projectiveLimit`; coordinates are measurable. -/

@[expose] public section

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Filter Topology
open scoped unitInterval NNReal

namespace LISPowerLaw.Brownian

theorem gate_exists_preBrownianReal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ t, Measurable (X t)) ∧ IsPreBrownianReal X P := by
  have hP := isProjectiveMeasureFamily_projectiveFamily
  have hL := isProjectiveLimit_projectiveLimit hP
  have : IsProbabilityMeasure (projectiveLimit (α := fun _ : ℝ≥0 => ℝ) projectiveFamily hP) :=
    hL.isProbabilityMeasure
  refine ⟨ℝ≥0 → ℝ, inferInstance, projectiveLimit projectiveFamily hP, fun t ω => ω t,
    inferInstance, fun t => measurable_pi_apply t, IsPreBrownianReal.mk' fun J => ⟨J.measurable_restrict.aemeasurable, hL J⟩⟩

end LISPowerLaw.Brownian

end
