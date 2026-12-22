module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Frozen.D181_IsAbsorbedPositiveSelfSimilarMarkov
public import LISPowerLaw.Impl.prop2_3_laplace_exponent

/-! Frozen anchor `LISPowerLaw.Paper.prop2_3_laplace_exponent`. Do not edit: hashed in the frozen manifest. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace LISPowerLaw.Paper

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Proposition 2.3, (2.4), L785–789. D64 supplies the displayed density on (0,∞). -/
theorem prop2_3_laplace_exponent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P) :
    (∀ᵐ ω ∂P, taggedLampertiXi (e ω) (U ω) 1 ≠ ⊤) ∧
    ∀ q : ℝ, -(1 / 2 : ℝ) < q →
      let ξ₁ := fun ω => (taggedLampertiXi (e ω) (U ω) 1).toReal
      Integrable (fun ω => Real.exp (-q * ξ₁ ω)) P ∧
      0 < (∫ ω, Real.exp (-q * ξ₁ ω) ∂P) ∧
      Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-q * (x : ℝ))) levyMeasureTagged ∧
      -Real.log (∫ ω, Real.exp (-q * ξ₁ ω) ∂P) =
        ∫ x, 1 - Real.exp (-q * (x : ℝ)) ∂levyMeasureTagged :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LISPowerLaw.Impl.prop2_3_laplace_exponent P e U he_meas he hU hU_ind
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LISPowerLaw.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
