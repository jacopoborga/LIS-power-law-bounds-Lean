module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Frozen.D181_IsAbsorbedPositiveSelfSimilarMarkov
public import LISPowerLaw.Proofs.Paper.PSSMP.LaplaceExponent

/-! Provider of `LISPowerLaw.Paper.prop2_3_laplace_exponent` (frozen in `LISPowerLaw/Frozen/T190_prop2_3_laplace_exponent.lean`). This module must never import the
frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Provider: the statement is proved in landed code as `LISPowerLaw.Proofs.Paper.PSSMP.prop2_3_laplace_exponent`. -/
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

  by apply LISPowerLaw.Proofs.Paper.PSSMP.prop2_3_laplace_exponent <;> assumption

end LISPowerLaw.Impl

end
