module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Frozen.D181_IsAbsorbedPositiveSelfSimilarMarkov
public import LISPowerLaw.Proofs.Paper.HausdorffDim.Main

/-! Provider of `LISPowerLaw.Paper.lem2_1_e_hausdorff_dimension` (frozen in `LISPowerLaw/Frozen/T186_lem2_1_e_hausdorff_dimension.lean`). This module must never import the
frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Provider: the statement is proved in landed code as `LISPowerLaw.Proofs.Paper.HausdorffDim.lem2_1_e_hausdorff_dimension`. -/
theorem lem2_1_e_hausdorff_dimension
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P, dimH {t : I | ¬ IsRegularPoint (e ω) t} = 1 / 2 :=

  by apply LISPowerLaw.Proofs.Paper.HausdorffDim.lem2_1_e_hausdorff_dimension <;> assumption

end LISPowerLaw.Impl

end
