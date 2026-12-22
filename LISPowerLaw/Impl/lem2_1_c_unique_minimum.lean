module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Frozen.D181_IsAbsorbedPositiveSelfSimilarMarkov
public import LISPowerLaw.Proofs.Paper.Lemma21.UniqueMinimum

/-! Provider of `LISPowerLaw.Paper.lem2_1_c_unique_minimum` (frozen in `LISPowerLaw/Frozen/T184_lem2_1_c_unique_minimum.lean`). This module must never import the
frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Provider: the statement is proved in landed code as `LISPowerLaw.Proofs.Paper.Lemma21.lem2_1_c_unique_minimum`. -/
theorem lem2_1_c_unique_minimum
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P, ∀ x y : I, IsRegularPoint (e ω) x → IsRegularPoint (e ω) y → x < y →
      ∃ m : I, IsUniqueMinOn (e ω) x y m ∧ ∀ᶠ u in 𝓝[≠] m, e ω m < e ω u :=

  by apply LISPowerLaw.Proofs.Paper.Lemma21.lem2_1_c_unique_minimum <;> assumption

end LISPowerLaw.Impl

end
