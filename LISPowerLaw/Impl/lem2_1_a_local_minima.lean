module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Frozen.D181_IsAbsorbedPositiveSelfSimilarMarkov
public import LISPowerLaw.Proofs.Paper.Lemma21.LocalMinima

/-! Provider of `LISPowerLaw.Paper.lem2_1_a_local_minima` (frozen in `LISPowerLaw/Frozen/T182_lem2_1_a_local_minima.lean`). This module must never import the
frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Provider: the statement is proved in landed code as `LISPowerLaw.Proofs.Paper.Lemma21.lem2_1_a_local_minima`. -/
theorem lem2_1_a_local_minima
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P,
      let L := {m : I | m ∈ Set.Ioo (0 : I) 1 ∧ IsLocalMin (e ω) m}
      (∀ m ∈ L, ∀ᶠ u in 𝓝[≠] m, e ω m < e ω u) ∧
        L.Countable ∧ Set.InjOn (e ω) L ∧ Dense L :=

  by apply LISPowerLaw.Proofs.Paper.Lemma21.lem2_1_a_local_minima <;> assumption

end LISPowerLaw.Impl

end
