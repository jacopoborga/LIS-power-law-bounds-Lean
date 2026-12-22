module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Frozen.D181_IsAbsorbedPositiveSelfSimilarMarkov
public import LISPowerLaw.Impl.lem2_1_a_local_minima

/-! Frozen anchor `LISPowerLaw.Paper.lem2_1_a_local_minima`. Do not edit: hashed in the frozen manifest. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace LISPowerLaw.Paper

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Lemma 2.1(a), L701, with the interior restriction of E-22. -/
theorem lem2_1_a_local_minima
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P,
      let L := {m : I | m ∈ Set.Ioo (0 : I) 1 ∧ IsLocalMin (e ω) m}
      (∀ m ∈ L, ∀ᶠ u in 𝓝[≠] m, e ω m < e ω u) ∧
        L.Countable ∧ Set.InjOn (e ω) L ∧ Dense L :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LISPowerLaw.Impl.lem2_1_a_local_minima P e he_meas he
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LISPowerLaw.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
