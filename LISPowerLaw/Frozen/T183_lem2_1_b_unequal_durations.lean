module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Frozen.D181_IsAbsorbedPositiveSelfSimilarMarkov
public import LISPowerLaw.Impl.lem2_1_b_unequal_durations

/-! Frozen anchor `LISPowerLaw.Paper.lem2_1_b_unequal_durations`. Do not edit: hashed in the frozen manifest. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace LISPowerLaw.Paper

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Lemma 2.1(b), L702. Durations are the volumes of the two sides of D80. -/
theorem lem2_1_b_unequal_durations
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P, ∀ m : I, ∀ hm : m ∈ Set.Ioo (0 : I) 1 ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → e ω m ≤ e ω x,
      volume (splitCell (e ω) m hm ∩ Set.Iio m) ≠
        volume (splitCell (e ω) m hm ∩ Set.Ioi m) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LISPowerLaw.Impl.lem2_1_b_unequal_durations P e he_meas he
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LISPowerLaw.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
