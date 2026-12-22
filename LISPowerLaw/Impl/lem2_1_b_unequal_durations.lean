module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Frozen.D181_IsAbsorbedPositiveSelfSimilarMarkov
public import LISPowerLaw.Proofs.Paper.Lemma21.UnequalDurations

/-! Provider of `LISPowerLaw.Paper.lem2_1_b_unequal_durations` (frozen in `LISPowerLaw/Frozen/T183_lem2_1_b_unequal_durations.lean`). This module must never import the
frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Provider: the statement is proved in landed code as `LISPowerLaw.Proofs.Paper.Lemma21.lem2_1_b_unequal_durations`. -/
theorem lem2_1_b_unequal_durations
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P, ∀ m : I, ∀ hm : m ∈ Set.Ioo (0 : I) 1 ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → e ω m ≤ e ω x,
      volume (splitCell (e ω) m hm ∩ Set.Iio m) ≠
        volume (splitCell (e ω) m hm ∩ Set.Ioi m) :=

  by apply LISPowerLaw.Proofs.Paper.Lemma21.lem2_1_b_unequal_durations <;> assumption

end LISPowerLaw.Impl

end
