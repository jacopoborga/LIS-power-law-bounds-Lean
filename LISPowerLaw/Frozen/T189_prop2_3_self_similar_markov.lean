module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Frozen.D181_IsAbsorbedPositiveSelfSimilarMarkov
public import LISPowerLaw.Impl.prop2_3_self_similar_markov

/-! Frozen anchor `LISPowerLaw.Paper.prop2_3_self_similar_markov`. Do not edit: hashed in the frozen manifest. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace LISPowerLaw.Paper

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Proposition 2.3, L770–777. The tagged length path has the law started at one. -/
theorem prop2_3_self_similar_markov
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P) :
    ∃ Q : ℝ≥0 → Measure (ℝ≥0 → ℝ≥0),
      IsAbsorbedPositiveSelfSimilarMarkov Q (-(1 / 2 : ℝ)) ∧
      HasLaw (fun ω (h : ℝ≥0) => (taggedFragmentLength (e ω) (U ω) h).toNNReal) (Q 1) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LISPowerLaw.Impl.prop2_3_self_similar_markov P e U he_meas he hU hU_ind
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LISPowerLaw.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
