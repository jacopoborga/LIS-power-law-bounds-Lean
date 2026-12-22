module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Frozen.D181_IsAbsorbedPositiveSelfSimilarMarkov
public import LISPowerLaw.Proofs.Paper.PSSMP.SelfSimilarMarkov

/-! Provider of `LISPowerLaw.Paper.prop2_3_self_similar_markov` (frozen in `LISPowerLaw/Frozen/T189_prop2_3_self_similar_markov.lean`). This module must never import the
frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Provider: the statement is proved in landed code as `LISPowerLaw.Proofs.Paper.PSSMP.prop2_3_self_similar_markov`. -/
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

  by apply LISPowerLaw.Proofs.Paper.PSSMP.prop2_3_self_similar_markov <;> assumption

end LISPowerLaw.Impl

end
