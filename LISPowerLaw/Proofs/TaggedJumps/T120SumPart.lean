module
public import LISPowerLaw.Proofs.TaggedJumps.T120XiSum
public import LISPowerLaw.Proofs.TaggedLaw.Export
public import LISPowerLaw.Proofs.Regularity.RationalLocalMinima
public import LISPowerLaw.Proofs.ExcursionRegularity.Positivity
public import LISPowerLaw.Proofs.TagBranching.InteriorPositivity

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedJumps

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- The first component of T120 follows from TLAW, SUB, and TJ1. -/
theorem taggedLampertiXi_eq_markedJumpSum_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P) :
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0,
      taggedLampertiXi (e ω) (U ω) u =
        (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) Set.univ u : EReal) := by
  have hUindPath : IndepFun (fun ω t => e ω t) U P :=
    hU_ind.comp measurable_fst measurable_id
  have hT := LISPowerLaw.Proofs.TaggedLaw.prop2_3_law_tagged
    P e U he_meas he hU hUindPath
  have hreg := LISPowerLaw.Proofs.Regularity.ae_localMin_strict_distinct he_meas he
  have hpos := LISPowerLaw.Proofs.ExcursionRegularity.ae_pos_interior e he_meas he
  have htag := LISPowerLaw.Proofs.TagBranching.ae_tag_interior_and_positive
    P e U he_meas he hU
  filter_upwards [ae_taggedLampertiXi_eq_markedJumpSum P e s U hT.2.1
      hreg (by filter_upwards [hpos] with ω hω; exact fun v hv => hω v hv.1 hv.2)
      (by filter_upwards [htag] with ω hω; exact hω.1) hT.1]
    with ω hω
  exact hω

end LISPowerLaw.Proofs.TaggedJumps

end
