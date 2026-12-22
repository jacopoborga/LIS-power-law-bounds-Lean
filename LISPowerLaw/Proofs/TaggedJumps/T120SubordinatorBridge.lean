module
public import LISPowerLaw.Proofs.TaggedLaw.Export
public import LISPowerLaw.Proofs.Subordinator.JumpMeasure
public import LISPowerLaw.Proofs.TaggedJumps.T120SubordinatorJumps

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedJumps

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror LISPowerLaw.Proofs.PoissonRM
open scoped unitInterval ENNReal NNReal

/-- The gate-one tagged law supplies the exact `IsSubordinatorLM` input needed by SUB. -/
theorem taggedLampertiXi_isSubordinatorLM
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P) :
    IsSubordinatorLM (fun u ω => (taggedLampertiXi (e ω) (U ω) u).toReal) P
      levyMeasureTagged := by
  have h := LISPowerLaw.Proofs.TaggedLaw.prop2_3_law_tagged P e U he_meas he hU hU_ind
  exact h.2.1
end LISPowerLaw.Proofs.TaggedJumps

end
