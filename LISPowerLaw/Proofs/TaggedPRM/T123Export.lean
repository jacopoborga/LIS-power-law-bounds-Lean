module

public import LISPowerLaw.Proofs.TaggedJumps.T120MarkedPRM
public import LISPowerLaw.Proofs.TaggedPRM.MarkedMeasurable
public import LISPowerLaw.Proofs.TaggedPRM.SelectedKillingSubordinators

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror LISPowerLaw.Proofs.TaggedJumps
open scoped unitInterval ENNReal NNReal

/-- T123: the negative-sign marked size-sum is a subordinator with Lévy measure
`levyMeasureMinus`. -/
theorem taggedXi_minus_subordinator
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P) :
    IsSubordinatorWithLevyMeasure
      (fun u ω => (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
        {y | y.2 = Sign.minus} u).toReal) P (levyMeasureMinus ⟨p, hp0, hp1⟩) := by
  have hN := taggedMarkedJumpMeasure_isPoissonRandomMeasure
    P p e s U he_meas he hs hes hU hU_ind
  have hNm := taggedMarkedJumpMeasure_aemeasurable
    P p e s U he_meas he hs hU
  exact tagged_minus_marked_sum_isSubordinator p hp0 hp1 hN hNm

end LISPowerLaw.Proofs.TaggedPRM

end
