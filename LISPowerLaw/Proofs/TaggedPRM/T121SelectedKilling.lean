module

public import LISPowerLaw.Proofs.TaggedJumps.T120MarkedPRM
public import LISPowerLaw.Proofs.TaggedPRM.MarkedMeasurable
public import LISPowerLaw.Proofs.TaggedPRM.SelectedKillingSubordinators
public import LISPowerLaw.Proofs.TaggedPRM.SelectedKillingIndependence

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror LISPowerLaw.Proofs.TaggedJumps
open scoped unitInterval ENNReal NNReal

/-- T121: the selected and killing marked sums are independent subordinators with the specified
Lévy measures. -/
theorem taggedXi_selected_killing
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
        {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal) P
      (levyMeasureSelected ⟨p, hp0, hp1⟩) ∧
    IsSubordinatorWithLevyMeasure
      (fun u ω => (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
        {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} u).toReal) P
      (levyMeasureKilling ⟨p, hp0, hp1⟩) ∧
    IndepFun
      (fun ω u => (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
        {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal)
      (fun ω u => (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
        {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} u).toReal) P := by
  have hN := taggedMarkedJumpMeasure_isPoissonRandomMeasure
    P p e s U he_meas he hs hes hU hU_ind
  have hNm := taggedMarkedJumpMeasure_aemeasurable
    P p e s U he_meas he hs hU
  exact ⟨tagged_selected_marked_sum_isSubordinator p hp0 hp1 hN hNm,
    tagged_killing_marked_sum_isSubordinator p hp0 hp1 hN hNm,
    tagged_selected_killing_sums_independent p hN hNm⟩

end LISPowerLaw.Proofs.TaggedPRM

end
