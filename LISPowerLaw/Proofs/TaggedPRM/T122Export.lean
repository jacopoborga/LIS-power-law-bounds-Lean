module

public import LISPowerLaw.Proofs.TaggedPRM.T122PathwiseAndIndependence
public import LISPowerLaw.Proofs.TaggedPRM.FirstTimeCountLaw
public import LISPowerLaw.Proofs.TaggedPRM.FirstTimeSurvivalBridge

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror LISPowerLaw.Proofs.TaggedJumps
open scoped unitInterval ENNReal NNReal

/-- T122: the tagged killing height is represented by its first killing time, whose law is
exponential with the stated rate and independent of the selected marked size-sum path. -/
theorem taggedKilling_firstTime
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P) :
    (∀ᵐ ω ∂P, ∀ h : ℝ, ∀ hh : 0 ≤ h, h < e ω (U ω) →
      ((h : EReal) < taggedKillingHeight (e ω) (s ω) (U ω) ↔
        lampertiTimeChange (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal) ⟨h, hh⟩ <
          markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
            {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus})) ∧
    (∀ t : ℝ≥0, P {ω | (t : ℝ≥0∞) < markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
        {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}} =
      ENNReal.ofReal (Real.exp (-(2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)) * t))) ∧
    IndepFun
      (fun ω => markedFirstTime (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
        {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus})
      (fun ω u => (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
        {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal) P := by
  let K : Set (Set.Ioi (0 : ℝ) × Sign) :=
    {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}
  have hN := taggedMarkedJumpMeasure_isPoissonRandomMeasure
    P p e s U he_meas he hs hes hU hU_ind
  have hsmall : ∀ t : ℝ≥0, Tendsto (fun n : ℕ => P {ω |
      taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
        {z | t < z.1 ∧ z.1 ≤ t + ((n + 1 : ℝ≥0)⁻¹) ∧ z.2 ∈ K} ≠ 0}) atTop (𝓝 0) := by
    intro t
    exact taggedKilling_shrinking_slab_counts_tendsto_zero P p hp0 hp1
      (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) hN t
  have hsurvival : ∀ t : ℝ≥0,
      P {ω | (t : ℝ≥0∞) < markedFirstTime
        (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) K} =
        ENNReal.ofReal (Real.exp (-(2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)) * t)) := by
    intro t
    have hzero := taggedKilling_count_zero_probability P p hp0 hp1
      (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) hN t
    exact markedFirstTime_survival_eq_zeroCount_of_shrinking_counts
      (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) K t (hsmall t) hzero
  exact ⟨taggedKilling_firstTime_pathwise P e s U he_meas he hU hU_ind,
    hsurvival,
    taggedKilling_firstTime_independent P p e s U he_meas he hs hes hU hU_ind⟩

end LISPowerLaw.Proofs.TaggedPRM

end
