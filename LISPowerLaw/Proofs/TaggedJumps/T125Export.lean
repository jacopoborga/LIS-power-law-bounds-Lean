module

public import LISPowerLaw.Proofs.TaggedJumps.T124Export
public import LISPowerLaw.Proofs.PoissonRM.ExponentialFormula
public import LISPowerLaw.Proofs.PoissonRM.CountLaw
public import LISPowerLaw.Proofs.PoissonTime.Slab

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedJumps

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

set_option linter.style.haveILetI false in
/-- Exponential formula for the marked jumps on a bounded time slab. -/
theorem taggedMarkedJumps_exponential_formula
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (_hp0 : 0 < (p : ℝ)) (_hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (f : Set.Ioi (0 : ℝ) × Sign → ℝ) (hf : Measurable f)
    (hf_int : Integrable (fun y => Real.exp (f y) - 1)
      (levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)))
    (u : ℝ≥0) :
    (∀ᵐ ω ∂P, Integrable (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign => f z.2)
      ((taggedMarkedJumpMeasure (e ω) (s ω) (U ω)).restrict {z | z.1 ≤ u})) ∧
    Integrable (fun ω => Real.exp (∫ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign | z.1 ≤ u}, f z.2
      ∂taggedMarkedJumpMeasure (e ω) (s ω) (U ω))) P ∧
    ∫ ω, Real.exp (∫ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign | z.1 ≤ u}, f z.2
      ∂taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) ∂P =
      Real.exp ((u : ℝ) * ∫ y, (Real.exp (f y) - 1)
        ∂levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)) := by
  let μ : Measure (Set.Ioi (0 : ℝ) × Sign) :=
    levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)
  let N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign) := fun ω =>
    taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
  let B : Set (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign) := Set.Iic u ×ˢ Set.univ
  have hB : MeasurableSet B := measurableSet_Iic.prod MeasurableSet.univ
  have hB_eq : B = {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign | z.1 ≤ u} := by
    ext z
    simp [B]
  have hN := taggedMarkedJumpMeasure_isPoissonRandomMeasure
    P p e s U he_meas he hs hes hU hU_ind
  change IsLaplacePRM N P (lebesgueNNRealM.prod μ) at hN
  have hN' := LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.restrict hN hB
  have htime : Integrable ((Set.Iic u).indicator (fun _ : ℝ≥0 => (1 : ℝ)))
      lebesgueNNRealM := by
    rw [integrable_indicator_iff measurableSet_Iic]
    exact integrableOn_const
      (by rw [LISPowerLaw.Proofs.PoissonTime.lebesgueNNRealM_Iic]; simp) (by finiteness)
  haveI : IsFiniteMeasure (lebesgueNNRealM.restrict (Set.Iic u)) :=
    ⟨by
      rw [MeasureTheory.Measure.restrict_apply_univ (Set.Iic u),
        LISPowerLaw.Proofs.PoissonTime.lebesgueNNRealM_Iic]
      simp⟩
  have hftime : Integrable (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign =>
      (Real.exp (f z.2) - 1)) ((lebesgueNNRealM.prod μ).restrict B) := by
    change Integrable (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign =>
      Real.exp (f z.2) - 1)
      ((lebesgueNNRealM.prod μ).restrict (Set.Iic u ×ˢ Set.univ))
    rw [← Measure.restrict_prod_eq_prod_univ]
    exact hf_int.comp_snd (lebesgueNNRealM.restrict (Set.Iic u))
  have hform := LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.exponential_formula
    hN' (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign => f z.2) (hf.comp measurable_snd) hftime
  have hdef : ∫ z in B, Real.exp (f z.2) - 1 ∂(lebesgueNNRealM.prod μ) =
      (u : ℝ) * ∫ y, Real.exp (f y) - 1 ∂μ := by
    let timeWeight : ℝ≥0 → ℝ := (Set.Iic u).indicator (fun _ => (1 : ℝ))
    have hprod : Integrable (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign =>
        timeWeight z.1 * (Real.exp (f z.2) - 1)) (lebesgueNNRealM.prod μ) :=
      htime.mul_prod hf_int
    calc
      ∫ z in B, Real.exp (f z.2) - 1 ∂(lebesgueNNRealM.prod μ) =
          ∫ z, timeWeight z.1 * (Real.exp (f z.2) - 1)
            ∂(lebesgueNNRealM.prod μ) := by
        rw [← integral_indicator hB]
        apply integral_congr_ae
        filter_upwards [] with z
        by_cases hz : z.1 ≤ u <;> simp [timeWeight, B, hz]
      _ = (∫ t, timeWeight t ∂lebesgueNNRealM) *
          ∫ y, Real.exp (f y) - 1 ∂μ :=
            integral_prod_mul timeWeight (fun y : Set.Ioi (0 : ℝ) × Sign =>
              Real.exp (f y) - 1)
      _ = (u : ℝ) * ∫ y, Real.exp (f y) - 1 ∂μ := by
        have htimeVal : ∫ t, timeWeight t ∂lebesgueNNRealM = (u : ℝ) := by
          simp [timeWeight, Measure.real_def,
            LISPowerLaw.Proofs.PoissonTime.lebesgueNNRealM_Iic]
        rw [htimeVal]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hform.1] with ω hω
    simpa [N, B, hB_eq] using hω
  · simpa [N, B, hB_eq] using hform.2.1
  · calc
      ∫ ω, Real.exp (∫ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign | z.1 ≤ u},
        f z.2 ∂taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) ∂P =
          ∫ ω, Real.exp (∫ z in B, f z.2 ∂N ω) ∂P := by
        simp [N, hB_eq]
      _ = Real.exp (∫ z in B, Real.exp (f z.2) - 1 ∂(lebesgueNNRealM.prod μ)) := by
        simpa [N] using hform.2.2
      _ = Real.exp ((u : ℝ) * ∫ y, Real.exp (f y) - 1 ∂μ) := by rw [hdef]

end LISPowerLaw.Proofs.TaggedJumps

end
