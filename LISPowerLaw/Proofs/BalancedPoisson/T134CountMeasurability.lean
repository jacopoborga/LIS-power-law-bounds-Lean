module

public import LISPowerLaw.Proofs.BalancedPoisson.T134GateBridge
public import LISPowerLaw.Proofs.BalancedPoisson.T134Measurability
public import LISPowerLaw.Proofs.BalancedPoisson.T134MeasurableAtTime

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

universe u

/-- At a measurable version of the T119 first passage, the tagged T120 band
count is a.e. measurable. This combines fixed-time T124 measurability with
right-continuity of the count process. -/
theorem aemeasurable_taggedBandCount_at_measurable_passage_of_gates
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (ε : ℝ)
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u})
    (h124 : GateStatements.taggedXi_markedCount_increments.{u}) :
    ∃ S : Ω → ℝ≥0∞, Measurable S ∧
      (∀ᵐ ω ∂P, S ω ≠ ⊤ ∧
        Real.log (1 / ε) ≤
          (taggedLampertiXi (e ω) (U ω) (S ω).toNNReal).toReal) ∧
      AEMeasurable (fun ω =>
        (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
          {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
            z.1 ≤ (S ω).toNNReal ∧
              -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
              (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
              z.2.2 = Sign.minus}).toReal) P ∧
      S =ᵐ[P] (fun ω => firstPassageTime
        (fun t => (taggedLampertiXi (e ω) (U ω) t).toReal)
        (Real.log (1 / ε))) := by
  obtain ⟨S, hS, hgood, hEq⟩ :=
    exists_measurable_taggedLampertiFirstPassage_with_level_of_T119
      P e U he_meas he hU
      (indepFun_excursion_U_of_excursion_sign_U P e s U hU_ind)
      h119 (Real.log (1 / ε))
  let C : ℝ≥0 → Ω → ℝ := fun t ω =>
    (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
      {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
        z.1 ≤ t ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
          (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
          z.2.2 = Sign.minus}).toReal
  have hfixed : ∀ t : ℝ≥0, AEMeasurable (fun ω => C t ω) P := by
    intro t
    have hpair := aeMeasurable_taggedBandPair_of_gates
      P p hp0 hp1 e s U he_meas he hs hes hU hU_ind r t h119 h120 h124
    have hsecond : AEMeasurable (fun ω =>
        (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
          {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
            z.1 ≤ t ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
              (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
              z.2.2 = Sign.minus}).toReal) P :=
      measurable_snd.aemeasurable.comp_aemeasurable hpair
    simpa [C] using hsecond
  have hregular : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun u => C u ω) (Set.Ici t) t := by
    have h := ae_taggedBandPair_path_regular_of_T119_T120
      P p hp0 hp1 e s U he_meas he hs hes hU hU_ind r h119 h120
    filter_upwards [h] with ω hω t
    exact hω.2.2 t
  have hSfinite : ∀ᵐ ω ∂P, S ω ≠ ⊤ := hgood.mono fun _ h => h.1
  have hC := aemeasurable_process_at_measurable_time P S hS C hfixed hSfinite hregular
  refine ⟨S, hS, hgood, ?_, hEq⟩
  simpa [C] using hC

end LISPowerLaw.Proofs.BalancedPoisson

end
