module

public import LISPowerLaw.Proofs.BalancedPoisson.T134CountMeasurability
public import LISPowerLaw.Proofs.BalancedPoisson.T134WindowControl

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

universe u

/-- The measurable band count at the measurable first-passage version has a
measurable natural-valued representative. T120 local finiteness on every
integer time window makes the random-time cardinal finite. -/
theorem exists_measurable_nat_taggedBandCount_at_passage_of_gates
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
      ∃ N : Ω → ℕ, Measurable N ∧
        (∀ᵐ ω ∂P, (N ω : ℝ) =
          (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
            {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
              z.1 ≤ (S ω).toNNReal ∧
                -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
                (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
                z.2.2 = Sign.minus}).toReal) ∧
        S =ᵐ[P] (fun ω => firstPassageTime
          (fun t => (taggedLampertiXi (e ω) (U ω) t).toReal)
          (Real.log (1 / ε))) := by
  obtain ⟨S, hS, hgood, hC, hSeq⟩ :=
    aemeasurable_taggedBandCount_at_measurable_passage_of_gates
      P p hp0 hp1 e s U he_meas he hs hes hU hU_ind r ε h119 h120 h124
  let C : Ω → ℝ := fun ω =>
    (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
      {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
        z.1 ≤ (S ω).toNNReal ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
          (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
          z.2.2 = Sign.minus}).toReal
  have hwindow : ∀ᵐ ω ∂P, ∀ n : ℕ,
      taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
        {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
          z.1 ≤ n ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
            (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
            z.2.2 = Sign.minus} ≠ ⊤ := by
    apply ae_all_iff.2
    intro n
    exact ae_taggedBandWindow_count_finite_of_T120
      P p hp0 hp1 e s U he_meas he hs hes hU hU_ind r n h120
  have hCnat : ∀ᵐ ω ∂P, ∃ n : ℕ, C ω = (n : ℝ) := by
    let B : Set (Set.Ioi (0 : ℝ)) := {x |
      -Real.log (r : ℝ) ≤ (x : ℝ) ∧
        (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
    let A : Set (Set.Ioi (0 : ℝ) × Sign) := B ×ˢ {Sign.minus}
    filter_upwards [hgood, hwindow] with ω hω hωn
    obtain ⟨n, hn⟩ := exists_nat_gt (S ω).toNNReal
    have hn' : (S ω).toNNReal ≤ (n : ℝ≥0) := hn.le
    have hfiniteN := hωn n
    have hfiniteS : taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
        {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
          z.1 ≤ (S ω).toNNReal ∧
            -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
            (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
            z.2.2 = Sign.minus} ≠ ⊤ := by
      apply ne_top_of_le_ne_top hfiniteN
      apply measure_mono
      intro z hz
      exact ⟨hz.1.trans hn', hz.2⟩
    have hset : {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
        z.1 ≤ (S ω).toNNReal ∧
          -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
          (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
          z.2.2 = Sign.minus} =
        Set.Iic (S ω).toNNReal ×ˢ (B ×ˢ {Sign.minus}) := by
      ext z
      simp [B, and_assoc]
    have hencardFinite :
        (taggedMarkedJumpWindowSource (e ω) (s ω) (U ω) r
          (S ω).toNNReal).encard ≠ ⊤ := by
      have hmeasure := hfiniteS
      rw [hset, taggedMarkedJumpMeasure_window_encard] at hmeasure
      exact ENat.toENNReal_ne_top.mp hmeasure
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hencardFinite
    have hreal := taggedBandCount_toReal_eq_windowSource_encard_toReal
      (e ω) (s ω) (U ω) r (S ω).toNNReal
    refine ⟨k, ?_⟩
    calc
      C ω = (((taggedMarkedJumpWindowSource (e ω) (s ω) (U ω) r
        (S ω).toNNReal).encard : ℝ≥0∞).toReal) := by
          simpa [C] using hreal
      _ = (k : ℝ) := by
        rw [← hk]
        simp
  obtain ⟨N, hN, hNC⟩ :=
    exists_measurable_nat_version_of_ae_natCast P C hC hCnat
  exact ⟨S, hS, hgood, N, hN, hNC, hSeq⟩
end LISPowerLaw.Proofs.BalancedPoisson

end
