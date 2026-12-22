module

public import LISPowerLaw.Proofs.BalancedPoisson.T134CutoffCount
public import LISPowerLaw.Proofs.BalancedPoisson.T134GateBridge

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

universe u

/-- A small balanced cell forces the marked band count at the Lamperti
first-passage time to be at most its height rank. -/
theorem ae_small_balancedCell_implies_firstPassage_bandCount_le
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (m : ℕ) (hm : 0 < m)
    (ε : ℝ) (hε1 : ε < 1)
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h132 : GateStatements.nthBalancedNegHeight_lt_top.{u}) :
    ∀ᵐ ω ∂P,
      (volume (balancedCell (e ω) (s ω) r (U ω) m)).toReal < ε →
        firstPassageTime
            (fun t => (taggedLampertiXi (e ω) (U ω) t).toReal)
            (Real.log (1 / ε)) ≠ ⊤ ∧
        (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
          {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
            z.1 ≤ (firstPassageTime
              (fun t => (taggedLampertiXi (e ω) (U ω) t).toReal)
              (Real.log (1 / ε))).toNNReal ∧
              -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
              (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
              z.2.2 = Sign.minus}).toReal ≤ (m : ℝ) := by
  have hsource := ae_balancedCell_small_imp_firstPassage_count_le_of_T119_T132
    p hp0 hp1 P e s U he_meas he hs hes hU hU_ind r m hm ε hε1 h119 h132
  filter_upwards [hsource] with ω hω hsmall
  let u := (firstPassageTime
    (fun t => (taggedLampertiXi (e ω) (U ω) t).toReal)
    (Real.log (1 / ε))).toNNReal
  have hfinite : firstPassageTime
      (fun t => (taggedLampertiXi (e ω) (U ω) t).toReal)
      (Real.log (1 / ε)) ≠ ⊤ := hω hsmall |>.1
  have hcard : (taggedMarkedJumpWindowSource (e ω) (s ω) (U ω) r u).encard ≤
      (m : ℕ∞) := by
    simpa [u] using (hω hsmall).2
  have hcast :
      ((taggedMarkedJumpWindowSource (e ω) (s ω) (U ω) r u).encard : ℝ≥0∞) ≤
        (m : ℝ≥0∞) := ENat.toENNReal_mono hcard
  have hreal :
      (((taggedMarkedJumpWindowSource (e ω) (s ω) (U ω) r u).encard :
        ℝ≥0∞).toReal) ≤ (m : ℝ) := by
    calc
      _ ≤ ((m : ℝ≥0∞).toReal) := ENNReal.toReal_mono (by simp) hcast
      _ = (m : ℝ) := by simp
  refine ⟨hfinite, ?_⟩
  calc
    _ = (((taggedMarkedJumpWindowSource (e ω) (s ω) (U ω) r u).encard :
        ℝ≥0∞).toReal) := by
      simpa [u] using taggedBandCount_toReal_eq_windowSource_encard_toReal
        (e ω) (s ω) (U ω) r u
    _ ≤ (m : ℝ) := hreal
end LISPowerLaw.Proofs.BalancedPoisson

end
