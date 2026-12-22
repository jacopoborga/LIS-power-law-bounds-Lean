module

public import LISPowerLaw.Proofs.BalancedPoisson.PoissonJump
public import LISPowerLaw.Proofs.GateStatements.INT
public import LISPowerLaw.Proofs.Regularity.RationalLocalMinima

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

universe u

theorem nthBalancedNegHeight_lt_top_of_gates (p : I) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (k : ℕ)
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u}) :
    ∀ᵐ ω ∂P, nthBalancedNegHeight (e ω) (s ω) r (U ω) k < ⊤ := by
  have hprm := (h120 P p hp0 hp1 e s U he_meas he hs hes hU hU_ind).2
  have hstrict := LISPowerLaw.Proofs.Regularity.ae_localMin_strict_distinct he_meas he
  have hbalanced : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, ∀ x ∈
      taggedMarkedJumpWindowSource (e ω) (s ω) (U ω) r u,
        x.1.1 ∈ balancedNegHeights (e ω) (s ω) r (U ω) := by
    filter_upwards [hstrict] with ω hreg
    intro u x hx
    obtain ⟨hminus, hlo, hhi⟩ :=
      taggedMarkedJumpWindowSource_data (e ω) (s ω) (U ω) r u x hx
    rcases x.2 with ⟨_hpositive, hbranch, hlength, hjump⟩
    rw [hminus] at hbranch
    exact taggedFragmentLength_jump_mem_balancedNegHeights (e ω) (s ω) hreg r
      (U ω) hbranch hlength hjump hlo hhi
  exact ae_nthBalancedNegHeight_lt_top_of_window_transfer P p hp1 r e s U hprm
    hbalanced k

end LISPowerLaw.Proofs.BalancedPoisson

end
