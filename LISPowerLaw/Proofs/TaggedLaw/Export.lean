module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Frozen.D91_IsSubordinatorWithLevyMeasure
public import LISPowerLaw.Proofs.P2Mirror.Defs
public import LISPowerLaw.Proofs.Lamperti.TransformExports
public import LISPowerLaw.Proofs.BridgeLaw.ExcursionBridgeMinimum
public import LISPowerLaw.Proofs.Analytic.LevyBetaIntegral
public import LISPowerLaw.Proofs.PoissonRM.All
public import LISPowerLaw.Proofs.PoissonTime.Subordinator
public import LISPowerLaw.Proofs.TagBranching.Stopping
public import LISPowerLaw.Proofs.Subordinator.KilledMarkov
public import LISPowerLaw.Proofs.Subordinator.Markov
public import LISPowerLaw.Proofs.TaggedLaw.TL1
public import LISPowerLaw.Proofs.TaggedLaw.AssemblyRegularity
public import LISPowerLaw.Proofs.TaggedLaw.AssemblyMarkov
public import LISPowerLaw.Proofs.TaggedLaw.TL3
public import LISPowerLaw.Proofs.TaggedLaw.TL4b
public import LISPowerLaw.Proofs.TaggedLaw.TL5
public import LISPowerLaw.Proofs.TaggedLaw.AssemblySubordinator

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- **Proposition 2.3**: the tagged Lamperti process is a subordinator with the stated Lévy
measure and recovers the tagged fragment through the Lamperti time change. -/
theorem prop2_3_law_tagged
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P) :
    (∀ᵐ ω ∂P, ∀ u : ℝ≥0, taggedLampertiXi (e ω) (U ω) u ≠ ⊤) ∧
    IsSubordinatorWithLevyMeasure (fun u ω => (taggedLampertiXi (e ω) (U ω) u).toReal) P
      levyMeasureTagged ∧
    ∀ᵐ ω ∂P, ∀ h : ℝ, ∀ hh : 0 ≤ h, h < e ω (U ω) →
      lampertiTimeChange (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal) ⟨h, hh⟩ ≠ ⊤ ∧
      taggedFragmentLength (e ω) (U ω) h =
        Real.exp (-(taggedLampertiXi (e ω) (U ω)
          (lampertiTimeChange (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
            ⟨h, hh⟩).toNNReal).toReal) := by
  refine ⟨ae_taggedLampertiXi_finite_all P e U he_meas he hU hU_ind, ?_⟩
  refine ⟨taggedLampertiXi_isSubordinatorWithLevyMeasure
    P e U he_meas he hU hU_ind, ?_⟩
  exact ae_taggedLampertiXi_timeChange_reconstruction P e U he_meas he hU hU_ind

end LISPowerLaw.Proofs.TaggedLaw

end
