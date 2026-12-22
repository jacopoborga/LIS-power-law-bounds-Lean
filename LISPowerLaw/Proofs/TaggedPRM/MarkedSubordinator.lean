module

public import LISPowerLaw.Proofs.TaggedPRM.MarkedRestrictionSum
public import LISPowerLaw.Proofs.TaggedPRM.TaggedIntegrability
public import LISPowerLaw.Proofs.TaggedPRM.Subordinator

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

set_option linter.style.haveILetI false

/-- A measurable restriction of a marked Laplace PRM yields a subordinator from its projected
size sums whenever the projected intensity is a Lévy product measure. -/
theorem IsLaplacePRM.marked_restriction_isSubordinator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign))}
    {ν : Measure (Set.Ioi (0 : ℝ))}
    (p : I)
    (hN : IsLaplacePRM N P
      (lebesgueNNReal.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p))))
    (hNm : AEMeasurable N P)
    (A : Set (Set.Ioi (0 : ℝ) × Sign)) (hA : MeasurableSet A)
    (νSigma : SigmaFinite ν)
    (hMap : ((lebesgueNNReal.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p))).restrict
          {z | z.2 ∈ A}).map markedTimeSizeProjection = lebesgueNNReal.prod ν)
    (hν : Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ))) ν) :
    IsSubordinatorWithLevyMeasure
      (fun u ω => (markedJumpSum (N ω) A u).toReal) P ν := by
  letI : SigmaFinite ν := νSigma
  let B : Set (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)) := {z | z.2 ∈ A}
  have hB : MeasurableSet B := hA.preimage measurable_snd
  have hSigma : SigmaFinite
      ((lebesgueNNReal.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p))).restrict B |>.map
          markedTimeSizeProjection) := by
    rw [hMap]
    infer_instance
  haveI : SigmaFinite
      ((lebesgueNNReal.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p))).restrict B |>.map
          markedTimeSizeProjection) := hSigma
  have hNproj : IsLaplacePRM
      (fun ω => ((N ω).restrict B).map markedTimeSizeProjection)
      P (lebesgueNNReal.prod ν) := by
    simpa only [B, hMap] using
      (IsLaplacePRM.restrict_map hN B hB markedTimeSizeProjection
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hNprojMeas : AEMeasurable
      (fun ω => ((N ω).restrict B).map markedTimeSizeProjection) P :=
    IsLaplacePRM.aemeasurable_restrict_map hNm B hB markedTimeSizeProjection
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  let X : ℝ≥0 → Ω → ℝ := fun u ω =>
    (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ u},
      ENNReal.ofReal (z.2 : ℝ) ∂((N ω).restrict B).map markedTimeSizeProjection).toReal
  have hXeq : (fun u ω => (markedJumpSum (N ω) A u).toReal) = X := by
    funext u ω
    exact congrArg ENNReal.toReal
      (markedJumpSum_eq_projected_restriction (N ω) A hA u)
  have hSub := LISPowerLaw.Proofs.PoissonTime.isSubordinatorLM_of_isLaplacePRM
    (by simpa [lebesgueNNReal, P2Mirror.lebesgueNNRealM] using hNproj)
    hNprojMeas hν
  have hSub' : IsSubordinatorWithLevyMeasure X P ν := by
    exact hSub.2
  simpa only [← hXeq] using hSub'

end LISPowerLaw.Proofs.TaggedPRM

end
