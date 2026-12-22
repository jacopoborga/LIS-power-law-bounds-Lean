module

public import Mathlib
public import LISPowerLaw.Proofs.GateStatements.W2
public import LISPowerLaw.Proofs.CellMeasurability.HittingTime
public import LISPowerLaw.Proofs.CellMeasurability.KillingHeight
public import LISPowerLaw.Proofs.CellMeasurability.Lengths
public import LISPowerLaw.Proofs.KillingEstimates.KillingIntegrandMeasurability
public import LISPowerLaw.Proofs.Regularity.Measurability

/-! A.e. measurability of the tagged first-moment integrand from the CMS path maps. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.KillingEstimates

universe u

attribute [local irreducible] LISPowerLaw.taggedHittingTime
  LISPowerLaw.taggedKillingHeight LISPowerLaw.taggedFragmentLength

/-- The random tagged hitting height is a.e. measurable. -/
theorem aemeasurable_taggedHittingTime_of_inputs
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hU : HasLaw U (volume : Measure I) P) (ε : Set.Ioi (0 : ℝ)) :
    AEMeasurable (fun ω => taggedHittingTime (e ω) (U ω) ε) P := by
  have heC : Measurable e := ContinuousMap.measurable_iff_eval.2 he_meas
  let H : C(I, ℝ) × I → ℝ := fun z => taggedHittingTime z.1 z.2 ε
  have hH : Measurable H := CellMeasurability.measurable_taggedHittingTime ε
  exact hH.comp_aemeasurable (heC.aemeasurable.prodMk hU.1)

/-- The fragment length at the random tagged hitting height is a.e. measurable. -/
theorem aemeasurable_taggedFragmentLength_at_taggedHittingTime
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (e : Ω → C(I, ℝ)) (U : Ω → I) (ε : Set.Ioi (0 : ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hU : HasLaw U (volume : Measure I) P) :
    AEMeasurable (fun ω => taggedFragmentLength (e ω) (U ω)
      (taggedHittingTime (e ω) (U ω) ε)) P := by
  have heC : Measurable e := ContinuousMap.measurable_iff_eval.2 he_meas
  have hH := aemeasurable_taggedHittingTime_of_inputs P e U he_meas hU ε
  have hinputs : AEMeasurable (fun ω =>
      (e ω, U ω, taggedHittingTime (e ω) (U ω) ε)) P :=
    heC.aemeasurable.prodMk (hU.1.prodMk hH)
  let F : C(I, ℝ) × I × ℝ → ℝ := fun z => taggedFragmentLength z.1 z.2.1 z.2.2
  have hF : Measurable F := CellMeasurability.measurable_taggedFragmentLength
  exact hF.comp_aemeasurable hinputs

/-- The random tagged killing height is a.e. measurable. -/
theorem aemeasurable_taggedKillingHeight_of_inputs
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (p : I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw U (volume : Measure I) P) :
    AEMeasurable (fun ω => taggedKillingHeight (e ω) (s ω) (U ω)) P := by
  have heC : Measurable e := ContinuousMap.measurable_iff_eval.2 he_meas
  have hinputs : AEMeasurable (fun ω => (e ω, (s ω, U ω))) P :=
    heC.aemeasurable.prodMk (hs.1.prodMk hU.1)
  let K : C(I, ℝ) × (ℕ → Sign) × I → EReal :=
    fun z => taggedKillingHeight z.1 z.2.1 z.2.2
  have hK : Measurable K := CellMeasurability.measurable_taggedKillingHeight
  exact hK.comp_aemeasurable hinputs

/-- Combining the tagged path measurability lemmas gives a.e. measurability of the
killed first-moment integrand. -/
theorem aemeasurable_tagged_first_moment_integrand
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (p : I) (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw U (volume : Measure I) P)
    (ε : Set.Ioi (0 : ℝ)) (ζ : ℝ) (hζ : 0 ≤ ζ) :
    AEMeasurable (fun ω => if (taggedHittingTime (e ω) (U ω) ε : EReal) <
      taggedKillingHeight (e ω) (s ω) (U ω) then
        taggedFragmentLength (e ω) (U ω)
          (taggedHittingTime (e ω) (U ω) ε) ^ ζ else 0) P := by
  exact aemeasurable_killed_rpow_of_components P
    (fun ω => taggedHittingTime (e ω) (U ω) ε)
    (fun ω => taggedKillingHeight (e ω) (s ω) (U ω))
    (fun ω => taggedFragmentLength (e ω) (U ω)
      (taggedHittingTime (e ω) (U ω) ε))
    (aemeasurable_taggedHittingTime_of_inputs P e U he_meas hU ε)
    (aemeasurable_taggedKillingHeight_of_inputs P e s U p he_meas hs hU)
    (aemeasurable_taggedFragmentLength_at_taggedHittingTime P e U ε he_meas hU)
    ζ hζ

end LISPowerLaw.Proofs.KillingEstimates

end
