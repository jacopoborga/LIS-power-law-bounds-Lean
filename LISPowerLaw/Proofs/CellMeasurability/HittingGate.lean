module

public import LISPowerLaw.Frozen.D77_taggedHittingTime
public import LISPowerLaw.Proofs.CellMeasurability.Trace
public import LISPowerLaw.Proofs.CellMeasurability.HittingTime
public import LISPowerLaw.Proofs.CellMeasurability.TaggedCell

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.CellMeasurability

attribute [local irreducible] LISPowerLaw.taggedHittingTime LISPowerLaw.taggedCell

theorem hittingCell_measurableSet :
    ∀ ε : Set.Ioi (0 : ℝ), ∃ A : Set ((I → ℝ) × I × I), MeasurableSet A ∧
      ∀ (f : C(I, ℝ)) (t v : I),
        (((f : I → ℝ), t, v) ∈ A ↔ v ∈ taggedCell f t (taggedHittingTime f t ε)) := by
  intro ε
  let B : Set (C(I, ℝ) × I × I) := {z |
    z.2.2 ∈ taggedCell z.1 z.2.1 (taggedHittingTime z.1 z.2.1 ε)}
  have hhit : Measurable fun z : C(I, ℝ) × I × I =>
      taggedHittingTime z.1 z.2.1 ε :=
    (measurable_taggedHittingTime ε).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  let Y : C(I, ℝ) × I × I → C(I, ℝ) × I × ℝ × I :=
    fun z => (z.1, z.2.1, taggedHittingTime z.1 z.2.1 ε, z.2.2)
  have hY : Measurable Y := by
    exact measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (hhit.prodMk (measurable_snd.comp measurable_snd)))
  have hB : MeasurableSet B := measurableSet_mem_taggedCell.preimage hY
  obtain ⟨A, hA, htrace⟩ := exists_trace_of_measurableSet (X := I × I) hB
  refine ⟨A, hA, ?_⟩
  intro f t v
  exact htrace f (t, v)

end LISPowerLaw.Proofs.CellMeasurability

end
