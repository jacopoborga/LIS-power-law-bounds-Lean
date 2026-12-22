module

public import Mathlib
public import LISPowerLaw.Frozen.D63_taggedFragmentLength
public import LISPowerLaw.Proofs.CellMeasurability.TaggedCell

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.CellMeasurability

theorem measurable_taggedFragmentLength :
    Measurable fun z : C(I, ℝ) × I × ℝ => taggedFragmentLength z.1 z.2.1 z.2.2 := by
  let reassoc : (C(I, ℝ) × I × ℝ) × I → C(I, ℝ) × I × ℝ × I :=
    fun p => (p.1.1, (p.1.2.1, (p.1.2.2, p.2)))
  have hreassoc : Measurable reassoc := by fun_prop
  let E : Set ((C(I, ℝ) × I × ℝ) × I) :=
    reassoc ⁻¹' {z : C(I, ℝ) × I × ℝ × I |
      z.2.2.2 ∈ taggedCell z.1 z.2.1 z.2.2.1}
  have hE : MeasurableSet E := by
    exact measurableSet_mem_taggedCell.preimage hreassoc
  have hvol : Measurable fun z : C(I, ℝ) × I × ℝ =>
      volume {v : I | v ∈ taggedCell z.1 z.2.1 z.2.2} := by
    change Measurable fun z => volume ((fun v : I => (z, v)) ⁻¹' E)
    exact measurable_measure_prodMk_left hE
  change Measurable fun z : C(I, ℝ) × I × ℝ =>
    (volume (taggedCell z.1 z.2.1 z.2.2)).toReal
  exact ENNReal.measurable_toReal.comp hvol

end LISPowerLaw.Proofs.CellMeasurability

end
