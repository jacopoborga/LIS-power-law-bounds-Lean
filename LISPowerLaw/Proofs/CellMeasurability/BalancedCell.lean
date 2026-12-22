module

public import LISPowerLaw.Frozen.D107_balancedCell
public import LISPowerLaw.Proofs.CellMeasurability.BalancedHeight
public import LISPowerLaw.Proofs.CellMeasurability.TaggedCell

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.CellMeasurability

theorem measurableSet_mem_balancedCell (r : Set.Ioo (1 / 2 : ℝ) 1) (k : ℕ) :
    MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I × I |
      z.2.2.2 ∈ balancedCell z.1 z.2.1 r z.2.2.1 k} := by
  let τ : C(I, ℝ) × (ℕ → Sign) × I → EReal := fun z =>
    nthBalancedNegHeight z.1 z.2.1 r z.2.2 k
  have hτ : Measurable τ := measurable_nthBalancedNegHeight r k
  let P : C(I, ℝ) × (ℕ → Sign) × I × I → C(I, ℝ) × (ℕ → Sign) × I :=
    fun z => (z.1, z.2.1, z.2.2.1)
  have hP : Measurable P := by fun_prop
  have hτ' : Measurable (fun z : C(I, ℝ) × (ℕ → Sign) × I × I => τ (P z)) :=
    hτ.comp hP
  have hfinite : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I × I |
      τ (P z) ≠ ⊤ ∧ τ (P z) ≠ ⊥} := by
    exact (measurableSet_singleton ⊤).preimage hτ' |>.compl |>.inter
      ((measurableSet_singleton ⊥).preimage hτ' |>.compl)
  let Y : C(I, ℝ) × (ℕ → Sign) × I × I → C(I, ℝ) × I × ℝ × I :=
    fun z => (z.1, z.2.2.1, (τ (P z)).toReal, z.2.2.2)
  have hY : Measurable Y := by
    dsimp [Y]
    fun_prop
  have htag : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I × I |
      z.2.2.2 ∈ taggedCell z.1 z.2.2.1 (τ (P z)).toReal} :=
    measurableSet_mem_taggedCell.preimage hY
  have heq : {z : C(I, ℝ) × (ℕ → Sign) × I × I |
      z.2.2.2 ∈ balancedCell z.1 z.2.1 r z.2.2.1 k} =
      {z | τ (P z) ≠ ⊤ ∧ τ (P z) ≠ ⊥} ∩
        {z | z.2.2.2 ∈ taggedCell z.1 z.2.2.1 (τ (P z)).toReal} := by
    ext z
    simp [balancedCell, τ, P]
  rw [heq]
  exact hfinite.inter htag

end LISPowerLaw.Proofs.CellMeasurability

end
