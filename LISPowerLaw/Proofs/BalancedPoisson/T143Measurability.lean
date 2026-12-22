module

public import LISPowerLaw.Proofs.CellMeasurability.BalancedCell

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem measurableSet_mem_balancedCell_of_measurable {α : Type*} [MeasurableSpace α]
    (f : α → C(I, ℝ)) (s : α → ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1)
    (u t : α → I) (k : ℕ)
    (hf : Measurable f) (hs : Measurable s) (hu : Measurable u) (ht : Measurable t) :
    MeasurableSet {x : α | t x ∈ balancedCell (f x) (s x) r (u x) k} := by
  let Q : α → C(I, ℝ) × (ℕ → Sign) × I × I := fun x => (f x, s x, u x, t x)
  have hQ : Measurable Q := hf.prodMk (hs.prodMk (hu.prodMk ht))
  have h := (LISPowerLaw.Proofs.CellMeasurability.measurableSet_mem_balancedCell r k).preimage hQ
  change MeasurableSet {x : α | t x ∈ balancedCell (f x) (s x) r (u x) k}
  exact h

end LISPowerLaw.Proofs.BalancedPoisson

end
