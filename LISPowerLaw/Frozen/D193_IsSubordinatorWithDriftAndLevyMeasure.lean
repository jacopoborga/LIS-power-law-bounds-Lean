module

public import Mathlib
public import LISPowerLaw.Frozen.D113_positiveSplitSiblingPiece

/-! Frozen anchor `LISPowerLaw.IsSubordinatorWithDriftAndLevyMeasure`. Do not edit: hashed in the frozen manifest. -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Unkilled subordinator with drift and Lévy measure (Bertoin, *Lévy Processes*,
III.1, pp. 71–73, equations (1)–(3), and Kyprianou, 2nd ed., p. 2, Def. 1.1). -/
def IsSubordinatorWithDriftAndLevyMeasure {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (d : ℝ≥0) (ν : Measure (Set.Ioi (0 : ℝ))) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ᵐ ω ∂P, X 0 ω = 0 ∧ Monotone (fun t => X t ω) ∧
      ∀ t, ContinuousWithinAt (fun s => X s ω) (Set.Ici t) t) ∧
    HasStatIndepIncrements X P ∧
    ∀ t : ℝ≥0, ∀ q : ℝ, 0 ≤ q →
      Integrable (fun ω => Real.exp (-q * X t ω)) P ∧
        Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-q * (x : ℝ))) ν ∧
        ∫ ω, Real.exp (-q * X t ω) ∂P =
          Real.exp (-(t : ℝ) * ((d : ℝ) * q + ∫ x, 1 - Real.exp (-q * (x : ℝ)) ∂ν))

-- SANITY: zero drift gives exactly D91, including the increment and integrability clauses.

end LISPowerLaw

end
