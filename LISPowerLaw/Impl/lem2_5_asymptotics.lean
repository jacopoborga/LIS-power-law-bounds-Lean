module

public import Mathlib
public import LISPowerLaw.Frozen.D113_positiveSplitSiblingPiece
public import LISPowerLaw.Frozen.D193_IsSubordinatorWithDriftAndLevyMeasure
public import LISPowerLaw.Frozen.D194_IsNonArithmeticLevyPair
public import LISPowerLaw.Frozen.D195_NotDiscardedAbove
public import LISPowerLaw.Proofs.Paper.Lemma25Exact.Export

/-! Provider of `LISPowerLaw.Paper.lem2_5_asymptotics` (frozen in `LISPowerLaw/Frozen/T196_lem2_5_asymptotics.lean`). This module must never import the
frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Provider: the statement is proved in landed code as `LISPowerLaw.Proofs.Paper.Lemma25Exact.lem2_5_asymptotics`. -/
theorem lem2_5_asymptotics
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (d : ℝ≥0) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorWithDriftAndLevyMeasure η P d ν)
    (hnonarith : IsNonArithmeticLevyPair d ν) (hν : ν ≠ 0)
    (a aStar : ℝ) (ha : 0 ≤ a) (haStar : 0 < aStar)
    (hext : Integrable (fun x : Set.Ioi (0 : ℝ) => Real.exp (aStar * x) - 1) ν)
    (hval : (d : ℝ) * (-aStar) + (∫ x, 1 - Real.exp (aStar * (x : ℝ)) ∂ν) = -a)
    (hderiv : Integrable (fun x : Set.Ioi (0 : ℝ) => (x : ℝ) * Real.exp (aStar * x)) ν) :
    let weight := fun (b x : ℝ) (ω : Ω) =>
      let S := firstPassageTime (fun u => η u ω) x
      Real.exp (-a * S.toReal - b * η S.toNNReal ω)
    (∀ b : ℝ, 0 ≤ b → ∃ c : ℝ, c ∈ Set.Ioo (0 : ℝ) 1 ∧
      Asymptotics.IsEquivalent atTop (fun x => ∫ ω, weight b x ω ∂P)
        (fun x => c * Real.exp (-(aStar + b) * x))) ∧
    ∀ b : ℝ, -aStar < b → ∀ x : ℝ, 0 < x →
      Integrable (weight b x) P ∧
        (∫ ω, weight b x ω ∂P) ≤ Real.exp (-(aStar + b) * x) :=

  by apply LISPowerLaw.Proofs.Paper.Lemma25Exact.lem2_5_asymptotics <;> assumption

end LISPowerLaw.Impl

end
