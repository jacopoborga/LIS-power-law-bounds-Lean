module

public import Mathlib
public import LISPowerLaw.Frozen.D113_positiveSplitSiblingPiece
public import LISPowerLaw.Frozen.D193_IsSubordinatorWithDriftAndLevyMeasure
public import LISPowerLaw.Frozen.D194_IsNonArithmeticLevyPair
public import LISPowerLaw.Frozen.D195_NotDiscardedAbove
public import LISPowerLaw.Impl.lem2_5_asymptotics

/-! Frozen anchor `LISPowerLaw.Paper.lem2_5_asymptotics`. Do not edit: hashed in the frozen manifest. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
@[expose] public section

namespace LISPowerLaw.Paper

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Lemma 2.5, L803–816. The endpoint moment convention is P2 #5. -/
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
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LISPowerLaw.Impl.lem2_5_asymptotics P η d ν hη hnonarith hν a aStar ha haStar hext hval hderiv
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LISPowerLaw.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
