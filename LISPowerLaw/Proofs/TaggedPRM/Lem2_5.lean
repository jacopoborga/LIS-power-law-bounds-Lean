module

public import LISPowerLaw.Proofs.Lemma25.Export
public import LISPowerLaw.Frozen.D91_IsSubordinatorWithLevyMeasure

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- T127: the packet-2 gate wrapper of the checked first-passage bounds. -/
theorem lem2_5_asymptotics_subordinator
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorWithLevyMeasure η P ν)
    (hν : ν ≠ 0)
    (a aStar : ℝ) (ha : 0 ≤ a) (haStar : 0 < aStar)
    (hext : Integrable (fun x : Set.Ioi (0 : ℝ) => Real.exp (aStar * x) - 1) ν)
    (hval : ∫ x, (1 - Real.exp (aStar * (x : ℝ))) ∂ν = -a)
    (hderiv : Integrable (fun x : Set.Ioi (0 : ℝ) => (x : ℝ) * Real.exp (aStar * x)) ν) :
    (∀ b : ℝ, 0 ≤ b → ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 < x →
      c * Real.exp (-(aStar + b) * x) ≤
        ∫ ω, Real.exp (-a * (firstPassageTime (fun u => η u ω) x).toReal -
          b * η (firstPassageTime (fun u => η u ω) x).toNNReal ω) ∂P) ∧
    ∀ b : ℝ, -aStar < b → ∀ x : ℝ, 0 < x →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-a * (firstPassageTime (fun u => η u ω) x).toReal -
          b * η (firstPassageTime (fun u => η u ω) x).toNNReal ω)) ∂P ≤
        ENNReal.ofReal (Real.exp (-(aStar + b) * x)) := by
  exact LISPowerLaw.Proofs.Lemma25.lem2_5_unfolded P η ν hη hν a aStar ha haStar hext hval hderiv

end LISPowerLaw.Proofs.TaggedPRM

end
