module

public import LISPowerLaw.Proofs.PoissonRM.ExponentialFormulaSigned

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {N : Ω → Measure α} {P : Measure Ω} {μ : Measure α} [SigmaFinite μ]

theorem IsLaplacePRM.exponential_formula (hN : IsLaplacePRM N P μ)
    (f : α → ℝ) (hf : Measurable f)
    (hf_int : Integrable (fun x => Real.exp (f x) - 1) μ) :
    (∀ᵐ ω ∂P, Integrable f (N ω)) ∧
    Integrable (fun ω => Real.exp (∫ x, f x ∂N ω)) P ∧
    ∫ ω, Real.exp (∫ x, f x ∂N ω) ∂P =
      Real.exp (∫ x, Real.exp (f x) - 1 ∂μ) := by
  exact IsLaplacePRM.exponential_formula_signed hN hf hf_int

end LISPowerLaw.Proofs.PoissonRM

end
