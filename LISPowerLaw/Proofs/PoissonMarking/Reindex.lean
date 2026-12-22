module

public import LISPowerLaw.Proofs.PoissonMarking.LaplaceCore

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonMarking

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem isLaplacePRM_mark {α β M : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace M] {μ : Measure α} [SigmaFinite μ] (κ : Measure M) [IsProbabilityMeasure κ]
    (Y : Ω → β) (hY : Measurable Y) (s : Ω → ℕ → M)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => κ) P) (hYs : IndepFun Y s P)
    (J : β → Set ℕ) (hJ : ∀ j, MeasurableSet {b | j ∈ J b})
    (x : ℕ → β → α) (hx : ∀ j, Measurable (x j))
    (h0 : IsLaplacePRM (fun ω => Measure.sum fun j : J (Y ω) => Measure.dirac (x j (Y ω))) P μ) :
    IsLaplacePRM (fun ω => Measure.sum fun j : J (Y ω) => Measure.dirac (x j (Y ω), s ω j)) P
      (μ.prod κ) := by
  exact isLaplacePRM_mark_core κ Y hY s hs hYs J hJ x hx h0

end LISPowerLaw.Proofs.PoissonMarking
