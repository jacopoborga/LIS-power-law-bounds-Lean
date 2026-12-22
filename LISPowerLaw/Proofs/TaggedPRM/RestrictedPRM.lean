module

public import LISPowerLaw.Proofs.PoissonRM.CountLaw

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- Restriction followed by a measurable map preserves the Laplace PRM property, with the
intensity transformed by the same restriction and map. -/
theorem IsLaplacePRM.restrict_map
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {N : Ω → Measure α} {μ : Measure α}
    [SigmaFinite μ]
    (hN : IsLaplacePRM N P μ) (B : Set α) (hB : MeasurableSet B)
    (f : α → β) (hf : Measurable f)
    [SigmaFinite ((μ.restrict B).map f)] :
    IsLaplacePRM (fun ω => (N ω).restrict B |>.map f) P ((μ.restrict B).map f) := by
  exact LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.map
    (LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.restrict hN hB) hf

/-- Almost everywhere measurability is preserved by restriction and measurable projection. -/
theorem IsLaplacePRM.aemeasurable_restrict_map
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {N : Ω → Measure α}
    (hNm : AEMeasurable N P) (B : Set α) (hB : MeasurableSet B)
    (f : α → β) (hf : Measurable f) :
    AEMeasurable (fun ω => (N ω).restrict B |>.map f) P := by
  exact (Measure.measurable_map f hf).comp_aemeasurable
    (LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.aemeasurable_restrict hNm hB)

end LISPowerLaw.Proofs.TaggedPRM

end
