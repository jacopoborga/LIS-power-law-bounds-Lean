module

public import LISPowerLaw.Proofs.PoissonTime.Core
public import LISPowerLaw.Proofs.Lemma25.OvershootJump

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.Lemma25
/-- The predictable compensation bound also holds when the event and count
conditions are specified up to null sets. -/
theorem measure_event_le_predictable_compensator_ae
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} [SigmaFinite μ]
    {N : Ω → Measure (ℝ≥0 × E)}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod μ))
    (hNm : AEMeasurable N P)
    (G : (ℝ≥0 × E) × Measure (ℝ≥0 × E) → ℝ≥0∞)
    (hG : Measurable G) (A : Set Ω) (hA : NullMeasurableSet A P)
    (hcount : ∀ᵐ ω ∂P, ω ∈ A →
      1 ≤ ∫⁻ z, G (z, (N ω).restrict {w | w.1 < z.1}) ∂N ω) :
    P A ≤ ∫⁻ ω, ∫⁻ z, G (z, (N ω).restrict {w | w.1 < z.1})
      ∂(lebesgueNNRealM.prod μ) ∂P := by
  calc
    P A = ∫⁻ ω, A.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
      symm
      exact lintegral_indicator_one₀ hA
    _ ≤ ∫⁻ ω, ∫⁻ z,
        G (z, (N ω).restrict {w | w.1 < z.1}) ∂N ω ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hcount] with ω hω
      by_cases ha : ω ∈ A
      · simpa [Set.indicator_of_mem ha] using hω ha
      · simp [Set.indicator_of_notMem ha]
    _ = ∫⁻ ω, ∫⁻ z, G (z, (N ω).restrict {w | w.1 < z.1})
        ∂(lebesgueNNRealM.prod μ) ∂P :=
      LISPowerLaw.Proofs.PoissonTime.IsLaplacePRM.lintegral_predictable
        hN hNm G hG

end LISPowerLaw.Proofs.Lemma25

end
