module

public import LISPowerLaw.Proofs.PoissonTime.Continuity
public import LISPowerLaw.Proofs.PoissonTime.Stationarity
public import LISPowerLaw.Proofs.PoissonTime.VectorIndependence
public import LISPowerLaw.Proofs.PoissonTime.VectorStationarity
public import LISPowerLaw.Proofs.PoissonTime.PredictableSteps
public import LISPowerLaw.Proofs.PoissonTime.PatternDecomposition
public import LISPowerLaw.Proofs.PoissonTime.PiSystemCompensation
public import LISPowerLaw.Proofs.PoissonTime.PredictableMeasureExtension
public import LISPowerLaw.Proofs.PoissonTime.Subordinator

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonTime

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-!
Proof plan for time-indexed Poisson random measures:
1. Establish simultaneous finiteness and right-continuous monotone paths for slab integrals.
2. Identify slab increments by shifting the time coordinate and transfer the PRM law.
3. Derive vector-valued independent increments from independence of disjoint restrictions.
4. Compute slab Laplace transforms by product integration.
5. Prove predictable compensation by Mecke for the constructed PRM and transfer by law.
-/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem hasStatIndepIncrementsM_of_isLaplacePRM {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [SigmaFinite μ] {N : Ω → Measure (ℝ≥0 × E)}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod μ))
    (hNm : AEMeasurable N P)
    (g : E → ℝ) (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y)
    (hgi : Integrable (fun y => 1 - Real.exp (-g y)) μ)
    (A : Set E) (hA : MeasurableSet A) (hAfin : μ A ≠ ⊤) :
    HasStatIndepIncrementsM (fun u ω =>
      ((∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ u}, ENNReal.ofReal (g z.2) ∂N ω).toReal,
        (N ω {z | z.1 ≤ u ∧ z.2 ∈ A}).toReal)) P := by
  constructor
  · intro s t
    exact IsLaplacePRM.hasLaw_time_slab_increment_pair
      hN hNm g hg hg0 hgi A hA hAfin s t
  · intro n s t hst hdisj
    exact IsLaplacePRM.iIndepFun_time_slab_weight_count
      hN hNm g hg hg0 hgi A hA hAfin n s t hst hdisj

theorem IsLaplacePRM.lintegral_predictable {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [SigmaFinite μ] {N : Ω → Measure (ℝ≥0 × E)}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod μ))
    (hNm : AEMeasurable N P)
    (G : (ℝ≥0 × E) × Measure (ℝ≥0 × E) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ ω, ∫⁻ z, G (z, (N ω).restrict {w | w.1 < z.1}) ∂N ω ∂P =
      ∫⁻ ω, ∫⁻ z, G (z, (N ω).restrict {w | w.1 < z.1}) ∂(lebesgueNNRealM.prod μ) ∂P := by
  exact IsLaplacePRM.lintegral_predictable_of_measure_extension hN hNm G hG

end LISPowerLaw.Proofs.PoissonTime

end
