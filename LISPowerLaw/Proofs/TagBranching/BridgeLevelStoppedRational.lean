module

public import LISPowerLaw.Proofs.TagBranching.StoppedRationalHit

/-! Identify X3's measurable stopped-hit proxies with the Brownian passage times. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

/-- For a positive barrier, the rational raw-path representative of a stopped Brownian hit
agrees almost surely with the actual first-passage time. -/
theorem ae_rationalStoppedHitBelow_eq_hitBelow_brownian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω)
    (y : ℝ) (hy : 0 < y) :
    (fun ω => rationalHitBelowNN (stopBelow (W · ω) y) y) =ᵐ[P]
      fun ω => hitBelow (W · ω) y := by
  filter_upwards [hB.eval_zero_ae_eq_zero] with ω hzero
  have hstart : -y < W 0 ω := by rw [hzero]; linarith
  exact rationalHitBelowNN_stopBelow_eq_hitBelow_of_start
    (hcont ω) hstart
end LISPowerLaw.Proofs.TagBranching

end
