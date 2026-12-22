module

public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.Limit
public import LISPowerLaw.Proofs.ExcursionRegularity.GaussianFiniteDimensional

/-! Time reversal preserves the full Brownian bridge path law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp

/-- Reversing a Brownian bridge in time preserves its law on continuous path space. -/
theorem map_reversePath_bridgePath_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) :
    P.map (fun ω => reversePath (bridgePath W hcont ω)) =
      P.map (fun ω => bridgePath W hcont ω) := by
  let B : I → Ω → ℝ := fun t ω => bridgePath W hcont ω t
  let R : I → Ω → ℝ := fun t ω => B (reversePoint t) ω
  have hB : IsGaussianProcess B P :=
    LISPowerLaw.Proofs.BridgeLaw.isGaussianProcess_bridgePath hW hcont
  have hR : IsGaussianProcess R P := hB.comp_right reversePoint
  have hmean (t : I) : ∫ ω, R t ω ∂P = ∫ ω, B t ω ∂P := by
    simp only [R, B]
    rw [LISPowerLaw.Proofs.BridgeLaw.integral_bridgePath_eq_zero hW hcont (reversePoint t),
      LISPowerLaw.Proofs.BridgeLaw.integral_bridgePath_eq_zero hW hcont t]
  have hcov (s t : I) : cov[R s, R t; P] = cov[B s, B t; P] := by
    change cov[(fun ω => bridgePath W hcont ω (reversePoint s)),
      (fun ω => bridgePath W hcont ω (reversePoint t)); P] =
      cov[(fun ω => bridgePath W hcont ω s), (fun ω => bridgePath W hcont ω t); P]
    rw [LISPowerLaw.Proofs.BridgeLaw.covariance_bridgePath hW hcont (reversePoint s)
        (reversePoint t),
      LISPowerLaw.Proofs.BridgeLaw.covariance_bridgePath hW hcont s t]
    have hs : (reversePoint s : ℝ) = 1 - (s : ℝ) := by simp [reversePoint]
    have ht : (reversePoint t : ℝ) = 1 - (t : ℝ) := by simp [reversePoint]
    rw [hs, ht]
    rcases le_total (s : ℝ) (t : ℝ) with hst | hts
    · rw [min_eq_right (by linarith : 1 - (t : ℝ) ≤ 1 - (s : ℝ)),
        min_eq_left hst]
      ring
    · rw [min_eq_left (by linarith : 1 - (s : ℝ) ≤ 1 - (t : ℝ)),
        min_eq_right hts]
      ring
  have hfd (J : Finset I) :
      P.map (fun ω => J.restrict (fun t => R t ω)) =
        P.map (fun ω => J.restrict (fun t => B t ω)) :=
    LISPowerLaw.Proofs.ExcursionRegularity.map_restrict_eq_of_gaussianProcess_moments
      hR hB hmean hcov J
  let X : Ω → C(I, ℝ) := fun ω => reversePath (bridgePath W hcont ω)
  let Y : Ω → C(I, ℝ) := fun ω => bridgePath W hcont ω
  have hX : AEMeasurable X P := by
    have hY : AEMeasurable Y P :=
      LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath hW hcont
    exact measurable_reversePath.comp_aemeasurable hY
  have hY : AEMeasurable Y P :=
    LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath hW hcont
  apply LISPowerLaw.Proofs.LawTransfer.continuousPath_map_eq_of_finDim_map_eq X Y hX hY
  intro J
  simpa [X, Y, R, B, reversePath] using hfd J
end LISPowerLaw.Proofs.BridgeDecomp

end
