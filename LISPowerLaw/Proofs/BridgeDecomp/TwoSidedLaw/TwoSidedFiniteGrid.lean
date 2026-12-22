module

public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.TwoSidedAssembly
public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.Limit

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp
/-- A Brownian endpoint bridge density is a.e. measurable, even when the sample space is not
assumed complete. -/
theorem aemeasurable_endpointBridgeDensity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (s : ℝ≥0) (a : ℝ) :
    AEMeasurable (fun ω => ENNReal.ofReal
      ((1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((a - W s ω) ^ 2) / (2 * (1 - (s : ℝ))) + a ^ 2 / 2))) P := by
  have hWs := hW.toIsPreBrownianReal.aemeasurable s
  fun_prop
/-- The deterministic preterminal path of a Brownian motion is a.e. measurable as a
continuous-path-valued random variable. -/
theorem aemeasurable_preterminalBrownianPath
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω)
    (s : ℝ≥0) (hs1 : s < 1) :
    AEMeasurable (preterminalBrownianPath hcont s
      (le_of_lt (by exact_mod_cast hs1))) P := by
  apply LISPowerLaw.Proofs.Regularity.aemeasurable_continuous_path
  intro u
  have hu : AEMeasurable (fun ω => W (preterminalTimeNN s u) ω) P :=
    hW.toIsPreBrownianReal.aemeasurable (preterminalTimeNN s u)
  simpa [preterminalBrownianPath] using hu
end LISPowerLaw.Proofs.BridgeDecomp

end
