module

public import Mathlib.Probability.BrownianMotion.Basic
public import LISPowerLaw.Frozen.D08_bridgePath

/-! A Brownian bridge obtained by subtracting the terminal linear interpolation is a Gaussian
process. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal unitInterval

namespace LISPowerLaw.Proofs.BridgeLaw

open LISPowerLaw

/-- The bridge path of a Brownian motion is a Gaussian process on the unit interval. -/
theorem isGaussianProcess_bridgePath {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) :
    IsGaussianProcess (fun t : I => fun ω => bridgePath W hcont ω t) P := by
  let hpre := hW.toIsPreBrownianReal
  apply hpre.isGaussianProcess.of_isGaussianProcess
  intro t
  let s : ℝ≥0 := (t : ℝ).toNNReal
  let times : Finset ℝ≥0 := {s, 1}
  refine ⟨times, {
    toFun := fun z => z ⟨s, by simp [times]⟩ - (t : ℝ) * z ⟨1, by simp [times]⟩
    map_add' := by
      intro z w
      simp only [Pi.add_apply]
      ring
    map_smul' := by
      intro a z
      simp
      ring }, ?_⟩
  intro ω
  simp [bridgePath, times, s]

end LISPowerLaw.Proofs.BridgeLaw

end
