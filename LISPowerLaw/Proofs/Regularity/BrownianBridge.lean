module

public import Mathlib
public import LISPowerLaw.Frozen.D08_bridgePath
public import LISPowerLaw.Frozen.D10_vervaat
public import LISPowerLaw.Proofs.Brownian.VervaatContinuous
public import LISPowerLaw.Proofs.Regularity.PathMeasurability

/-! Endpoint and continuity facts for the Brownian bridge and its Vervaat transform. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal unitInterval

namespace LISPowerLaw.Proofs.Regularity

open LISPowerLaw

/-- A Brownian bridge has matching endpoints almost surely, since Brownian motion starts at zero. -/
theorem ae_bridgePath_endpoints_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P, bridgePath W hcont ω 0 = bridgePath W hcont ω 1 := by
  filter_upwards [hW.eval_zero_ae_eq_zero] with ω hzero
  simp [bridgePath, hzero]

/-- The Vervaat transform of a Brownian bridge has continuous paths almost surely. -/
theorem ae_continuous_vervaat_bridge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P, Continuous (vervaat (bridgePath W hcont ω)) := by
  filter_upwards [ae_bridgePath_endpoints_eq hW hcont] with ω hend
  exact LISPowerLaw.Brownian.continuous_vervaat _ hend

/-- The Brownian bridge as a continuous-map-valued random variable is a.e. measurable even when
the Brownian coordinates are only a.e. measurable. -/
theorem aemeasurable_bridgePath {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) :
    AEMeasurable (fun ω => bridgePath W hcont ω) P := by
  let X : Ω → Set.Icc (0 : ℝ) 1 → ℝ := fun ω t =>
    W (t : ℝ).toNNReal ω - (t : ℝ) * W 1 ω
  have hX (t : Set.Icc (0 : ℝ) 1) : AEMeasurable (fun ω => X ω t) P := by
    dsimp [X]
    exact (hW.aemeasurable _).sub
      (aemeasurable_const.mul (hW.aemeasurable 1))
  have hXcont (ω : Ω) : Continuous (X ω) := by
    dsimp [X]
    have hc : Continuous fun t : Set.Icc (0 : ℝ) 1 => W (t : ℝ).toNNReal ω :=
      (hcont ω).comp (continuous_real_toNNReal.comp continuous_subtypeVal)
    fun_prop
  have h := aemeasurable_continuous_path hX hXcont
  convert h using 1
  funext ω
  apply ContinuousMap.ext
  intro t
  rfl

end LISPowerLaw.Proofs.Regularity

end
