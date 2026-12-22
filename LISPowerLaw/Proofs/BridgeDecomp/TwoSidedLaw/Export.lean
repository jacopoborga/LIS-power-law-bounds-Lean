module

public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.TwoSidedAssembly
public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.PositiveGapLimit
public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.IndependentBridgePaths
public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.FiniteGridCoordinates
public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.HalfLine

/-! First prove the joint law of the time, prefix and reversed remainder on dyadic
first-hit cells. Localize away from the terminal time, pass to bounded continuous
tests, then remove the cutoff and identify the measures. Apply this law twice,
rescaling the reversed piece to the original clock. Finally transfer the product
law to the three given processes, using almost sure passage on the half-line. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem lintegral_bridge_twoSided (W : Fin 3 → ℝ≥0 → Ω → ℝ)
    (hW : ∀ i ω, Continuous fun t => W i t ω) (hB : ∀ i, IsBrownianReal (W i) P)
    (hind : iIndepFun (fun i ω t => W i t ω) P) (y : ℝ) (hy : 0 < y)
    (G : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (I → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ ω, (if fwdHit (bridgePath (W 0) (hW 0) ω) y < bwdHit (bridgePath (W 0) (hW 0) ω) y then
        G (fwdPiece (bridgePath (W 0) (hW 0) ω) y, bwdPiece (bridgePath (W 0) (hW 0) ω) y,
          midPiece (bridgePath (W 0) (hW 0) ω) y) else 0) ∂P =
      ∫⁻ ω, (if ((hitBelow (fun t => W 1 t ω) y + hitBelow (fun t => W 2 t ω) y : ℝ≥0) : ℝ) < 1 then
          ENNReal.ofReal ((1 - ((hitBelow (fun t => W 1 t ω) y +
            hitBelow (fun t => W 2 t ω) y : ℝ≥0) : ℝ)) ^ (-(1 / 2 : ℝ))) *
          G (stopBelow (fun t => W 1 t ω) y, stopBelow (fun t => W 2 t ω) y,
            ⇑(bridgePath (W 0) (hW 0) ω)) else 0) ∂P := by
  exact (lintegral_map' (measurable_twoSided_test y G hG).aemeasurable
    (Regularity.aemeasurable_bridgePath (hB 0) (hW 0))).symm.trans
      ((HitSplit.canonical (hB 0) (hW 0) y hy G hG).trans
        (HitSplit.transfer W hW hB hind y hy G hG))

end LISPowerLaw.Proofs.BridgeDecomp

end
