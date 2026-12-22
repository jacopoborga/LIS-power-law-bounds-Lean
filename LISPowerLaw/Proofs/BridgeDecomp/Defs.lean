module

public import Mathlib
public import LISPowerLaw.Frozen.D08_bridgePath
public import LISPowerLaw.Frozen.D09_firstArgmin
public import LISPowerLaw.Frozen.D10_vervaat
public import LISPowerLaw.Proofs.BridgeLaw.BridgeCyclicKernel
public import LISPowerLaw.Proofs.Regularity.BrownianBridge

/-! Definitions and proof plan for the Brownian-bridge structure packet.

Proof sequence: (1) use BridgeLaw's cyclic-shift covariance and Gaussian-process lemmas to identify
the fixed-shift finite-dimensional laws, extend to continuous-path laws, and integrate over an
independent uniform shift; (2) specialize to the first argmin using a.s. uniqueness and the Vervaat
identity; (3) prove the two-sided formula first on measurable cylinder sets by the bridge density
on pre-terminal sigma fields, dyadic optional stopping at the two first-passage times, and the
independent normalized bridge remainder, then extend the resulting measure identity to measurable
`G`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp

open LISPowerLaw

/-- Cyclic shift of a path at `v`. -/
noncomputable def cyclicShift (f : C(I, ℝ)) (v : I) : I → ℝ :=
  fun t => f (Set.projIcc 0 1 zero_le_one (Int.fract ((v : ℝ) + t))) - f v

/-- First time in `[0,1]` at which `f ≤ -y` (`1` if none). -/
noncomputable def fwdHit (f : C(I, ℝ)) (y : ℝ) : I := sInf {t : I | f t ≤ -y}

/-- Last time in `[0,1]` at which `f ≤ -y` (`0` if none). -/
noncomputable def bwdHit (f : C(I, ℝ)) (y : ℝ) : I := sSup {t : I | f t ≤ -y}

/-- Forward piece, stopped at `fwdHit`. -/
noncomputable def fwdPiece (f : C(I, ℝ)) (y : ℝ) : ℝ≥0 → ℝ :=
  fun s => f (Set.projIcc 0 1 zero_le_one (min (s : ℝ) (fwdHit f y)))

/-- Backward piece (time-reversed from `1`), stopped at `1 - bwdHit`. -/
noncomputable def bwdPiece (f : C(I, ℝ)) (y : ℝ) : ℝ≥0 → ℝ :=
  fun s => f (Set.projIcc 0 1 zero_le_one (max (1 - (s : ℝ)) (bwdHit f y)))

/-- Middle piece on `[fwdHit, bwdHit]`, recentred at `-y` and normalized to unit length. -/
noncomputable def midPiece (f : C(I, ℝ)) (y : ℝ) : I → ℝ :=
  fun u => (f (Set.projIcc 0 1 zero_le_one
    ((1 - (u : ℝ)) * fwdHit f y + u * bwdHit f y)) + y) /
    Real.sqrt ((bwdHit f y : ℝ) - fwdHit f y)

/-- First time a path is `≤ -y` (rational-free form; junk `0` if never). -/
noncomputable def hitBelow (w : ℝ≥0 → ℝ) (y : ℝ) : ℝ≥0 :=
  sInf {s : ℝ≥0 | w s ≤ -y}

/-- Path stopped at `hitBelow`. -/
noncomputable def stopBelow (w : ℝ≥0 → ℝ) (y : ℝ) : ℝ≥0 → ℝ :=
  fun s => w (min s (hitBelow w y))

/-- The packet's fractional-part shift agrees with BridgeLaw's cyclic point whenever the path
has matching endpoint values. -/
theorem cyclicShift_eq_cyclicPoint_eval {f : C(I, ℝ)} (hend : f 0 = f 1) (v t : I) :
    cyclicShift f v t = f (LISPowerLaw.Proofs.BridgeLaw.cyclicPoint v t) - f v := by
  dsimp [cyclicShift]
  rw [LISPowerLaw.Proofs.BridgeLaw.cyclicPoint_eval_eq_rotate hend v t]
  rfl

end LISPowerLaw.Proofs.BridgeDecomp

end
