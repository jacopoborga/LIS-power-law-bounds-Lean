module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign
public import LISPowerLaw.Frozen.D04_permLIS

/-! Frozen anchor `LISPowerLaw.inducedPerm`. Do not edit: hashed in the frozen manifest. -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- The permutation induced by `n` points `z i ∈ [0,1]²` (L306–307): `σ(i) = j` if the point with
`i`-th lowest `x`-coordinate has `j`-th lowest `y`-coordinate (indices from 0). Ties (a null event
in every use) are broken by sample index. -/
noncomputable def inducedPerm {n : ℕ} (z : Fin n → I × I) : Equiv.Perm (Fin n) :=
  (Tuple.sort fun i => (z i).1).trans (Tuple.sort fun i => (z i).2).symm

end LISPowerLaw

end
