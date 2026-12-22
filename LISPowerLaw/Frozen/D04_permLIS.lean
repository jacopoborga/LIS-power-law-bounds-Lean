module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign

/-! Frozen anchor `LISPowerLaw.permLIS`. Do not edit: hashed in the frozen manifest. -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- `LIS(π)`: the length of the longest increasing subsequence of a permutation `π` of
`{0, …, n-1}` (L286, L313): the largest `#S` such that `π` is strictly increasing on `S`. -/
def permLIS {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter fun S => ∀ i ∈ S, ∀ j ∈ S, i < j → π i < π j).sup
    Finset.card

end LISPowerLaw

end
