module

public import Mathlib

/-! Frozen anchor `LISPowerLaw.Sign`. Do not edit: hashed in the frozen manifest. -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- The sign `⊕` / `⊖` attached to a local minimum of the excursion (L253). -/
inductive Sign
  | plus
  | minus
  deriving DecidableEq, Fintype, Repr, Countable

end LISPowerLaw

end
