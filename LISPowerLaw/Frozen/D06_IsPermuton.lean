module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign
public import LISPowerLaw.Frozen.D04_permLIS
public import LISPowerLaw.Frozen.D05_inducedPerm

/-! Frozen anchor `LISPowerLaw.IsPermuton`. Do not edit: hashed in the frozen manifest. -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- A permuton (L247): a Borel probability measure on `[0,1]²` with uniform marginals. -/
def IsPermuton (μ : Measure (I × I)) : Prop :=
  IsProbabilityMeasure μ ∧ μ.map Prod.fst = volume ∧ μ.map Prod.snd = volume

end LISPowerLaw

end
