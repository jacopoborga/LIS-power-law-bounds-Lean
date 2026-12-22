module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign
public import LISPowerLaw.Frozen.D04_permLIS
public import LISPowerLaw.Frozen.D05_inducedPerm
public import LISPowerLaw.Frozen.D06_IsPermuton
public import LISPowerLaw.Frozen.D07_IsCondIIDSample
public import LISPowerLaw.Frozen.D08_bridgePath
public import LISPowerLaw.Frozen.D09_firstArgmin
public import LISPowerLaw.Frozen.D10_vervaat

/-! Frozen anchor `LISPowerLaw.IsBrownianExcursion`. Do not edit: hashed in the frozen manifest. -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- `e` is a normalized Brownian excursion (L253): its law, as a process indexed by `[0,1]`
(product σ-algebra on `I → ℝ`), is that of the Vervaat transform of a Brownian bridge (Vervaat,
Ann. Probab. 7 (1979)). `P` is a probability measure and both maps are required to be
a.e.-measurable, so both sides are genuine probability laws (the conjunct `IsProbabilityMeasure P`
duplicates the roots' instance binder and is kept so that the predicate is meaningful on its own);
the Brownian motion is taken with all paths continuous. -/
def IsBrownianExcursion {Ω : Type*} [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (P : Measure Ω) :
    Prop :=
  ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (W : NNReal → Ω' → ℝ)
    (hW : ∀ ω', Continuous fun t => W t ω'),
    IsProbabilityMeasure P ∧ IsProbabilityMeasure P' ∧ ProbabilityTheory.IsBrownianReal W P' ∧
    AEMeasurable (fun ω => ⇑(e ω)) P ∧
    AEMeasurable (fun ω' => vervaat (bridgePath W hW ω')) P' ∧
    P.map (fun ω => ⇑(e ω)) = P'.map (fun ω' => vervaat (bridgePath W hW ω'))

end LISPowerLaw

end
