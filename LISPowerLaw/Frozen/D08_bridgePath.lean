module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign
public import LISPowerLaw.Frozen.D04_permLIS
public import LISPowerLaw.Frozen.D05_inducedPerm
public import LISPowerLaw.Frozen.D06_IsPermuton
public import LISPowerLaw.Frozen.D07_IsCondIIDSample

/-! Frozen anchor `LISPowerLaw.bridgePath`. Do not edit: hashed in the frozen manifest. -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- The Brownian bridge path `b(t) = W_t - t W_1`, `t ∈ [0,1]`, built from a process `W` whose
paths are all continuous. -/
def bridgePath {Ω : Type*} (W : NNReal → Ω → ℝ) (hW : ∀ ω, Continuous fun t => W t ω) (ω : Ω) :
    C(I, ℝ) :=
  ⟨fun t => W (t : ℝ).toNNReal ω - (t : ℝ) * W 1 ω, by
    have h : Continuous fun t : I => W (t : ℝ).toNNReal ω :=
      (hW ω).comp (continuous_real_toNNReal.comp continuous_subtypeVal)
    fun_prop⟩

end LISPowerLaw

end
