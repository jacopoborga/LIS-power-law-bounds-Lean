module

public import Mathlib
public import LISPowerLaw.Proofs.ChildLaw.T175ContinuousExtension
public import LISPowerLaw.Proofs.ChildLaw.T175MeasurableLIS
public import LISPowerLaw.Proofs.ChildLaw.T175Signs
public import LISPowerLaw.Proofs.GateStatements.INT
public import LISPowerLaw.Proofs.Setup.JointExcPsiPermuton
public import LISPowerLaw.Frozen.D100_cellChild

@[expose] public section

namespace LISPowerLaw.Proofs.ChildLaw

universe u

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal
/-- Clamp an arbitrary real child coordinate into the unit interval. This makes a total
measurable extension for the real-coordinate domain used by T128. -/
noncomputable def clippedUnitCoordinate (x : ℝ) : I :=
  ⟨max 0 (min 1 x), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

theorem measurable_clippedUnitCoordinate : Measurable clippedUnitCoordinate := by
  have hreal : Measurable fun x : ℝ => max 0 (min 1 x) := by
    exact (continuous_const.max (continuous_const.min continuous_id)).measurable
  exact hreal.subtype_mk (h := fun x =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)

theorem clippedUnitCoordinate_coe_of_mem_Icc {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (clippedUnitCoordinate x : ℝ) = x := by
  change max 0 (min 1 x) = x
  rw [min_eq_right hx.2, max_eq_right hx.1]
end LISPowerLaw.Proofs.ChildLaw

end
