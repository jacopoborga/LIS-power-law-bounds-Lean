module

public import LISPowerLaw.Proofs.Lamperti.TransformExports
public import LISPowerLaw.Proofs.Lamperti.Jump

@[expose] public section

namespace LISPowerLaw.Proofs.Lamperti

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {F : ℝ → ℝ} {H : ℝ}

/-- The Lamperti transform starts at zero, is monotone and right-continuous,
and is finite exactly before the clock crosses extinction. -/
theorem xiOf_path (hF : IsLampertiPath F H) :
    xiOf F 0 = 0 ∧ Monotone (xiOf F) ∧
    (∀ u, ContinuousWithinAt (xiOf F) (Set.Ici u) u) ∧
    ∀ u : ℝ≥0, (xiOf F u ≠ ⊤ ↔
      ∃ h, ∃ hh : 0 ≤ h, h < H ∧
        (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩) := by
  refine ⟨xiOf_zero hF, xiOf_mono hF, ?_, ?_⟩
  · intro u
    exact xiOf_continuousWithinAt hF u
  · intro u
    exact xiOf_ne_top_iff hF u

end LISPowerLaw.Proofs.Lamperti

end
