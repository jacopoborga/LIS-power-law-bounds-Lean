module

public import LISPowerLaw.Proofs.Lamperti.ClockBasics

@[expose] public section

namespace LISPowerLaw.Proofs.Lamperti

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {F : ℝ → ℝ} {H : ℝ}

/-- The Lamperti clock is finite, continuous, and strictly increasing before
extinction, and is infinite after extinction. -/
theorem clockOf_strictMonoOn (hF : IsLampertiPath F H) :
    (∀ h (hh : 0 ≤ h), h < H → clockOf F ⟨h, hh⟩ ≠ ⊤) ∧
    StrictMonoOn (fun h : ℝ => (clockOf F ⟨max h 0, le_max_right h 0⟩).toReal) (Set.Ico 0 H) ∧
    ContinuousOn (fun h : ℝ => (clockOf F ⟨max h 0, le_max_right h 0⟩).toReal) (Set.Ico 0 H) ∧
    ∀ h (hh : 0 ≤ h), H < h → clockOf F ⟨h, hh⟩ = ⊤ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h hh hH
    exact clockOf_ne_top_of_lt hF hh hH
  · exact clockOf_toReal_strictMonoOn hF
  · exact clockOf_continuousOn_Ico hF
  · intro h hh hH
    exact clockOf_eq_top_of_gt hF hh hH

end LISPowerLaw.Proofs.Lamperti

end
