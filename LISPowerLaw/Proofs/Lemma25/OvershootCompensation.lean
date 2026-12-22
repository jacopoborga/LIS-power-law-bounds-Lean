module

public import LISPowerLaw.Proofs.Lemma25.StrictPastLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.Lemma25
/-- Increasing a strict cutoff can only decrease its Lévy tail. -/
theorem strict_mark_tail_antitone
    {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) (g : Z → ℝ)
    {s t : ℝ} (hst : s ≤ t) :
    ν {z | t < g z} ≤ ν {z | s < g z} := by
  apply measure_mono
  intro z hz
  exact lt_of_le_of_lt hst hz
end LISPowerLaw.Proofs.Lemma25

end
