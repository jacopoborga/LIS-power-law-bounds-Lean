module

public import LISPowerLaw.Proofs.Lemma25.OvershootCompensation

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.Lemma25

/-- An antitone tail on a set is bounded by its value at a common lower
threshold, multiplied by the mass of that set. -/
theorem lintegral_antitone_tail_on_set_le
    (U : Measure ℝ) (tail : ℝ → ℝ≥0∞) (c : ℝ → ℝ) (A : Set ℝ) (y : ℝ)
    (htail : Antitone tail) (hA : MeasurableSet A)
    (hc : ∀ w ∈ A, y ≤ c w) :
    ∫⁻ w in A, tail (c w) ∂U ≤ U A * tail y := by
  rw [← lintegral_indicator hA]
  calc
    ∫⁻ w, A.indicator (fun w => tail (c w)) w ∂U ≤
        ∫⁻ w, A.indicator (fun _ => tail y) w ∂U := by
      apply lintegral_mono
      intro w
      by_cases hw : w ∈ A
      · simp only [Set.indicator_of_mem hw]
        exact htail (hc w hw)
      · simp [hw]
    _ = U A * tail y := by
      rw [lintegral_indicator hA]
      simp [lintegral_const, mul_comm]
/-- The last-block estimate with a uniform unit-block potential bound. -/
theorem lintegral_last_unit_block_tail_le_of_mass
    {Z : Type*} [MeasurableSpace Z]
    (U : Measure ℝ) (ν : Measure Z) (g : Z → ℝ) (x y : ℝ) (C : ℝ≥0∞)
    (hU : U (Set.Icc (x - 1) x) ≤ C) :
    ∫⁻ w in Set.Icc (x - 1) x,
      ν {z | x + y - w < g z} ∂U ≤
      C * ν {z | y < g z} := by
  let tail : ℝ → ℝ≥0∞ := fun r => ν {z | r < g z}
  have hanti : Antitone tail := by
    intro s t hst
    exact strict_mark_tail_antitone ν g hst
  have hblock := lintegral_antitone_tail_on_set_le U tail
    (fun w => x + y - w) (Set.Icc (x - 1) x) y hanti
    measurableSet_Icc (by
      intro w hw
      linarith [hw.2])
  calc
    _ ≤ U (Set.Icc (x - 1) x) * tail y := by
      simpa [tail] using hblock
    _ ≤ C * tail y := mul_le_mul_left hU (tail y)

end LISPowerLaw.Proofs.Lemma25

end
