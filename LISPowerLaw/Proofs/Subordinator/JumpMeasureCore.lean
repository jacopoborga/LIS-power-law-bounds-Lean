module

public import LISPowerLaw.Proofs.P2Mirror.Defs
public import LISPowerLaw.Proofs.Subordinator.JumpMeasureCountable

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open Classical
open scoped unitInterval ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

noncomputable def pathJumpAtom (x : ℝ≥0 → ℝ)
    (s : {s : ℝ≥0 // 0 < s ∧ Function.leftLim x s < x s}) :
    ℝ≥0 × Set.Ioi (0 : ℝ) :=
  (s.1, ⟨x s.1 - Function.leftLim x s.1, sub_pos.mpr s.2.2⟩)

/-- The jump measure of a path (the body of package-2 `jumpMeasure`, on a raw path). -/
noncomputable def pathJumpMeasure (x : ℝ≥0 → ℝ) : Measure (ℝ≥0 × Set.Ioi (0 : ℝ)) :=
  Measure.sum fun s : {s : ℝ≥0 // 0 < s ∧ Function.leftLim x s < x s} =>
    Measure.dirac (pathJumpAtom x s)

/-- Jump points are distinct because their time coordinates are distinct. -/
theorem pathJumpAtom_injective (x : ℝ≥0 → ℝ) :
    Function.Injective (pathJumpAtom x) := by
  intro s t h
  exact Subtype.ext (congrArg Prod.fst h)
/-- Evaluation of a path jump measure is the sum of its point-mass evaluations. -/
theorem pathJumpMeasure_apply (x : ℝ≥0 → ℝ) (B : Set (ℝ≥0 × Set.Ioi (0 : ℝ)))
    (hB : MeasurableSet B) :
    pathJumpMeasure x B = ∑' s : {s : ℝ≥0 // 0 < s ∧ Function.leftLim x s < x s},
      if pathJumpAtom x s ∈ B then 1 else 0 := by
  classical
  rw [pathJumpMeasure, Measure.sum_apply _ hB]
  apply tsum_congr
  intro s
  simp only [Measure.dirac_apply, Set.indicator_apply, Pi.one_apply]
/-- Integration against the path jump measure sums the integrand over its jumps. -/
theorem pathJumpMeasure_lintegral (x : ℝ≥0 → ℝ)
    (f : ℝ≥0 × Set.Ioi (0 : ℝ) → ℝ≥0∞) :
    ∫⁻ z, f z ∂pathJumpMeasure x = ∑' s : {s : ℝ≥0 //
      0 < s ∧ Function.leftLim x s < x s},
      f ((s.1 : ℝ≥0),
        (⟨x s.1 - Function.leftLim x s.1, sub_pos.mpr s.2.2⟩ : Set.Ioi (0 : ℝ))) := by
  rw [pathJumpMeasure, lintegral_sum_measure]
  congr 1
  funext s
  exact lintegral_dirac _ _

/-- The truncated size integral is the sum of jump sizes up to the truncation time. -/
theorem pathJumpMeasure_lintegral_size_le (x : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ t},
      ENNReal.ofReal (z.2 : ℝ) ∂pathJumpMeasure x =
      ∑' s : {s : ℝ≥0 // 0 < s ∧ Function.leftLim x s < x s},
        if s.1 ≤ t then ENNReal.ofReal (x s.1 - Function.leftLim x s.1) else 0 := by
  have hT : MeasurableSet {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ t} :=
    measurableSet_le measurable_fst measurable_const
  rw [← lintegral_indicator hT, pathJumpMeasure_lintegral]
  apply tsum_congr
  intro s
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

/-- A path jump measure has no mass at time zero. -/
theorem pathJumpMeasure_lintegral_size_at_zero (x : ℝ≥0 → ℝ) :
    ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ 0},
      ENNReal.ofReal (z.2 : ℝ) ∂pathJumpMeasure x = 0 := by
  rw [pathJumpMeasure_lintegral_size_le]
  rw [tsum_eq_zero_iff]
  intro s
  have hs : ¬ s.1 ≤ 0 := not_le_of_gt s.2.1
  simp [hs]
end LISPowerLaw.Proofs.Subordinator

end
