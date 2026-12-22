module

public import LISPowerLaw.Proofs.Subordinator.JumpMeasureCore

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

set_option linter.style.haveILetI false in
/-- The sum of jump sizes up to time `t` is bounded by the path's total increase. -/
theorem pathJumpMeasure_lintegral_size_le_of_monotone (x : ℝ≥0 → ℝ)
    (hx : Monotone x) (h0 : x 0 = 0) (t : ℝ≥0) :
    ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ t},
      ENNReal.ofReal (z.2 : ℝ) ∂pathJumpMeasure x ≤ ENNReal.ofReal (x t) := by
  classical
  let J := {s : ℝ≥0 // 0 < s ∧ Function.leftLim x s < x s}
  let jumpInterval : J → Set ℝ := fun s =>
    if s.1 ≤ t then Set.Ioo (Function.leftLim x s.1) (x s.1) else ∅
  have hJcount : Countable J := (countable_positive_pathJumps x hx).to_subtype
  letI : Countable J := hJcount
  have hImeas (s : J) : MeasurableSet (jumpInterval s) := by
    by_cases hs : s.1 ≤ t <;> simp [jumpInterval, hs]
  have hIdisj : Pairwise fun s r => Disjoint (jumpInterval s) (jumpInterval r) := by
    intro s r hsr
    by_cases hs : s.1 ≤ t
    · by_cases hr : r.1 ≤ t
      · have htime : s.1 ≠ r.1 := by
          intro heq
          apply hsr
          exact Subtype.ext heq
        rcases lt_or_gt_of_ne htime with hlt | hgt
        · apply Set.disjoint_left.mpr
          intro y hyS hyR
          have hyS' : y ∈ Set.Ioo (Function.leftLim x s.1) (x s.1) := by
            simpa [jumpInterval, hs] using hyS
          have hyR' : y ∈ Set.Ioo (Function.leftLim x r.1) (x r.1) := by
            simpa [jumpInterval, hr] using hyR
          have hbound : x s.1 ≤ Function.leftLim x r.1 := hx.le_leftLim hlt
          exact (not_lt_of_ge hyR'.1.le) (hyS'.2.trans_le hbound)
        · apply Set.disjoint_left.mpr
          intro y hyS hyR
          have hyS' : y ∈ Set.Ioo (Function.leftLim x s.1) (x s.1) := by
            simpa [jumpInterval, hs] using hyS
          have hyR' : y ∈ Set.Ioo (Function.leftLim x r.1) (x r.1) := by
            simpa [jumpInterval, hr] using hyR
          have hbound : x r.1 ≤ Function.leftLim x s.1 := hx.le_leftLim hgt
          exact (not_lt_of_ge hyS'.1.le) (hyR'.2.trans_le hbound)
      · simp [jumpInterval, hs, hr]
    · simp [jumpInterval, hs]
  have hIsubset : (⋃ s, jumpInterval s) ⊆ Set.Ioo 0 (x t) := by
    intro y hyUnion
    rcases Set.mem_iUnion.mp hyUnion with ⟨s, hy⟩
    by_cases hst : s.1 ≤ t
    · have hy' : y ∈ Set.Ioo (Function.leftLim x s.1) (x s.1) := by
        simpa [jumpInterval, hst] using hy
      have hleft : 0 ≤ Function.leftLim x s.1 := by
        rw [← h0]
        exact hx.le_leftLim s.2.1
      have htop : x s.1 ≤ x t := hx hst
      exact ⟨hleft.trans_lt hy'.1, hy'.2.trans_le htop⟩
    · simp [jumpInterval, hst] at hy
  have hImeasure (s : J) :
      volume (jumpInterval s) = if s.1 ≤ t then
        ENNReal.ofReal (x s.1 - Function.leftLim x s.1) else 0 := by
    by_cases hs : s.1 ≤ t
    · simp [jumpInterval, hs, Real.volume_Ioo]
    · simp [jumpInterval, hs]
  rw [pathJumpMeasure_lintegral_size_le]
  calc
    (∑' s : J, if s.1 ≤ t then
        ENNReal.ofReal (x s.1 - Function.leftLim x s.1) else 0) =
      ∑' s : J, volume (jumpInterval s) := by
        congr 1
        funext s
        rw [hImeasure]
    _ = volume (⋃ s, jumpInterval s) := (measure_iUnion hIdisj hImeas).symm
    _ ≤ volume (Set.Ioo 0 (x t)) := measure_mono hIsubset
    _ = ENNReal.ofReal (x t) := by simp [Real.volume_Ioo]

/-- Almost every subordinator path dominates the sum of its jumps up to every time. -/
theorem IsSubordinatorLM.ae_jumpSum_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    (hX : IsSubordinatorLM X P ν) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ t}, ENNReal.ofReal (z.2 : ℝ)
        ∂pathJumpMeasure (fun u => X u ω) ≤ ENNReal.ofReal (X t ω) := by
  filter_upwards [hX.2.1] with ω hω
  intro t
  exact pathJumpMeasure_lintegral_size_le_of_monotone
    (fun u => X u ω) hω.2.1 hω.1 t

end LISPowerLaw.Proofs.Subordinator

end
