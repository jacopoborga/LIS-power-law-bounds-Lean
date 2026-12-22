module

public import LISPowerLaw.Proofs.Subordinator.JumpMeasureSkeletonValues
public import LISPowerLaw.Proofs.Subordinator.JumpMeasureSumBound
public import LISPowerLaw.Proofs.Subordinator.SubordinatorSkeletonLaw

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open Classical
open scoped unitInterval ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

set_option linter.style.haveILetI false in
/-- The level pushforward on the union of jump intervals, with each level weighted by
inverse jump size, is exactly the path jump measure. -/
theorem pathJumpMeasure_lintegral_eq_jumpLevelUnion (x : ℝ≥0 → ℝ)
    (hx : Monotone x) (h0 : x 0 = 0)
    (hcont : ∀ s, ContinuousWithinAt x (Set.Ici s) s)
    (g : ℝ≥0 × Set.Ioi (0 : ℝ) → ℝ≥0∞) :
    ∫⁻ a in ⋃ s : {s : ℝ≥0 // 0 < s ∧ Function.leftLim x s < x s},
        Set.Ioo (Function.leftLim x s.1) (x s.1),
        g (rationalLevelJumpData (fun q => x q) a) /
          ENNReal.ofReal (((rationalLevelJumpData (fun q => x q) a).2 : ℝ)) ∂volume =
      ∫⁻ z, g z ∂pathJumpMeasure x := by
  let J := {s : ℝ≥0 // 0 < s ∧ Function.leftLim x s < x s}
  let jumpInt : J → Set ℝ := fun s => Set.Ioo (Function.leftLim x s.1) (x s.1)
  have hcount : Countable J := (countable_positive_pathJumps x hx).to_subtype
  letI : Countable J := hcount
  have hmeas : ∀ s : J, MeasurableSet (jumpInt s) := fun _ => measurableSet_Ioo
  have hdisj : Pairwise fun s r => Disjoint (jumpInt s) (jumpInt r) := by
    intro s r hsr
    have htime : s.1 ≠ r.1 := by
      intro heq
      apply hsr
      exact Subtype.ext heq
    rcases lt_or_gt_of_ne htime with hlt | hgt
    · apply Set.disjoint_left.mpr
      intro a haS haR
      have hbound : x s.1 ≤ Function.leftLim x r.1 := hx.le_leftLim hlt
      exact (not_lt_of_ge haR.1.le) (haS.2.trans_le hbound)
    · apply Set.disjoint_left.mpr
      intro a haS haR
      have hbound : x r.1 ≤ Function.leftLim x s.1 := hx.le_leftLim hgt
      exact (not_lt_of_ge haS.1.le) (haR.2.trans_le hbound)
  let F : ℝ → ℝ≥0∞ := fun a =>
    g (rationalLevelJumpData (fun q => x q) a) /
      ENNReal.ofReal (((rationalLevelJumpData (fun q => x q) a).2 : ℝ))
  change ∫⁻ a in ⋃ s : J, jumpInt s, F a ∂volume = ∫⁻ z, g z ∂pathJumpMeasure x
  rw [lintegral_iUnion hmeas hdisj]
  rw [pathJumpMeasure_lintegral]
  apply tsum_congr
  intro s
  have hjump : Function.leftLim x s.1 < x s.1 := s.2.2
  let a₀ : ℝ := (Function.leftLim x s.1 + x s.1) / 2
  have ha₀_left : Function.leftLim x s.1 < a₀ := by
    dsimp [a₀]
    linarith
  have ha₀_right : a₀ < x s.1 := by
    dsimp [a₀]
    linarith
  have hlocal := lintegral_rationalLevelJumpData_on_jump
    x hx h0 hcont s.1 s.2.1 a₀ ha₀_left ha₀_right
    (fun z => g z / ENNReal.ofReal ((z.2 : ℝ)))
  have hsize : 0 < x s.1 - Function.leftLim x s.1 := sub_pos.mpr s.2.2
  have hsize_ne : ENNReal.ofReal (x s.1 - Function.leftLim x s.1) ≠ 0 := by
    exact ENNReal.ofReal_ne_zero_iff.mpr hsize
  have hsize_top : ENNReal.ofReal (x s.1 - Function.leftLim x s.1) ≠ ∞ :=
    ENNReal.ofReal_ne_top
  have hpoint : rationalLevelJumpData (fun q => x q) a₀ =
      (s.1, ⟨x s.1 - Function.leftLim x s.1, sub_pos.mpr s.2.2⟩) :=
    rationalLevelJumpData_eq_of_crossing_jump
      x hx h0 hcont s.1 s.2.1 a₀ ha₀_left ha₀_right
  simpa [jumpInt, F, hpoint, Real.volume_Ioo,
    ENNReal.mul_div_cancel hsize_ne hsize_top] using hlocal

set_option linter.style.haveILetI false in
/-- Apart from the countable jump endpoints, the levels of positive reconstructed size are
exactly the union of the jump intervals. -/
theorem jumpLevelUnion_ae_eq_activeLevels (x : ℝ≥0 → ℝ)
    (hx : Monotone x) (h0 : x 0 = 0)
    (hcont : ∀ s, ContinuousWithinAt x (Set.Ici s) s) :
    {a : ℝ | 0 < a ∧ 0 <
        (rationalPassageRightValue (fun q => x q) a).toReal -
          (rationalPassageLeftValue (fun q => x q) a).toReal} =ᵐ[volume]
      ⋃ s : {s : ℝ≥0 // 0 < s ∧ Function.leftLim x s < x s},
        Set.Ioo (Function.leftLim x s.1) (x s.1) := by
  let J := {s : ℝ≥0 // 0 < s ∧ Function.leftLim x s < x s}
  let jumpInt : J → Set ℝ := fun s => Set.Ioo (Function.leftLim x s.1) (x s.1)
  let endpointSet : Set ℝ :=
    Set.range (fun s : J => Function.leftLim x s.1) ∪ Set.range (fun s : J => x s.1)
  have hcount : Countable J := (countable_positive_pathJumps x hx).to_subtype
  letI : Countable J := hcount
  have hendpoint_count : endpointSet.Countable := by
    exact (Set.countable_range fun s : J => Function.leftLim x s.1).union
      (Set.countable_range fun s : J => x s.1)
  have hendpoint_null : volume endpointSet = 0 := by
    apply (measure_null_iff_singleton hendpoint_count).2
    intro a ha
    simp
  have hgood : ∀ᵐ a ∂volume, a ∉ endpointSet := by
    rw [ae_iff]
    simpa using hendpoint_null
  filter_upwards [hgood] with a ha
  constructor
  · rintro ⟨ha_pos, hsize⟩
    obtain ⟨t, ht, hpassage, ⟨hjump, _hdata⟩⟩ :=
      rationalLevelJumpData_positive_is_pathJump x hx h0 hcont a ha_pos hsize
    have hrange := rationalPassageLevel_mem_jumpRange x hx h0 hcont t ht a hpassage
    have hleft_ne : a ≠ Function.leftLim x t := by
      intro heq
      apply ha
      left
      exact ⟨⟨t, ⟨ht, hjump⟩⟩, heq.symm⟩
    have hright_ne : a ≠ x t := by
      intro heq
      apply ha
      right
      exact ⟨⟨t, ⟨ht, hjump⟩⟩, heq.symm⟩
    have hleft : Function.leftLim x t < a := lt_of_le_of_ne hrange.1 hleft_ne.symm
    have hright : a < x t := lt_of_le_of_ne hrange.2 hright_ne
    exact Set.mem_iUnion.mpr ⟨⟨t, ⟨ht, hjump⟩⟩, hleft, hright⟩
  · intro haU
    rcases Set.mem_iUnion.mp haU with ⟨s, ha⟩
    have hleft_nonneg : 0 ≤ Function.leftLim x s.1 := by
      rw [← h0]
      exact hx.le_leftLim s.2.1
    have ha_pos : 0 < a := hleft_nonneg.trans_lt ha.1
    have hsize := rationalPassageValues_recoverJump
      x hx h0 hcont s.1 s.2.1 a ha.1 ha.2
    exact ⟨ha_pos, by simpa [hsize] using s.2.2⟩

set_option linter.style.haveILetI false in
/-- The inverse-size weighted level statistic is measurable as a function of the rational
skeleton. -/
theorem measurable_rationalLevelJumpMeasureIntegral
    (g : ℝ≥0 × Set.Ioi (0 : ℝ) → ℝ≥0∞) : Measurable g →
    Measurable (fun f : ℚ≥0 → ℝ =>
      ∫⁻ a : ℝ, if 0 < a ∧ 0 <
          (rationalPassageRightValue f a).toReal -
            (rationalPassageLeftValue f a).toReal then
        g (rationalLevelJumpData f a) /
          ENNReal.ofReal (((rationalLevelJumpData f a).2 : Set.Ioi (0 : ℝ)) : ℝ) else 0 ∂volume) := by
  intro hg
  have hsize : Measurable (fun p : (ℚ≥0 → ℝ) × ℝ =>
      ENNReal.ofReal (((rationalLevelJumpData p.1 p.2).2 : Set.Ioi (0 : ℝ)) : ℝ)) := by
    exact ENNReal.measurable_ofReal.comp
      (measurable_subtypeVal.comp
        (measurable_snd.comp measurable_rationalLevelJumpData_joint))
  have hpositive : MeasurableSet {p : (ℚ≥0 → ℝ) × ℝ |
      0 < p.2 ∧ 0 < (rationalPassageRightValue p.1 p.2).toReal -
        (rationalPassageLeftValue p.1 p.2).toReal} := by
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_const measurable_rationalPassageJumpSize_joint)
  have hdiv : Measurable (fun p : (ℚ≥0 → ℝ) × ℝ =>
      g (rationalLevelJumpData p.1 p.2) /
        ENNReal.ofReal (((rationalLevelJumpData p.1 p.2).2 : Set.Ioi (0 : ℝ)) : ℝ)) :=
    (hg.comp measurable_rationalLevelJumpData_joint).div hsize
  have hintegrand : Measurable (fun p : (ℚ≥0 → ℝ) × ℝ =>
      if 0 < p.2 ∧ 0 < (rationalPassageRightValue p.1 p.2).toReal -
          (rationalPassageLeftValue p.1 p.2).toReal then
        g (rationalLevelJumpData p.1 p.2) /
          ENNReal.ofReal (((rationalLevelJumpData p.1 p.2).2 : Set.Ioi (0 : ℝ)) : ℝ) else 0) :=
    Measurable.ite hpositive hdiv measurable_const
  exact Measurable.lintegral_prod_right' hintegrand

set_option linter.style.haveILetI false in
/-- For a right-continuous increasing path, the measurable skeleton statistic integrates
to the integral against its jump measure. -/
theorem pathJumpMeasure_lintegral_eq_rationalLevelIntegral (x : ℝ≥0 → ℝ)
    (hx : Monotone x) (h0 : x 0 = 0)
    (hcont : ∀ s, ContinuousWithinAt x (Set.Ici s) s)
    (g : ℝ≥0 × Set.Ioi (0 : ℝ) → ℝ≥0∞) :
    ∫⁻ a : ℝ, if 0 < a ∧ 0 <
        (rationalPassageRightValue (fun q => x q) a).toReal -
          (rationalPassageLeftValue (fun q => x q) a).toReal then
      g (rationalLevelJumpData (fun q => x q) a) /
        ENNReal.ofReal (((rationalLevelJumpData (fun q => x q) a).2 : Set.Ioi (0 : ℝ)) : ℝ) else 0 ∂volume =
      ∫⁻ z, g z ∂pathJumpMeasure x := by
  let J := {s : ℝ≥0 // 0 < s ∧ Function.leftLim x s < x s}
  have hcount : Countable J := (countable_positive_pathJumps x hx).to_subtype
  letI : Countable J := hcount
  let U : Set ℝ := ⋃ s : J, Set.Ioo (Function.leftLim x s.1) (x s.1)
  let active : Set ℝ := {a | 0 < a ∧ 0 <
    (rationalPassageRightValue (fun q => x q) a).toReal -
      (rationalPassageLeftValue (fun q => x q) a).toReal}
  let F : ℝ → ℝ≥0∞ := fun a =>
    g (rationalLevelJumpData (fun q => x q) a) /
      ENNReal.ofReal (((rationalLevelJumpData (fun q => x q) a).2 : Set.Ioi (0 : ℝ)) : ℝ)
  have hset : active =ᵐ[volume] U := by
    simpa [active, U, J] using jumpLevelUnion_ae_eq_activeLevels x hx h0 hcont
  have hU : MeasurableSet U := by
    apply MeasurableSet.iUnion
    intro s
    exact measurableSet_Ioo
  have hAE : (fun a : ℝ => if a ∈ active then F a else 0) =ᵐ[volume]
      U.indicator F := by
    filter_upwards [hset] with a ha
    simp [Set.indicator_apply, ha]
  calc
    _ = ∫⁻ a : ℝ, U.indicator F a ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [hAE] with a ha
      simpa [active] using ha
    _ = ∫⁻ a in U, F a ∂volume := by rw [← lintegral_indicator hU]
    _ = ∫⁻ z, g z ∂pathJumpMeasure x := by
      simpa [J, U, F] using
        pathJumpMeasure_lintegral_eq_jumpLevelUnion x hx h0 hcont g
end LISPowerLaw.Proofs.Subordinator

end
