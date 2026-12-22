module

public import LISPowerLaw.Proofs.TwoTagBranching.T155Separating
public import LISPowerLaw.Proofs.KillingEstimates.ExponentIntegrability

/-! Rational cutoffs for measurable variable-threshold survival events in T155. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TwoTagBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- A surviving threshold has a rational smaller threshold that still survives. -/
theorem taggedSurvival_iff_exists_rationalCutoff
    (f : C(I, ℝ)) (w : ℕ → Sign) (t : I) (ε : Set.Ioi (0 : ℝ)) :
    (taggedHittingTime f t ε : EReal) < taggedKillingHeight f w t ↔
      ∃ q : ℚ, ∃ hq : 0 < (q : ℝ), (q : ℝ) < ε ∧
        (taggedHittingTime f t ⟨(q : ℝ), hq⟩ : EReal) <
          taggedKillingHeight f w t := by
  constructor
  · intro hsurvive
    obtain ⟨h, hhpos, hhlen, hhkill⟩ :=
      KillingEstimates.taggedSurvival_iff_exists_height f w t ε |>.mp hsurvive
    obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hhlen
    have hlen0 : 0 ≤ taggedFragmentLength f t h := ENNReal.toReal_nonneg
    have hqpos : 0 < (q : ℝ) := lt_of_le_of_lt hlen0 hqlo
    have hhHit : taggedHittingTime f t ⟨(q : ℝ), hqpos⟩ ≤ h := by
      unfold taggedHittingTime
      exact csInf_le (taggedHittingTime_set_nonempty f t ⟨(q : ℝ), hqpos⟩).2
        ⟨hhpos, hqlo⟩
    refine ⟨q, hqpos, hqhi, ?_⟩
    exact lt_of_le_of_lt (by exact_mod_cast hhHit) hhkill
  · rintro ⟨q, hqpos, hqε, hsurvive⟩
    have htime := KillingEstimates.taggedHittingTime_antitone_epsilon f t
      ⟨(q : ℝ), hqpos⟩ ε hqε.le
    exact lt_of_le_of_lt (by exact_mod_cast htime) hsurvive

/-- T156's fixed-threshold traces give one measurable extension for a positive variable cutoff.
The trace identity is used only at continuous paths. -/
theorem exists_measurable_variable_survival_extension
    (h156 : GateStatements.survival_measurableSet) :
    ∃ A : Set (((I → ℝ) × (ℕ → Sign) × I) × ℝ), MeasurableSet A ∧
      ∀ (f : C(I, ℝ)) (w : ℕ → Sign) (t : I) (ε : Set.Ioi (0 : ℝ)),
        (((((f : I → ℝ), w, t), (ε : ℝ)) ∈ A) ↔
          (taggedHittingTime f t ε : EReal) < taggedKillingHeight f w t) := by
  classical
  let Aq : ℚ → Set ((I → ℝ) × (ℕ → Sign) × I) := fun q =>
    if hq : 0 < (q : ℝ) then (h156 ⟨(q : ℝ), hq⟩).choose else ∅
  let A : Set (((I → ℝ) × (ℕ → Sign) × I) × ℝ) :=
    {z | ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < z.2 ∧ z.1 ∈ Aq q}
  have hAq : ∀ q : ℚ, 0 < (q : ℝ) → MeasurableSet (Aq q) := by
    intro q hq
    change MeasurableSet (if h : 0 < (q : ℝ) then
      (h156 ⟨(q : ℝ), h⟩).choose else ∅)
    rw [dite_eq_left hq]
    exact (h156 ⟨(q : ℝ), hq⟩).choose_spec.1
  have hA : MeasurableSet A := by
    rw [show A = ⋃ q : ℚ, {z | 0 < (q : ℝ) ∧ (q : ℝ) < z.2 ∧ z.1 ∈ Aq q} by
      ext z
      simp [A]]
    apply MeasurableSet.iUnion
    intro q
    by_cases hq : 0 < (q : ℝ)
    · have hlt : MeasurableSet {z : (((I → ℝ) × (ℕ → Sign) × I) × ℝ) |
          (q : ℝ) < z.2} := measurableSet_lt measurable_const (measurable_snd)
      have htrace : MeasurableSet {z : (((I → ℝ) × (ℕ → Sign) × I) × ℝ) |
          z.1 ∈ Aq q} := (hAq q hq).preimage measurable_fst
      apply measurableSet_setOfPred.mpr
      have hpos : Measurable fun _ : (((I → ℝ) × (ℕ → Sign) × I) × ℝ) =>
          0 < (q : ℝ) := measurable_const
      exact hpos.and
        ((measurableSet_setOfPred.mp hlt).and (measurableSet_setOfPred.mp htrace))
    · simp [hq]
  refine ⟨A, hA, ?_⟩
  intro f w t ε
  have hiff := taggedSurvival_iff_exists_rationalCutoff f w t ε
  have htrace : ∀ (q : ℚ) (hq : 0 < (q : ℝ)),
      (((f : I → ℝ), w, t) ∈ Aq q ↔
        (taggedHittingTime f t ⟨(q : ℝ), hq⟩ : EReal) <
          taggedKillingHeight f w t) := by
    intro q hq
    change (((f : I → ℝ), w, t) ∈
      (if h : 0 < (q : ℝ) then (h156 ⟨(q : ℝ), h⟩).choose else ∅) ↔ _)
    rw [dite_eq_left hq]
    exact (h156 ⟨(q : ℝ), hq⟩).choose_spec.2 f w t
  constructor
  · intro hmem
    change ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < (ε : ℝ) ∧
      (((f : I → ℝ), w, t) ∈ Aq q) at hmem
    rcases hmem with ⟨q, hq0, hqε, hqmem⟩
    exact hiff.mpr ⟨q, hq0, hqε, (htrace q hq0).mp hqmem⟩
  · intro hsurvive
    rcases hiff.mp hsurvive with ⟨q, hq0, hqε, hqsurvive⟩
    change ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < (ε : ℝ) ∧
      (((f : I → ℝ), w, t) ∈ Aq q)
    exact ⟨q, hq0, hqε, (htrace q hq0).mpr hqsurvive⟩
end LISPowerLaw.Proofs.TwoTagBranching

end
