module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign
public import LISPowerLaw.Frozen.D04_permLIS
public import LISPowerLaw.Frozen.D05_inducedPerm
public import LISPowerLaw.Frozen.D06_IsPermuton
public import LISPowerLaw.Frozen.D07_IsCondIIDSample
public import LISPowerLaw.Frozen.D08_bridgePath
public import LISPowerLaw.Frozen.D09_firstArgmin
public import LISPowerLaw.Frozen.D10_vervaat
public import LISPowerLaw.Frozen.D11_IsBrownianExcursion
public import LISPowerLaw.Frozen.D12_ratInterval
public import LISPowerLaw.Frozen.D13_IsUniqueMinOn
public import LISPowerLaw.Frozen.D14_MinSign
public import LISPowerLaw.Frozen.D15_MinBetween
public import LISPowerLaw.Frozen.D16_ExcPrec
public import LISPowerLaw.Frozen.S17_ordConnected_minBetween_left
public import LISPowerLaw.Frozen.D18_excPsi
public import LISPowerLaw.Frozen.S19_measurable_excPsi_aux
public import LISPowerLaw.Frozen.D20_sepPermuton
public import LISPowerLaw.Frozen.D21_IsRegularPoint

/-! Frozen support `LISPowerLaw.measurableSet_isRegularPoint` (verbatim from the approved draft, `private` removed). -/

@[expose] public section

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

/-- Faithfulness lemma: for a continuous `f`, the set `ℛ_f` of regular points is Borel. -/
theorem measurableSet_isRegularPoint (f : C(I, ℝ)) :
    MeasurableSet {t : I | IsRegularPoint f t} := by
  have h : {t : I | IsRegularPoint f t} = ⋂ n : ℕ,
      ((⋃ t₁ : I, {t : I | (t : ℝ) - 1 / ((n : ℝ) + 1) < t₁ ∧ t₁ < t ∧ f t₁ < f t}) ∩
        (⋃ t₂ : I, {t : I | t < t₂ ∧ (t₂ : ℝ) < t + 1 / ((n : ℝ) + 1) ∧ f t₂ < f t})) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · intro h n
      exact h _ (by positivity)
    · intro h ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨⟨t₁, h1, h2, h3⟩, ⟨t₂, h4, h5, h6⟩⟩ := h n
      exact ⟨⟨t₁, by linarith, h2, h3⟩, ⟨t₂, h4, by linarith, h6⟩⟩
  rw [h]
  refine MeasurableSet.iInter fun n => (IsOpen.measurableSet ?_).inter (IsOpen.measurableSet ?_)
  · refine isOpen_iUnion fun t₁ => ?_
    exact (isOpen_lt (continuous_subtypeVal.sub continuous_const) continuous_const).inter
      ((isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_const f.continuous))
  · refine isOpen_iUnion fun t₂ => ?_
    exact (isOpen_lt continuous_id continuous_const).inter
      ((isOpen_lt continuous_const (continuous_subtypeVal.add continuous_const)).inter
        (isOpen_lt continuous_const f.continuous))


end LISPowerLaw

end
