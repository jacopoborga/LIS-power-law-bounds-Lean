module

public import Mathlib
public import LISPowerLaw.Frozen.D21_IsRegularPoint
public import LISPowerLaw.Frozen.S22_measurableSet_isRegularPoint

/-! Measurability of regularity events as functions of a continuous sample path. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal

namespace LISPowerLaw.Proofs.Regularity

open LISPowerLaw

/-- Pointwise measurability of a process with continuous sample paths makes its map into `C(I, ℝ)`
measurable. -/
theorem measurable_continuous_sample {Ω : Type*} [MeasurableSpace Ω]
    {e : Ω → C(I, ℝ)} (he_meas : ∀ t : I, Measurable fun ω => e ω t) : Measurable e := by
  exact ContinuousMap.measurable_iff_eval.2 he_meas

/-- Regularity is jointly measurable in the continuous path and the time parameter. -/
theorem measurableSet_isRegularPoint_joint :
    MeasurableSet {p : C(I, ℝ) × I | IsRegularPoint p.1 p.2} := by
  have hrepr : {p : C(I, ℝ) × I | IsRegularPoint p.1 p.2} =
      ⋂ n : ℕ,
        ((⋃ t₁ : I, {p : C(I, ℝ) × I |
            (p.2 : ℝ) - 1 / ((n : ℝ) + 1) < t₁ ∧ t₁ < p.2 ∧ p.1 t₁ < p.1 p.2}) ∩
          (⋃ t₂ : I, {p : C(I, ℝ) × I |
            p.2 < t₂ ∧ (t₂ : ℝ) < (p.2 : ℝ) + 1 / ((n : ℝ) + 1) ∧
              p.1 t₂ < p.1 p.2})) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · intro h n
      exact h _ (by positivity)
    · intro h ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨⟨t₁, h₁, h₂, h₃⟩, ⟨t₂, h₄, h₅, h₆⟩⟩ := h n
      exact ⟨⟨t₁, by linarith, h₂, h₃⟩, ⟨t₂, h₄, by linarith, h₆⟩⟩
  rw [hrepr]
  have hval : Continuous fun p : C(I, ℝ) × I => (p.2 : ℝ) :=
    continuous_subtypeVal.comp continuous_snd
  have heval : Continuous fun p : C(I, ℝ) × I => p.1 p.2 := continuous_eval
  have hevalAt (t : I) : Continuous fun p : C(I, ℝ) × I => p.1 t := by
    exact continuous_eval.comp (continuous_fst.prodMk continuous_const)
  refine MeasurableSet.iInter fun n => (IsOpen.measurableSet ?_).inter
    (IsOpen.measurableSet ?_)
  · refine isOpen_iUnion fun t₁ => ?_
    exact (isOpen_lt (hval.sub continuous_const) continuous_const).inter
      ((isOpen_lt continuous_const hval).inter (isOpen_lt (hevalAt t₁) heval))
  · refine isOpen_iUnion fun t₂ => ?_
    exact (isOpen_lt hval continuous_const).inter
      ((isOpen_lt continuous_const (hval.add continuous_const)).inter
        (isOpen_lt (hevalAt t₂) heval))

/-- The volume of the nonregular times is a measurable function of the continuous path. -/
theorem measurable_volume_not_isRegularPoint :
    Measurable (fun f : C(I, ℝ) => volume {t : I | ¬ IsRegularPoint f t}) := by
  have hbad : MeasurableSet {p : C(I, ℝ) × I | ¬ IsRegularPoint p.1 p.2} :=
    measurableSet_isRegularPoint_joint.compl
  have hsec : (fun f : C(I, ℝ) => volume {t : I | ¬ IsRegularPoint f t}) =
      fun f => volume ((fun t : I => (f, t)) ⁻¹'
        {p : C(I, ℝ) × I | ¬ IsRegularPoint p.1 p.2}) := by
    funext f
    rfl
  rw [hsec]
  exact measurable_measure_prodMk_left hbad

/-- The set of continuous paths whose nonregular times have zero volume is measurable. -/
theorem measurableSet_volume_not_isRegularPoint :
    MeasurableSet {f : C(I, ℝ) | volume {t : I | ¬ IsRegularPoint f t} = 0} := by
  exact measurableSet_preimage measurable_volume_not_isRegularPoint
    (measurableSet_singleton (0 : ℝ≥0∞))

end LISPowerLaw.Proofs.Regularity

end
