module

public import LISPowerLaw.Proofs.TaggedPRM.MarkedSubordinator
public import LISPowerLaw.Proofs.TaggedPRM.TaggedRestrictions
public import LISPowerLaw.Proofs.TaggedPRM.MinusMap
public import LISPowerLaw.Proofs.TaggedPRM.TaggedIntegrability
public import LISPowerLaw.Proofs.PoissonRM.CountLaw
public import LISPowerLaw.Frozen.D69_levyMeasureSelected_sigmaFinite
public import LISPowerLaw.Frozen.D70_levyMeasureKilling_sigmaFinite

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- The selected marked restriction has the selected subordinator law. -/
theorem tagged_selected_marked_sum_isSubordinator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign))}
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hN : IsLaplacePRM N P
      (lebesgueNNReal.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p))))
    (hNm : AEMeasurable N P) :
    IsSubordinatorWithLevyMeasure
      (fun u ω => (markedJumpSum (N ω) {y |
        (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal) P
      (levyMeasureSelected ⟨p, hp0, hp1⟩) := by
  let A : Set (Set.Ioi (0 : ℝ) × Sign) :=
    {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus}
  have hA : MeasurableSet A := by
    exact (measurableSet_le
      (measurable_subtypeVal.comp measurable_fst) measurable_const).union
      ((measurableSet_singleton Sign.plus).preimage measurable_snd)
  have hMap : ((lebesgueNNReal.prod (levyMeasureTagged.prod
      (bernoulliMeasure Sign.plus Sign.minus p))).restrict {z | z.2 ∈ A}).map
        markedTimeSizeProjection = lebesgueNNReal.prod (levyMeasureSelected ⟨p, hp0, hp1⟩) := by
    change Measure.map (fun z => (z.1, z.2.1))
      ((lebesgueNNReal.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p))).restrict
          {z | (z.2.1 : ℝ) ≤ Real.log 2 ∨ z.2.2 = Sign.plus}) = _
    exact selected_marked_intensity_map_restrict p hp0 hp1
  exact IsLaplacePRM.marked_restriction_isSubordinator p hN hNm A hA
    inferInstance hMap (integrable_one_sub_exp_neg_levyMeasureSelected ⟨p, hp0, hp1⟩)

/-- The killing marked restriction has the killing subordinator law. -/
theorem tagged_killing_marked_sum_isSubordinator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign))}
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hN : IsLaplacePRM N P
      (lebesgueNNReal.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p))))
    (hNm : AEMeasurable N P) :
    IsSubordinatorWithLevyMeasure
      (fun u ω => (markedJumpSum (N ω) {y |
        Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} u).toReal) P
      (levyMeasureKilling ⟨p, hp0, hp1⟩) := by
  let A : Set (Set.Ioi (0 : ℝ) × Sign) :=
    {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}
  have hA : MeasurableSet A := by
    exact (measurableSet_lt measurable_const
      (measurable_subtypeVal.comp measurable_fst)).inter
      ((measurableSet_singleton Sign.minus).preimage measurable_snd)
  have hMap : ((lebesgueNNReal.prod (levyMeasureTagged.prod
      (bernoulliMeasure Sign.plus Sign.minus p))).restrict {z | z.2 ∈ A}).map
        markedTimeSizeProjection = lebesgueNNReal.prod (levyMeasureKilling ⟨p, hp0, hp1⟩) := by
    change Measure.map (fun z => (z.1, z.2.1))
      ((lebesgueNNReal.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p))).restrict
          {z | Real.log 2 < (z.2.1 : ℝ) ∧ z.2.2 = Sign.minus}) = _
    exact killing_marked_intensity_map_restrict p hp0 hp1
  exact IsLaplacePRM.marked_restriction_isSubordinator p hN hNm A hA
    inferInstance hMap (integrable_one_sub_exp_neg_levyMeasureKilling ⟨p, hp0, hp1⟩)

/-- The negative-sign restriction has the negative-sign subordinator law. -/
theorem tagged_minus_marked_sum_isSubordinator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign))}
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hN : IsLaplacePRM N P
      (lebesgueNNReal.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p))))
    (hNm : AEMeasurable N P) :
    IsSubordinatorWithLevyMeasure
      (fun u ω => (markedJumpSum (N ω) {y | y.2 = Sign.minus} u).toReal) P
      (levyMeasureMinus ⟨p, hp0, hp1⟩) := by
  let A : Set (Set.Ioi (0 : ℝ) × Sign) := {y | y.2 = Sign.minus}
  have hA : MeasurableSet A := (measurableSet_singleton Sign.minus).preimage measurable_snd
  have hMap : ((lebesgueNNReal.prod (levyMeasureTagged.prod
      (bernoulliMeasure Sign.plus Sign.minus p))).restrict {z | z.2 ∈ A}).map
        markedTimeSizeProjection = lebesgueNNReal.prod (levyMeasureMinus ⟨p, hp0, hp1⟩) := by
    change Measure.map (fun z => (z.1, z.2.1))
      ((lebesgueNNReal.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p))).restrict {z | z.2.2 = Sign.minus}) = _
    exact minus_marked_intensity_map_restrict p hp0 hp1
  exact IsLaplacePRM.marked_restriction_isSubordinator p hN hNm A hA
    inferInstance hMap (integrable_one_sub_exp_neg_levyMeasureMinus ⟨p, hp0, hp1⟩)

end LISPowerLaw.Proofs.TaggedPRM

end
