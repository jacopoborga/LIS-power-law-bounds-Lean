module

public import LISPowerLaw.Proofs.TaggedPRM.SelectedMap
public import LISPowerLaw.Proofs.TaggedPRM.KillingMap
public import LISPowerLaw.Proofs.TaggedPRM.MinusMap
public import LISPowerLaw.Frozen.D73_lebesgueNNReal_sigmaFinite

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- The time and size projection of the selected marked intensity is the product intensity
for the selected jumps. -/
theorem selected_marked_intensity_map_restrict (p : I)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ((lebesgueNNReal.prod
      (levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p))).restrict
        {z | (z.2.1 : ℝ) ≤ Real.log 2 ∨ z.2.2 = Sign.plus}).map
      (fun z => (z.1, z.2.1)) =
      lebesgueNNReal.prod (levyMeasureSelected ⟨p, hp0, hp1⟩) := by
  let S : Set (Set.Ioi (0 : ℝ) × Sign) :=
    {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus}
  have hS : MeasurableSet S := by
    exact (measurableSet_le (measurable_subtypeVal.comp measurable_fst) measurable_const).union
      ((measurableSet_singleton Sign.plus).preimage measurable_snd)
  have hset : {z : ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign) |
      (z.2.1 : ℝ) ≤ Real.log 2 ∨ z.2.2 = Sign.plus} = Set.univ ×ˢ S := by
    ext ⟨u, y⟩
    simp [S]
  have hprod : (lebesgueNNReal.prod
      (levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p))).restrict
        (Set.univ ×ˢ S) = lebesgueNNReal.prod
          ((levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)).restrict S) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hfirst : ((lebesgueNNReal.prod
      (levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p))).restrict
        {z | (z.2.1 : ℝ) ≤ Real.log 2 ∨ z.2.2 = Sign.plus}).map
      (fun z => (z.1, z.2.1)) =
        (lebesgueNNReal.prod
          ((levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)).restrict S)).map
            (fun z => (z.1, z.2.1)) := by
    rw [hset, hprod]
  have hsecond : (lebesgueNNReal.prod
      ((levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)).restrict S)).map
        (fun z => (z.1, z.2.1)) = lebesgueNNReal.prod
        (((levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)).restrict S).map
          Prod.fst) := by
    have hfun : (fun z : ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign) => (z.1, z.2.1)) =
        Prod.map id Prod.fst := by
      funext z
      rfl
    rw [hfun]
    simpa only [Measure.map_id] using (Measure.map_prod_map lebesgueNNReal
      ((levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)).restrict S)
      measurable_id measurable_fst).symm
  have hthird : lebesgueNNReal.prod
      (((levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)).restrict S).map
        Prod.fst) = lebesgueNNReal.prod (levyMeasureSelected ⟨p, hp0, hp1⟩) := by
    rw [map_restrict_selected p hp0 hp1]
  exact hfirst.trans (hsecond.trans hthird)

/-- The time and size projection of the killing marked intensity is the product intensity
for killing jumps. -/
theorem killing_marked_intensity_map_restrict (p : I)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ((lebesgueNNReal.prod
      (levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p))).restrict
        {z | Real.log 2 < (z.2.1 : ℝ) ∧ z.2.2 = Sign.minus}).map
      (fun z => (z.1, z.2.1)) =
      lebesgueNNReal.prod (levyMeasureKilling ⟨p, hp0, hp1⟩) := by
  let S : Set (Set.Ioi (0 : ℝ) × Sign) :=
    {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}
  have hS : MeasurableSet S := by
    exact (measurableSet_lt measurable_const
      (measurable_subtypeVal.comp measurable_fst)).inter
      ((measurableSet_singleton Sign.minus).preimage measurable_snd)
  have hset : {z : ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign) |
      Real.log 2 < (z.2.1 : ℝ) ∧ z.2.2 = Sign.minus} = Set.univ ×ˢ S := by
    ext ⟨u, y⟩
    simp [S]
  have hprod : (lebesgueNNReal.prod
      (levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p))).restrict
        (Set.univ ×ˢ S) = lebesgueNNReal.prod
          ((levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)).restrict S) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hfirst : ((lebesgueNNReal.prod
      (levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p))).restrict
        {z | Real.log 2 < (z.2.1 : ℝ) ∧ z.2.2 = Sign.minus}).map
      (fun z => (z.1, z.2.1)) =
        (lebesgueNNReal.prod
          ((levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)).restrict S)).map
            (fun z => (z.1, z.2.1)) := by
    rw [hset, hprod]
  have hsecond : (lebesgueNNReal.prod
      ((levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)).restrict S)).map
        (fun z => (z.1, z.2.1)) = lebesgueNNReal.prod
        (((levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)).restrict S).map
          Prod.fst) := by
    have hfun : (fun z : ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign) => (z.1, z.2.1)) =
        Prod.map id Prod.fst := by
      funext z
      rfl
    rw [hfun]
    simpa only [Measure.map_id] using (Measure.map_prod_map lebesgueNNReal
      ((levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)).restrict S)
      measurable_id measurable_fst).symm
  have hthird : lebesgueNNReal.prod
      (((levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)).restrict S).map
        Prod.fst) = lebesgueNNReal.prod (levyMeasureKilling ⟨p, hp0, hp1⟩) := by
    rw [map_restrict_killing p hp0 hp1]
  exact hfirst.trans (hsecond.trans hthird)

/-- The time and size projection of the minus-marked intensity is the product intensity
for all negative-mark jumps. -/
theorem minus_marked_intensity_map_restrict (p : I)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ((lebesgueNNReal.prod
      (levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p))).restrict
        {z | z.2.2 = Sign.minus}).map
      (fun z => (z.1, z.2.1)) =
      lebesgueNNReal.prod (levyMeasureMinus ⟨p, hp0, hp1⟩) := by
  let S : Set (Set.Ioi (0 : ℝ) × Sign) := {y | y.2 = Sign.minus}
  have hS : MeasurableSet S := (measurableSet_singleton Sign.minus).preimage measurable_snd
  have hset : {z : ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign) | z.2.2 = Sign.minus} =
      Set.univ ×ˢ S := by
    ext ⟨u, y⟩
    simp [S]
  have hprod : (lebesgueNNReal.prod
      (levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p))).restrict
        (Set.univ ×ˢ S) = lebesgueNNReal.prod
          ((levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)).restrict S) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hfirst : ((lebesgueNNReal.prod
      (levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p))).restrict
        {z | z.2.2 = Sign.minus}).map (fun z => (z.1, z.2.1)) =
        (lebesgueNNReal.prod
          ((levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)).restrict S)).map
            (fun z => (z.1, z.2.1)) := by
    rw [hset, hprod]
  have hsecond : (lebesgueNNReal.prod
      ((levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)).restrict S)).map
        (fun z => (z.1, z.2.1)) = lebesgueNNReal.prod
        (((levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)).restrict S).map
          Prod.fst) := by
    have hfun : (fun z : ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign) => (z.1, z.2.1)) =
        Prod.map id Prod.fst := by
      funext z
      rfl
    rw [hfun]
    simpa only [Measure.map_id] using (Measure.map_prod_map lebesgueNNReal
      ((levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)).restrict S)
      measurable_id measurable_fst).symm
  have hthird : lebesgueNNReal.prod
      (((levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)).restrict S).map
        Prod.fst) = lebesgueNNReal.prod (levyMeasureMinus ⟨p, hp0, hp1⟩) := by
    rw [map_restrict_minus p hp0 hp1]
  exact hfirst.trans (hsecond.trans hthird)

end LISPowerLaw.Proofs.TaggedPRM

end
