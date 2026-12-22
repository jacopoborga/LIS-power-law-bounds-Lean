module

public import LISPowerLaw.Frozen.D108_discardRuleOf
public import LISPowerLaw.Proofs.CellMeasurability.SplitCell

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.CellMeasurability

theorem measurableSet_mem_discardRuleOf (n : ℕ) (S : Set (Fin n)) :
    MeasurableSet {z : C(I, ℝ) × (Fin n → I) × I × I |
      z.2.2.2 ∈ discardRuleOf z.1 (z.2.1 '' S) z.2.2.1} := by
  classical
  let core : C(I, ℝ) × (Fin n → I) × I × I → Prop := fun z =>
    z.2.2.2 ∈ splitCellCore z.1 z.2.2.1
  have hcore : MeasurableSet {z | core z} := by
    exact measurableSet_mem_splitCellCore.preimage
      (measurable_fst.prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  let choose : C(I, ℝ) × (Fin n → I) × I × I → Prop := fun z =>
    ∃ i ∈ S, z.2.1 i ∈ splitCellCore z.1 z.2.2.1 ∧ z.2.1 i < z.2.2.1
  have hchoose : MeasurableSet {z | choose z} := by
    rw [show {z | choose z} = ⋃ i : Fin n,
      {z : C(I, ℝ) × (Fin n → I) × I × I |
        i ∈ S ∧ z.2.1 i ∈ splitCellCore z.1 z.2.2.1 ∧ z.2.1 i < z.2.2.1} by
        ext z
        simp [choose, Set.mem_iUnion]]
    refine MeasurableSet.iUnion fun i => ?_
    have hmem : MeasurableSet {z : C(I, ℝ) × (Fin n → I) × I × I |
          z.2.1 i ∈ splitCellCore z.1 z.2.2.1} :=
        measurableSet_mem_splitCellCore.preimage (by
          let F : C(I, ℝ) × (Fin n → I) × I × I → C(I, ℝ) × I × I :=
            fun z => (z.1, z.2.2.1, z.2.1 i)
          have hF : Measurable F := by
            exact measurable_fst.prodMk
              ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
                ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))
          exact hF)
    have hlt : MeasurableSet {z : C(I, ℝ) × (Fin n → I) × I × I |
        z.2.1 i < z.2.2.1} := by
      have hm : Measurable fun z : C(I, ℝ) × (Fin n → I) × I × I => z.2.2.1 :=
        measurable_fst.comp (measurable_snd.comp measurable_snd)
      have hi : Measurable fun z : C(I, ℝ) × (Fin n → I) × I × I => z.2.1 i :=
        (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
      exact measurableSet_lt hi hm
    have hI : MeasurableSet {z : C(I, ℝ) × (Fin n → I) × I × I | i ∈ S} := by
      by_cases hiS : i ∈ S <;> simp [hiS]
    exact hI.inter (hmem.inter hlt)
  have hmLess : MeasurableSet {z : C(I, ℝ) × (Fin n → I) × I × I |
      z.2.2.2 < z.2.2.1} := by
    have hx : Measurable fun z : C(I, ℝ) × (Fin n → I) × I × I => z.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    have hm : Measurable fun z : C(I, ℝ) × (Fin n → I) × I × I => z.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    exact measurableSet_lt hx hm
  have hmGreater : MeasurableSet {z : C(I, ℝ) × (Fin n → I) × I × I |
      z.2.2.1 < z.2.2.2} := by
    have hx : Measurable fun z : C(I, ℝ) × (Fin n → I) × I × I => z.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    have hm : Measurable fun z : C(I, ℝ) × (Fin n → I) × I × I => z.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    exact measurableSet_lt hm hx
  have heq : {z : C(I, ℝ) × (Fin n → I) × I × I |
      z.2.2.2 ∈ discardRuleOf z.1 (z.2.1 '' S) z.2.2.1} =
      ({z | choose z} ∩ {z | core z} ∩ {z | z.2.2.1 < z.2.2.2}) ∪
      ({z | ¬ choose z} ∩ {z | core z} ∩ {z | z.2.2.2 < z.2.2.1}) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
    have hsc : splitCellCore z.1 z.2.2.1 =
        interior (⋂ l ∈ Set.Iio (z.1 z.2.2.1), taggedCell z.1 z.2.2.1 l) := by
      simp [splitCellCore, Set.iInter_subtype]
    have hchoose' : choose z ↔
        ((z.2.1 '' S) ∩
          (interior (⋂ l ∈ Set.Iio (z.1 z.2.2.1), taggedCell z.1 z.2.2.1 l) ∩
            Set.Iio z.2.2.1)).Nonempty := by
      rw [← hsc]
      simp [choose, Set.Nonempty]
    simp only [discardRuleOf]
    rw [← hsc] at hchoose' ⊢
    rw [← hchoose']
    by_cases hc : choose z <;> simp [hc, core]
  rw [heq]
  exact (hchoose.inter hcore |>.inter hmGreater).union
    (hchoose.compl.inter hcore |>.inter hmLess)

end LISPowerLaw.Proofs.CellMeasurability

end
