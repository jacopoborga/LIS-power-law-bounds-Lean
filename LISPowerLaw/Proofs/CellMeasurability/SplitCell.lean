module

public import Mathlib
public import LISPowerLaw.Frozen.D80_splitCell
public import LISPowerLaw.Frozen.S76_taggedFragmentLength_antitone
public import LISPowerLaw.Proofs.CellMeasurability.TaggedCell

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.CellMeasurability

private noncomputable def ratPoint (q : ℚ) : I :=
  ⟨max 0 (min 1 (q : ℝ)),
    ⟨le_max_left _ _, max_le_iff.mpr ⟨by norm_num, min_le_left _ _⟩⟩⟩

private theorem ratPoint_eq (q : ℚ) (hq0 : 0 ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1) :
    (ratPoint q : ℝ) = q := by
  simp [ratPoint, max_eq_right hq0, min_eq_right hq1]

noncomputable def splitCellCore (f : C(I, ℝ)) (m : I) : Set I :=
  interior (⋂ l : Set.Iio (f m), taggedCell f m l)

theorem splitCell_eq_core {f : C(I, ℝ)} {m : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x) :
    splitCell f m hm = splitCellCore f m := by
  simp [splitCell, splitCellCore]

private def ratWindowCondition (p q : ℚ) (z : C(I, ℝ) × I × I) : Prop :=
  0 < (p : ℝ) ∧ (q : ℝ) < 1 ∧ (p : ℝ) < (z.2.2 : ℝ) ∧
    (z.2.2 : ℝ) < (q : ℝ) ∧
    ∀ x r : ℚ,
      (0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 ∧ (p : ℝ) < x ∧ x < (q : ℝ) ∧
        (r : ℝ) < z.1 z.2.1) → ratPoint x ∈ taggedCell z.1 z.2.1 r

private theorem ratWindowCondition_measurable (p q : ℚ) :
    MeasurableSet {z : C(I, ℝ) × I × I | ratWindowCondition p q z} := by
  let eval : C(I, ℝ) × I × I → ℝ := fun z => z.1 z.2.1
  have heval : Measurable eval :=
    continuous_eval.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hwindow : MeasurableSet {z : C(I, ℝ) × I × I |
      (p : ℝ) < (z.2.2 : ℝ) ∧ (z.2.2 : ℝ) < (q : ℝ)} :=
    (measurableSet_lt measurable_const (measurable_subtypeVal.comp (measurable_snd.comp measurable_snd))).inter
      (measurableSet_lt (measurable_subtypeVal.comp (measurable_snd.comp measurable_snd)) measurable_const)
  have hlevels : MeasurableSet {z : C(I, ℝ) × I × I | ∀ x r : ℚ,
      (0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 ∧ (p : ℝ) < x ∧ x < (q : ℝ) ∧
        (r : ℝ) < eval z) → ratPoint x ∈ taggedCell z.1 z.2.1 r} := by
    rw [show {z : C(I, ℝ) × I × I | ∀ x r : ℚ,
        (0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 ∧ (p : ℝ) < x ∧ x < (q : ℝ) ∧
          (r : ℝ) < eval z) → ratPoint x ∈ taggedCell z.1 z.2.1 r} =
      ⋂ x : ℚ, ⋂ r : ℚ, {z : C(I, ℝ) × I × I |
        (0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 ∧ (p : ℝ) < x ∧ x < (q : ℝ) ∧
          (r : ℝ) < eval z) → ratPoint x ∈ taggedCell z.1 z.2.1 r} by
        ext z
        simp [Set.mem_iInter]]
    refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun r => ?_
    let cond : C(I, ℝ) × I × I → Prop := fun z =>
      0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 ∧ (p : ℝ) < x ∧ x < (q : ℝ) ∧ (r : ℝ) < eval z
    have hcond : MeasurableSet {z : C(I, ℝ) × I × I | cond z} := by
      have he : MeasurableSet {z : C(I, ℝ) × I × I | (r : ℝ) < eval z} :=
        measurableSet_lt measurable_const heval
      by_cases hx0 : 0 ≤ (x : ℝ) <;> by_cases hx1 : (x : ℝ) ≤ 1 <;>
        by_cases hpx : (p : ℝ) < x <;> by_cases hxq : x < (q : ℝ)
      all_goals simp [cond, hx0, hx1, hpx, hxq, he]
    have hmem : MeasurableSet {z : C(I, ℝ) × I × I | ratPoint x ∈ taggedCell z.1 z.2.1 r} := by
      exact measurableSet_mem_taggedCell.preimage
        (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
          (measurable_const.prodMk measurable_const)))
    have heq : {z : C(I, ℝ) × I × I |
        (0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 ∧ (p : ℝ) < x ∧ x < (q : ℝ) ∧
          (r : ℝ) < eval z) → ratPoint x ∈ taggedCell z.1 z.2.1 r} =
        {z | ¬ cond z} ∪ {z | ratPoint x ∈ taggedCell z.1 z.2.1 r} := by
      ext z
      change (cond z → ratPoint x ∈ taggedCell z.1 z.2.1 r) ↔
        (¬ cond z ∨ ratPoint x ∈ taggedCell z.1 z.2.1 r)
      tauto
    rw [heq]
    exact hcond.compl.union hmem
  by_cases hp : 0 < (p : ℝ)
  · by_cases hq : (q : ℝ) < 1
    · have heq : {z : C(I, ℝ) × I × I | ratWindowCondition p q z} =
          {z | (p : ℝ) < (z.2.2 : ℝ) ∧ (z.2.2 : ℝ) < (q : ℝ)} ∩
            {z | ∀ x r : ℚ,
              (0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 ∧ (p : ℝ) < x ∧ x < (q : ℝ) ∧
                (r : ℝ) < eval z) → ratPoint x ∈ taggedCell z.1 z.2.1 r} := by
          ext z
          simp [ratWindowCondition, eval, hp, hq, and_assoc]
      rw [heq]
      exact hwindow.inter hlevels
    · simp [ratWindowCondition, hq]
  · simp [ratWindowCondition, hp]

private theorem mem_splitCellCore_iff_ratWindow (f : C(I, ℝ)) (m t : I) :
    t ∈ splitCellCore f m ↔ ∃ p q : ℚ, ratWindowCondition p q (f, m, t) := by
  classical
  rw [splitCellCore, mem_interior_iff_mem_nhds]
  constructor
  · intro ht
    have hA : (⋂ l : Set.Iio (f m), taggedCell f m l) ∈ 𝓝 t := ht
    have htmem : t ∈ ⋂ l : Set.Iio (f m), taggedCell f m l := mem_of_mem_nhds hA
    have hr : ∃ r : ℚ, (r : ℝ) < f m := exists_rat_lt (f m)
    obtain ⟨r, hr⟩ := hr
    have htcell : t ∈ taggedCell f m r := Set.mem_iInter.mp htmem ⟨r, hr⟩
    have htF : t ∈ excursionFragment f r := connectedComponentIn_subset _ _ htcell
    have ht0I : (0 : I) < t := by exact_mod_cast htF.1.1
    have ht1I : t < (1 : I) := by exact_mod_cast htF.1.2
    have ht01 : (0 : ℝ) < (t : ℝ) ∧ (t : ℝ) < 1 := ⟨by exact_mod_cast ht0I, by exact_mod_cast ht1I⟩
    obtain ⟨a, b, htab, hab⟩ :=
      (mem_nhds_iff_exists_Ioo_subset' ⟨0, ht0I⟩ ⟨1, ht1I⟩).mp hA
    obtain ⟨p, hapt, hpt⟩ := exists_rat_btwn (show max (a : ℝ) 0 < (t : ℝ) by
      have : (a : ℝ) < (t : ℝ) := htab.1
      exact max_lt_iff.mpr ⟨this, ht01.1⟩)
    obtain ⟨q, htq, hqb⟩ := exists_rat_btwn (show (t : ℝ) < min (b : ℝ) 1 by
      have : (t : ℝ) < (b : ℝ) := htab.2
      exact lt_min_iff.mpr ⟨this, ht01.2⟩)
    refine ⟨p, q, ?_, ?_, hpt, htq, ?_⟩
    · exact lt_of_le_of_lt (le_max_right _ _) hapt
    · exact lt_of_lt_of_le hqb (min_le_right _ _)
    · intro x r hx
      have hxreal : (ratPoint x : ℝ) ∈ Set.Ioo (a : ℝ) (b : ℝ) := by
        rw [Set.mem_Ioo]
        constructor
        · rw [ratPoint_eq x hx.1 hx.2.1]
          exact lt_of_le_of_lt (le_max_left _ _) (lt_trans hapt hx.2.2.1)
        · rw [ratPoint_eq x hx.1 hx.2.1]
          exact lt_of_lt_of_le (lt_trans hx.2.2.2.1 hqb) (min_le_left _ _)
      have hxI : ratPoint x ∈ Set.Ioo a b := by exact_mod_cast hxreal
      have hxA : ratPoint x ∈ ⋂ l : Set.Iio (f m), taggedCell f m l := hab hxI
      have hxr : (r : ℝ) < f m := hx.2.2.2.2
      exact Set.mem_iInter.mp hxA ⟨r, hxr⟩
  · rintro ⟨p, q, hp, hq, hpt, htq, hmem⟩
    let pI : I := ratPoint p
    let qI : I := ratPoint q
    have hp1 : (p : ℝ) ≤ 1 := le_trans (le_of_lt (lt_trans hpt htq)) (le_of_lt hq)
    have hq0 : 0 ≤ (q : ℝ) := le_trans (le_of_lt hp) (le_of_lt (lt_trans hpt htq))
    have hpI : (pI : ℝ) = p := ratPoint_eq p (le_of_lt hp) hp1
    have hqI : (qI : ℝ) = q := ratPoint_eq q hq0 (le_of_lt hq)
    have hptI : pI < t := by
      change (pI : ℝ) < (t : ℝ)
      rw [hpI]
      exact hpt
    have htqI : t < qI := by
      change (t : ℝ) < (qI : ℝ)
      rw [hqI]
      exact htq
    apply mem_of_superset (Ioo_mem_nhds hptI htqI)
    intro y hy
    rcases Set.mem_Ioo.mp hy with ⟨hpyI, hyqI⟩
    have hpy : (p : ℝ) < (y : ℝ) := by
      change (pI : ℝ) < (y : ℝ) at hpyI
      rw [hpI] at hpyI
      exact hpyI
    have hyq : (y : ℝ) < (q : ℝ) := by
      change (y : ℝ) < (qI : ℝ) at hyqI
      rw [hqI] at hyqI
      exact hyqI
    have hy01 : (0 : ℝ) < (y : ℝ) ∧ (y : ℝ) < 1 :=
      ⟨lt_trans hp hpy, lt_trans hyq hq⟩
    apply Set.mem_iInter.mpr
    intro l
    obtain ⟨r, hlr, hrm⟩ := exists_rat_btwn l.2
    obtain ⟨x₁, hx₁l, hx₁y⟩ := exists_rat_btwn hpy
    obtain ⟨x₂, hyx₂, hx₂q⟩ := exists_rat_btwn hyq
    have hx₁0 : 0 ≤ (x₁ : ℝ) := le_of_lt (lt_trans hp hx₁l)
    have hx₁1 : (x₁ : ℝ) ≤ 1 := le_of_lt (lt_trans hx₁y (lt_trans hyx₂ (lt_trans hx₂q hq)))
    have hx₂0 : 0 ≤ (x₂ : ℝ) := le_of_lt (lt_trans hp (lt_trans hx₁l (lt_trans hx₁y hyx₂)))
    have hx₂1 : (x₂ : ℝ) ≤ 1 := le_of_lt (lt_trans hx₂q hq)
    have hx₁cell : ratPoint x₁ ∈ taggedCell f m r := by
      apply hmem x₁ r
      refine ⟨hx₁0, hx₁1, hx₁l, lt_trans hx₁y (lt_trans hyx₂ hx₂q), hrm⟩
    have hx₂cell : ratPoint x₂ ∈ taggedCell f m r := by
      apply hmem x₂ r
      refine ⟨hx₂0, hx₂1, lt_trans hx₁l (lt_trans hx₁y hyx₂), hx₂q, hrm⟩
    have hx₁real : (ratPoint x₁ : ℝ) = x₁ := ratPoint_eq x₁ hx₁0 hx₁1
    have hx₂real : (ratPoint x₂ : ℝ) = x₂ := ratPoint_eq x₂ hx₂0 hx₂1
    have h₁ : ratPoint x₁ < y := by
      change (ratPoint x₁ : ℝ) < (y : ℝ)
      rw [hx₁real]
      exact hx₁y
    have h₂ : y < ratPoint x₂ := by
      change (y : ℝ) < (ratPoint x₂ : ℝ)
      rw [hx₂real]
      exact hyx₂
    have hord : (taggedCell f m r).OrdConnected := by
      apply isPreconnected_iff_ordConnected.mp
      change IsPreconnected (connectedComponentIn (excursionFragment f r) m)
      exact isPreconnected_connectedComponentIn
    have hycell : y ∈ taggedCell f m r := by
      have hsub := hord.uIcc_subset hx₁cell hx₂cell
      have hyIcc : y ∈ Set.uIcc (ratPoint x₁) (ratPoint x₂) := by
        rw [Set.uIcc_of_le (le_of_lt (h₁.trans h₂))]
        exact ⟨le_of_lt h₁, le_of_lt h₂⟩
      exact hsub hyIcc
    change y ∈ connectedComponentIn (excursionFragment f l) m
    have hsublevel : excursionFragment f r ⊆ excursionFragment f l := by
      intro x hx
      exact ⟨hx.1, lt_trans hlr hx.2⟩
    exact connectedComponentIn_mono m hsublevel hycell

theorem measurableSet_mem_splitCellCore :
    MeasurableSet {z : C(I, ℝ) × I × I | z.2.2 ∈ splitCellCore z.1 z.2.1} := by
  rw [show {z : C(I, ℝ) × I × I | z.2.2 ∈ splitCellCore z.1 z.2.1} =
      ⋃ p : ℚ, ⋃ q : ℚ, {z : C(I, ℝ) × I × I | ratWindowCondition p q z} by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        exact mem_splitCellCore_iff_ratWindow z.1 z.2.1 z.2.2]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q =>
    ratWindowCondition_measurable p q

end LISPowerLaw.Proofs.CellMeasurability

end
