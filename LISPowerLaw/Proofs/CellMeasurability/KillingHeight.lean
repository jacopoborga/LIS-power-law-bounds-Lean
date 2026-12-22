module

public import Mathlib
public import LISPowerLaw.Frozen.D79_taggedKillingHeight
public import LISPowerLaw.Proofs.CellMeasurability.MinSign
public import LISPowerLaw.Proofs.CellMeasurability.LeftLength

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.CellMeasurability

theorem measurable_taggedKillingHeight :
    Measurable fun z : C(I, ℝ) × (ℕ → Sign) × I => taggedKillingHeight z.1 z.2.1 z.2.2 := by
  classical
  let M (j : ℕ) : C(I, ℝ) → I := Classical.choose (exists_measurable_ratIntervalMin j)
  let mval (j : ℕ) (z : C(I, ℝ) × (ℕ → Sign) × I) : I := M j z.1
  let unique (j : ℕ) : Set (C(I, ℝ) × (ℕ → Sign) × I) :=
    {z | IsUniqueMinOn z.1 (ratInterval j).1 (ratInterval j).2 (mval j z)}
  let least (j : ℕ) : Set (C(I, ℝ) × (ℕ → Sign) × I) :=
    {z | ∀ i < j, ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (mval j z)}
  let good (j : ℕ) : Set (C(I, ℝ) × (ℕ → Sign) × I) :=
    {z | mval j z ∈ Set.Ioo (0 : I) 1 ∧ z.2.1 j = Sign.minus ∧
      taggedFragmentLength z.1 z.2.2 (z.1 (mval j z)) <
        taggedFragmentLengthLeft z.1 z.2.2 (z.1 (mval j z)) -
          taggedFragmentLength z.1 z.2.2 (z.1 (mval j z))}
  let pred (j : ℕ) : Set (C(I, ℝ) × (ℕ → Sign) × I) :=
    unique j ∩ (least j ∩ good j)
  let cand (j : ℕ) (z : C(I, ℝ) × (ℕ → Sign) × I) : EReal :=
    if z ∈ pred j then (z.1 (mval j z) : EReal) else ⊤
  have hM (j : ℕ) : Measurable (M j) :=
    (Classical.choose_spec (exists_measurable_ratIntervalMin j)).1
  have harg (j : ℕ) : Measurable (mval j) := hM j |>.comp measurable_fst
  have hEval (j : ℕ) : Measurable fun z : C(I, ℝ) × (ℕ → Sign) × I => z.1 (mval j z) := by
    exact continuous_eval.measurable.comp (measurable_fst.prodMk (harg j))
  have hUnique (j : ℕ) : MeasurableSet (unique j) := by
    exact measurableSet_uniqueMinOn_joint _ _ |>.preimage (measurable_fst.prodMk (harg j))
  have hLeast (j : ℕ) : MeasurableSet (least j) := by
    let term (i : ℕ) : Set (C(I, ℝ) × (ℕ → Sign) × I) :=
      {z | ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (mval j z)}
    have hterm (i : ℕ) : MeasurableSet (term i) := by
      exact (measurableSet_uniqueMinOn_joint _ _ |>.preimage
        (measurable_fst.prodMk (harg j))).compl
    have heq : least j = ⋂ i : ℕ, if i < j then term i else Set.univ := by
      ext z
      simp [least, term, Set.mem_iInter]
    rw [heq]
    exact MeasurableSet.iInter fun i => by split_ifs <;> simp [hterm]
  have hGood (j : ℕ) : MeasurableSet (good j) := by
    have hm : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I |
        mval j z ∈ Set.Ioo (0 : I) 1} := measurableSet_Ioo.preimage (harg j)
    have hs : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I | z.2.1 j = Sign.minus} := by
      exact (measurableSet_singleton Sign.minus).preimage
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
    let ht : C(I, ℝ) × (ℕ → Sign) × I → ℝ := fun z => z.1 (mval j z)
    have hht : Measurable ht := hEval j
    let F : C(I, ℝ) × (ℕ → Sign) × I → ℝ := fun z =>
      taggedFragmentLength z.1 z.2.2 (ht z)
    have hF : Measurable F := by
      exact measurable_taggedFragmentLength.comp
        (measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk hht))
    let FL : C(I, ℝ) × (ℕ → Sign) × I → ℝ := fun z =>
      taggedFragmentLengthLeft z.1 z.2.2 (ht z)
    have hFL : Measurable FL := by
      exact measurable_taggedFragmentLengthLeft.comp
        (measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk hht))
    have hineq : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I | F z < FL z - F z} :=
      measurableSet_lt hF (hFL.sub hF)
    change MeasurableSet ({z | mval j z ∈ Set.Ioo (0 : I) 1} ∩
      ({z | z.2.1 j = Sign.minus} ∩ {z | F z < FL z - F z}))
    exact hm.inter (hs.inter hineq)
  have hPred (j : ℕ) : MeasurableSet (pred j) := (hUnique j).inter ((hLeast j).inter (hGood j))
  have hCand (j : ℕ) : Measurable fun z : C(I, ℝ) × (ℕ → Sign) × I => cand j z := by
    exact Measurable.ite (hPred j) (continuous_coe_real_ereal.measurable.comp (hEval j)) measurable_const
  have hInf : Measurable fun z : C(I, ℝ) × (ℕ → Sign) × I => ⨅ j : ℕ, cand j z :=
    Measurable.iInf hCand
  have heq :
      (fun z : C(I, ℝ) × (ℕ → Sign) × I => taggedKillingHeight z.1 z.2.1 z.2.2) =
        fun z => ⨅ j : ℕ, cand j z := by
    funext z
    let sourcePred (h : ℝ) : Prop := h ∈ branchingHeights (z.1 : I → ℝ) z.2.1 Sign.minus ∧
      taggedFragmentLength z.1 z.2.2 h <
        taggedFragmentLengthLeft z.1 z.2.2 h - taggedFragmentLength z.1 z.2.2 h
    change (⨅ h : ℝ, ⨅ (_ : sourcePred h), (h : EReal)) = ⨅ j : ℕ, cand j z
    apply le_antisymm
    · apply le_iInf
      intro j
      by_cases hj : z ∈ pred j
      · have hJ : (z.1 (mval j z) : ℝ) ∈
          branchingHeights (z.1 : I → ℝ) z.2.1 Sign.minus := by
          refine ⟨mval j z, hj.2.2.1, ?_, rfl⟩
          refine ⟨j, ?_, ?_, hj.2.2.2.1⟩
          · simpa [unique, mval] using hj.1
          · exact hj.2.1
        have hsource : sourcePred (z.1 (mval j z)) := ⟨hJ, hj.2.2.2.2⟩
        calc
          (⨅ h : ℝ, ⨅ (_ : sourcePred h), (h : EReal)) ≤
              ⨅ (_ : sourcePred (z.1 (mval j z))), (z.1 (mval j z) : EReal) := iInf_le _ _
          _ ≤ (z.1 (mval j z) : EReal) := iInf_le _ hsource
          _ = cand j z := by simp [cand, hj]
      · simp [cand, hj]
    · apply le_iInf
      intro h
      apply le_iInf
      intro hh
      rcases hh with ⟨hh, hineq⟩
      rcases hh with ⟨m, hm, hsign, rfl⟩
      rcases hsign with ⟨j, hu, hleast, hminus⟩
      have hMj : mval j z = m := by
        exact (Classical.choose_spec (exists_measurable_ratIntervalMin j)).2.2 z.1 m hu
      have hj : z ∈ pred j := by
        refine ⟨?_, ?_⟩
        · simpa [unique, mval, hMj] using hu
        · refine ⟨?_, ?_⟩
          · intro i hij
            simpa [least, mval, hMj] using hleast i hij
          · refine ⟨by simpa [mval, hMj] using hm, hminus, ?_⟩
            simpa [good, mval, hMj] using hineq
      have hCandLe : (⨅ j : ℕ, cand j z) ≤ (z.1 m : EReal) := by
        calc
          (⨅ j : ℕ, cand j z) ≤ cand j z := iInf_le _ j
          _ = (z.1 m : EReal) := by simp [cand, hj, hMj]
      exact hCandLe
  rw [heq]
  exact hInf

end LISPowerLaw.Proofs.CellMeasurability

end
