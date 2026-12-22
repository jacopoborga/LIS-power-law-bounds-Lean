module

public import LISPowerLaw.Frozen.D111_positiveSplitHeight
public import LISPowerLaw.Proofs.CellMeasurability.LeftLength
public import LISPowerLaw.Proofs.CellMeasurability.Minima

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.CellMeasurability

theorem measurable_positiveSplitHeight (δ : Set.Ioi (0 : ℝ)) :
    Measurable fun z : C(I, ℝ) × (ℕ → Sign) × I =>
      positiveSplitHeight z.1 z.2.1 z.2.2 δ := by
  classical
  let M (j : ℕ) : C(I, ℝ) → I := Classical.choose (exists_measurable_ratIntervalMin j)
  let mval (j : ℕ) (z : C(I, ℝ) × (ℕ → Sign) × I) : I := M j z.1
  let unique (j : ℕ) : Set (C(I, ℝ) × (ℕ → Sign) × I) :=
    {z | IsUniqueMinOn z.1 (ratInterval j).1 (ratInterval j).2 (mval j z)}
  let least (j : ℕ) : Set (C(I, ℝ) × (ℕ → Sign) × I) :=
    {z | ∀ i < j, ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (mval j z)}
  let good (j : ℕ) : Set (C(I, ℝ) × (ℕ → Sign) × I) :=
    {z | mval j z ∈ Set.Ioo (0 : I) 1 ∧ z.2.1 j = Sign.plus ∧
      0 < z.1 (mval j z) ∧
      (δ : ℝ) ≤ taggedFragmentLengthLeft z.1 z.2.2 (z.1 (mval j z)) -
        taggedFragmentLength z.1 z.2.2 (z.1 (mval j z)) ∧
      (δ : ℝ) ≤ taggedFragmentLength z.1 z.2.2 (z.1 (mval j z)) ∧
      1 / 2 < taggedFragmentLength z.1 z.2.2 (z.1 (mval j z))}
  let pred (j : ℕ) : Set (C(I, ℝ) × (ℕ → Sign) × I) := unique j ∩ (least j ∩ good j)
  let cand (j : ℕ) (z : C(I, ℝ) × (ℕ → Sign) × I) : EReal :=
    if z ∈ pred j then (z.1 (mval j z) : EReal) else ⊤
  have hM (j : ℕ) : Measurable (M j) :=
    (Classical.choose_spec (exists_measurable_ratIntervalMin j)).1
  have harg (j : ℕ) : Measurable (mval j) := hM j |>.comp measurable_fst
  have hEval (j : ℕ) : Measurable fun z : C(I, ℝ) × (ℕ → Sign) × I =>
      z.1 (mval j z) := continuous_eval.measurable.comp (measurable_fst.prodMk (harg j))
  have hUnique (j : ℕ) : MeasurableSet (unique j) :=
    measurableSet_uniqueMinOn_joint _ _ |>.preimage (measurable_fst.prodMk (harg j))
  have hLeast (j : ℕ) : MeasurableSet (least j) := by
    let term (i : ℕ) : Set (C(I, ℝ) × (ℕ → Sign) × I) :=
      {z | ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (mval j z)}
    have hterm (i : ℕ) : MeasurableSet (term i) :=
      (measurableSet_uniqueMinOn_joint _ _ |>.preimage
        (measurable_fst.prodMk (harg j))).compl
    have heq : least j = ⋂ i : ℕ, if i < j then term i else Set.univ := by
      ext z
      simp [least, term, Set.mem_iInter]
    rw [heq]
    exact MeasurableSet.iInter fun i => by split_ifs <;> simp [hterm]
  have hGood (j : ℕ) : MeasurableSet (good j) := by
    have hm : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I |
        mval j z ∈ Set.Ioo (0 : I) 1} := measurableSet_Ioo.preimage (harg j)
    have hs : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I | z.2.1 j = Sign.plus} := by
      exact (measurableSet_singleton Sign.plus).preimage
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
    have hpos : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I |
        0 < z.1 (mval j z)} := measurableSet_lt measurable_const (hEval j)
    let ht : C(I, ℝ) × (ℕ → Sign) × I → ℝ := fun z => z.1 (mval j z)
    have hht : Measurable ht := hEval j
    let F : C(I, ℝ) × (ℕ → Sign) × I → ℝ := fun z =>
      taggedFragmentLength z.1 z.2.2 (ht z)
    have hF : Measurable F := measurable_taggedFragmentLength.comp
      (measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk hht))
    let FL : C(I, ℝ) × (ℕ → Sign) × I → ℝ := fun z =>
      taggedFragmentLengthLeft z.1 z.2.2 (ht z)
    have hFL : Measurable FL := measurable_taggedFragmentLengthLeft.comp
      (measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk hht))
    have hineq₁ : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I |
        (δ : ℝ) ≤ FL z - F z} := measurableSet_le measurable_const (hFL.sub hF)
    have hineq₂ : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I |
        (δ : ℝ) ≤ F z} := measurableSet_le measurable_const hF
    have hineq₃ : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I |
        1 / 2 < F z} := measurableSet_lt measurable_const hF
    change MeasurableSet ({z | mval j z ∈ Set.Ioo (0 : I) 1} ∩
      ({z | z.2.1 j = Sign.plus} ∩
        ({z | 0 < z.1 (mval j z)} ∩
          ({z | (δ : ℝ) ≤ FL z - F z} ∩ ({z | (δ : ℝ) ≤ F z} ∩ {z | 1 / 2 < F z})))))
    exact hm.inter (hs.inter (hpos.inter (hineq₁.inter (hineq₂.inter hineq₃))))
  have hPred (j : ℕ) : MeasurableSet (pred j) := (hUnique j).inter ((hLeast j).inter (hGood j))
  have hCand (j : ℕ) : Measurable fun z : C(I, ℝ) × (ℕ → Sign) × I => cand j z :=
    Measurable.ite (hPred j) (continuous_coe_real_ereal.measurable.comp (hEval j)) measurable_const
  have hInf : Measurable fun z : C(I, ℝ) × (ℕ → Sign) × I => ⨅ j : ℕ, cand j z :=
    Measurable.iInf hCand
  have heq : (fun z : C(I, ℝ) × (ℕ → Sign) × I =>
      positiveSplitHeight z.1 z.2.1 z.2.2 δ) = fun z => ⨅ j : ℕ, cand j z := by
    funext z
    let sourcePred (h : ℝ) : Prop :=
      0 < h ∧ h ∈ branchingHeights (z.1 : I → ℝ) z.2.1 Sign.plus ∧
        (δ : ℝ) ≤ taggedFragmentLengthLeft z.1 z.2.2 h - taggedFragmentLength z.1 z.2.2 h ∧
        (δ : ℝ) ≤ taggedFragmentLength z.1 z.2.2 h ∧
        1 / 2 < taggedFragmentLength z.1 z.2.2 h
    change (⨅ h : ℝ, ⨅ (_ : sourcePred h), (h : EReal)) = ⨅ j : ℕ, cand j z
    apply le_antisymm
    · apply le_iInf
      intro j
      by_cases hj : z ∈ pred j
      · have hJ : z.1 (mval j z) ∈ branchingHeights (z.1 : I → ℝ) z.2.1 Sign.plus := by
          rcases hj.2.2 with ⟨hmI, hplus, hpos, hineq₁, hineq₂, hineq₃⟩
          refine ⟨mval j z, hmI, ?_, rfl⟩
          refine ⟨j, ?_, ?_, hplus⟩
          · simpa [unique, mval] using hj.1
          · exact hj.2.1
        rcases hj.2.2 with ⟨hmI, hplus, hpos, hineq₁, hineq₂, hineq₃⟩
        have hsource : sourcePred (z.1 (mval j z)) :=
          ⟨hpos, hJ, hineq₁, hineq₂, hineq₃⟩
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
      rcases hh with ⟨hhpos, hhbranch, hineq₁, hineq₂, hineq₃⟩
      rcases hhbranch with ⟨m, hm, hsign, rfl⟩
      rcases hsign with ⟨j, hu, hleast, hplus⟩
      have hMj : mval j z = m :=
        (Classical.choose_spec (exists_measurable_ratIntervalMin j)).2.2 z.1 m hu
      have hj : z ∈ pred j := by
        refine ⟨?_, ?_⟩
        · simpa [unique, mval, hMj] using hu
        · refine ⟨?_, ?_⟩
          · intro i hij
            simpa [least, mval, hMj] using hleast i hij
          · refine ⟨by simpa [mval, hMj] using hm, hplus, ?_, ?_⟩
            · simpa [mval, hMj] using hhpos
            simpa [good, mval, hMj] using And.intro hineq₁ (And.intro hineq₂ hineq₃)
      have hCandLe : (⨅ j : ℕ, cand j z) ≤ (z.1 m : EReal) := by
        calc
          (⨅ j : ℕ, cand j z) ≤ cand j z := iInf_le _ j
          _ = (z.1 m : EReal) := by simp [cand, hj, hMj]
      exact hCandLe
  rw [heq]
  exact hInf

end LISPowerLaw.Proofs.CellMeasurability

end
