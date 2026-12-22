module

public import LISPowerLaw.Proofs.ChildLaw.T175PatternLIS
public import LISPowerLaw.Proofs.ChildLaw.T175FinitePrecedence
public import LISPowerLaw.Proofs.ChildLaw.T175FiniteTags
public import LISPowerLaw.Proofs.CellMeasurability.MinSign

/-! Evaluate LIS events through the two finite comparison matrices. The vertical matrix uses
the signed minimum order, so affine transport is pointwise. T161 identifies this matrix with
the order of the ranks on independent samples, both before splitting and in the reference law. -/

@[expose] public section

namespace LISPowerLaw.Proofs.ChildLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal


open CellMeasurability

abbrev CellState := (I → ℝ) × (ℕ → Sign → Prop)
abbrev RealRecord := CellState × ℝ
abbrev Comparisons (k : ℕ) := Fin k → Fin k → Prop × Prop

noncomputable def rootState (f : C(I, ℝ)) (s : ℕ → Sign) : CellState :=
  (f, cellSignRelation f s 0 1 zero_lt_one 0)

theorem measurable_rootState_raw :
    Measurable fun z : (I → ℝ) × (ℕ → Sign) =>
      rootState (measurableContinuousPathExtension z.1) z.2 := by
  let F := fun z : (I → ℝ) × (ℕ → Sign) => measurableContinuousPathExtension z.1
  have hf : Measurable F := measurable_measurableContinuousPathExtension _ fun t =>
    (measurable_pi_apply t).comp measurable_fst
  refine Measurable.prodMk (measurable_pi_iff.mpr fun t =>
    (continuous_eval_const t).measurable.comp hf) ?_
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro sg
  obtain ⟨M, hm, _, huniq⟩ := exists_measurable_ratIntervalMin j
  have hu := hm.comp hf
  apply measurableSet_setOfPred.mp
  change MeasurableSet {z | cellSignRelation (F z) z.2 0 1 zero_lt_one 0 j sg}
  have heq : {z | cellSignRelation (F z) z.2 0 1 zero_lt_one 0 j sg} =
      {z | M (F z) ∈ Set.Ioo (0 : I) 1 ∧
        IsUniqueMinOn (F z) (ratInterval j).1 (ratInterval j).2 (M (F z)) ∧
        MinSign (F z) z.2 (M (F z)) sg} := by
    ext z
    simp only [Set.mem_ofPred_eq, cellSignRelation, subExcursion_zero_one]
    constructor
    · rintro ⟨u, m, hi, hmin, hval, hs⟩
      have he : m = u := Subtype.ext (by simpa using hval)
      subst m
      rw [huniq _ _ hmin]
      exact ⟨hi, hmin, hs⟩
    · rintro ⟨hi, hmin, hs⟩
      exact ⟨_, _, hi, hmin, by simp, hs⟩
  rw [heq]
  exact (measurableSet_Ioo.preimage hu).inter
    (((measurableSet_uniqueMinOn_joint _ _).preimage (hf.prodMk hu)).inter
      ((measurableSet_minSign sg).preimage (hf.prodMk (measurable_snd.prodMk hu))))

noncomputable def orderCode {k : ℕ} (r : Fin k → RealRecord) : Comparisons k :=
  fun i j => ((r i).2 ≤ (r j).2,
    ExcPrec (measurableContinuousPathExtension (r i).1.1)
      (canonicalCellSignSequence (r i).1.2)
      (clippedUnitCoordinate (r i).2) (clippedUnitCoordinate (r j).2))

def pointCode {k : ℕ} (z : Fin k → I × I) : Comparisons k :=
  fun i j => ((z i).1 ≤ (z j).1, (z i).2 < (z j).2)

theorem measurable_orderCode (k : ℕ) : Measurable (@orderCode k) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have hx (a : Fin k) : Measurable fun r : Fin k → RealRecord => (r a).2 :=
    measurable_snd.comp (measurable_pi_apply a)
  have ht (a : Fin k) := measurable_clippedUnitCoordinate.comp (hx a)
  have hf : Measurable fun r : Fin k → RealRecord =>
      measurableContinuousPathExtension (r i).1.1 :=
    measurable_measurableContinuousPathExtension _ fun t =>
      (measurable_pi_apply t).comp
        (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply i)))
  have hs := measurable_canonicalCellSignSequence.comp
    (show Measurable fun r : Fin k → RealRecord => (r i).1.2 from
      measurable_snd.comp (measurable_fst.comp (measurable_pi_apply i)))
  refine Measurable.prodMk (measurableSet_setOfPred.mp (measurableSet_le (hx i) (hx j))) ?_
  apply measurableSet_setOfPred.mp
  exact ((Setup.gate_measurableSet_minBetween_joint Sign.plus).preimage
    ((hf.prodMk hs).prodMk ((ht i).prodMk (ht j)))).union
    ((Setup.gate_measurableSet_minBetween_joint Sign.minus).preimage
      ((hf.prodMk hs).prodMk ((ht j).prodMk (ht i))))

noncomputable def orderEvent (k : ℕ) (B : Set ℕ) : Set (Fin k → RealRecord) :=
  orderCode ⁻¹' (pointCode '' {z : Fin k → I × I | permLIS (inducedPerm z) ∈ B})

theorem measurableSet_orderEvent (k : ℕ) (B : Set ℕ) : MeasurableSet (orderEvent k B) :=
  (measurable_orderCode k) (Set.to_countable _).measurableSet

theorem mem_orderEvent_iff {k : ℕ} {r : Fin k → RealRecord} {z : Fin k → I × I}
    (heq : orderCode r = pointCode z) (B : Set ℕ) :
    r ∈ orderEvent k B ↔ permLIS (inducedPerm z) ∈ B := by
  rw [orderEvent, Set.mem_preimage, heq]
  constructor
  · rintro ⟨w, hw, he⟩
    exact (permLIS_inducedPerm_mem_iff_of_xle_ylt w z
      (fun i j => Iff.of_eq (congrArg Prod.fst (congrFun (congrFun he i) j)))
      (fun i j => Iff.of_eq (congrArg Prod.snd (congrFun (congrFun he i) j))) B).mp hw
  · exact fun h => ⟨z, h, rfl⟩

theorem orderCode_cellChild {k : ℕ} (f : C(I, ℝ)) (s : ℕ → Sign)
    (a c : I) (hac : a < c) (h : ℝ) (x : Fin k → I)
    (hcell : ∀ i, x i ∈ Set.Icc a c)
    (hp : ∀ i j, ExcPrec f s (x i) (x j) ↔ excPsi f s (x i) < excPsi f s (x j)) :
    orderCode (fun i => cellChild f s a c hac h (x i)) =
      pointCode (fun i => (x i, excPsi f s (x i))) := by
  funext i j
  apply Prod.ext
  · exact propext (normalizedCellCoordinate_le_iff a c (x i) (x j) hac)
  · apply propext
    simp only [orderCode, pointCode, cellChild,
      measurableContinuousPathExtension_eq
        (continuous_subExcursion_of_continuous f.continuous a c hac h),
      excPrec_subExcursion_iff_parent_canonical,
      cellAffinePoint_clippedNormalizedCellCoordinate a c (x i) hac (hcell i).1 (hcell i).2,
      cellAffinePoint_clippedNormalizedCellCoordinate a c (x j) hac (hcell j).1 (hcell j).2]
    exact hp i j

noncomputable def rootBlock {k : ℕ} (z : CellState × (Fin k → I)) : Fin k → RealRecord :=
  fun i => (z.1, (z.2 i : ℝ))

theorem measurable_rootBlock (k : ℕ) : Measurable (@rootBlock k) := by
  unfold rootBlock
  fun_prop

theorem orderCode_rootBlock {k : ℕ} (f : C(I, ℝ)) (s : ℕ → Sign) (x : Fin k → I)
    (hp : ∀ i j, i ≠ j → (ExcPrec f s (x i) (x j) ↔
      excPsi f s (x i) < excPsi f s (x j))) :
    orderCode (rootBlock (rootState f s, x)) =
      pointCode (fun i => (x i, excPsi f s (x i))) := by
  have he := orderCode_cellChild f s 0 1 zero_lt_one 0 x (fun i => (x i).property)
    (fun i j => by
      by_cases hij : i = j
      · subst j
        simp [ExcPrec, MinBetween]
      exact hp i j hij)
  unfold rootBlock rootState
  simpa [cellChild, subExcursion_zero_one] using he

end LISPowerLaw.Proofs.ChildLaw

end

