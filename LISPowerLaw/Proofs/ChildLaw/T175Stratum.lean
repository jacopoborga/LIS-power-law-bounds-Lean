module

public import LISPowerLaw.Proofs.ChildLaw.T175Geometry
public import LISPowerLaw.Proofs.ChildLaw.T175Product

/-! On a positive-mass stratum, one regular realization identifies the two labels. The labels
are fixed by the pattern. Apply strong branching with the joint finite order test. -/

@[expose] public section

namespace LISPowerLaw.Proofs.ChildLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal


universe u

open LowerBoundCells

noncomputable def blockTest {J : Type} {k l : ℕ} (a : Fin k → J) (b : Fin l → J)
    (B D : Set ℕ) (r : J → RealRecord) : ℝ≥0∞ :=
  (orderEvent k B ×ˢ orderEvent l D).indicator (fun _ => 1) (r ∘ a, r ∘ b)

theorem measurable_blockTest {J : Type} {k l : ℕ} (a : Fin k → J) (b : Fin l → J)
    (B D : Set ℕ) : Measurable (blockTest a b B D) := by
  exact (measurable_const.indicator
    ((measurableSet_orderEvent k B).prod (measurableSet_orderEvent l D))).comp
    (show Measurable fun r : J → RealRecord => (r ∘ a, r ∘ b) by
      unfold Function.comp
      fun_prop)

theorem reference_blockTest {J K : Type} [Fintype J] [Fintype K]
    (μ : Measure CellState) [IsProbabilityMeasure μ] {k l : ℕ}
    (a : Fin k → J) (b : Fin l → J) (π : J → K)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (u v : K) (hu : ∀ i, π (a i) = u) (hv : ∀ i, π (b i) = v) (huv : u ≠ v)
    (B D : Set ℕ) :
    ∫⁻ z, blockTest a b B D (fun i => (z.1 (π i), z.2 i)) ∂(referenceLaw μ) =
      ((μ.prod (tagLaw k)).map rootBlock) (orderEvent k B) *
      ((μ.prod (tagLaw l)).map rootBlock) (orderEvent l D) := by
  have : IsProbabilityMeasure (tagLaw l) := by unfold tagLaw; infer_instance
  have hab (i j) : a i ≠ b j := fun he =>
    huv ((hu i).symm.trans ((congrArg π he).trans (hv j)))
  have hp := project_reference_blocks μ a b u v ha hb hab huv
  have hm := (measurableSet_orderEvent k B).prod (measurableSet_orderEvent l D)
  have h := lintegral_indicator_const_comp (μ := referenceLaw μ) hp.measurable hm 1
  rw [one_mul, ← Measure.map_apply hp.measurable hm, hp.map_eq, Measure.prod_prod] at h
  refine Eq.trans ?_ h
  apply lintegral_congr
  intro z
  simp only [blockTest, Function.comp_def, hu, hv]

noncomputable def splitStratum {Ω : Type*} {n : ℕ} (e : Ω → C(I, ℝ))
    (s : Ω → ℕ → Sign) (U : Fin (n + 1) → Ω → I) (δ : Set.Ioi (0 : ℝ))
    (k l : ℕ) (J : Finset (Fin (n + 1))) (π : Fin (n + 1) → Fin (n + 1))
    (L R : Finset (Fin n)) : Set Ω :=
  {ω | positiveSplitStoppingHeight e s (U 0) δ ω < ⊤ ∧
    Set.ncard {i : Fin n | U i.succ ω ∈ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} = k ∧
    Set.ncard {i : Fin n | U i.succ ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = l ∧
    ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ J π} ∩
  {ω | (∀ i ∈ L, U i.succ ω ∈ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
    (∀ i ∉ L, U i.succ ω ∉ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
    (∀ i ∈ R, U i.succ ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ) ∧
    ∀ i ∉ R, U i.succ ω ∉ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ}

noncomputable def splitSuccess {Ω : Type*} {n : ℕ} (e : Ω → C(I, ℝ))
    (s : Ω → ℕ → Sign) (U : Fin (n + 1) → Ω → I) (δ : Set.Ioi (0 : ℝ))
    (B D : Set ℕ) : Set Ω :=
  {ω | permLISOn (fun i : Fin n => (U i.succ ω, excPsi (e ω) (s ω) (U i.succ ω)))
    (positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∈ B} ∩
  {ω | permLISOn (fun i : Fin n => (U i.succ ω, excPsi (e ω) (s ω) (U i.succ ω)))
    (positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ) ∈ D}

theorem measurableSet_splitSuccess {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin (n + 1) → Ω → I)
    (δ : Set.Ioi (0 : ℝ)) (B D : Set ℕ) (he : Measurable e) (hs : Measurable s)
    (hu : ∀ i, Measurable (U i)) (h170 : GateStatements.positiveSplit_measurable) :
    MeasurableSet (splitSuccess e s U δ B D) := by
  have hm : Measurable fun ω => fun i : Fin n => U i.succ ω :=
    measurable_pi_iff.mpr fun i => hu i.succ
  exact (measurable_positiveSplit_tagPermLISOn e s _ _ he hs (hu 0) hm δ h170
    (Set.to_countable B).measurableSet).inter
    (measurable_positiveSplit_siblingPermLISOn e s _ _ he hs (hu 0) hm δ h170
      (Set.to_countable D).measurableSet)

section
variable {Ω : Type u} {n : ℕ} {e : Ω → C(I, ℝ)} {s : Ω → ℕ → Sign}
  {U : Fin (n + 1) → Ω → I} {δ : Set.Ioi (0 : ℝ)} {k l : ℕ}
  {J : Finset (Fin (n + 1))} {π : Fin (n + 1) → Fin (n + 1)}
  {L R : Finset (Fin n)}

theorem stratum_labels (hn : 0 < n) (hnon : ∀ ω x, 0 ≤ e ω x)
    (hc : IsNormalizedTaggedPatternCode J π) {ω : Ω}
    (hω : ω ∈ splitStratum e s U δ k l J π L R)
    (hf : Regularity.HasStrictDistinctInteriorLocalMinima (e ω))
    (hL : ∀ i ∈ L, i.succ ∈ J) (hR : ∀ i ∈ R, i.succ ∈ J) :
    ∃ v, (∀ i, π (blockIndex L hL i) = π 0) ∧
      (∀ j, π (blockIndex R hR j) = v) ∧ π 0 ≠ v := by
  obtain ⟨h, hh, _, ha, heq⟩ := positiveSplitStoppingHeight_canonicalCountsPattern_spec
    e s U δ hnon k l J π hc ω hω.1
  have hr : (h : EReal) = positiveSplitHeight (e ω) (s ω) (U 0 ω) δ := by
    simpa [positiveSplitStoppingHeight, hnon ω] using hh.symm
  have hzero : (0 : Fin (n+1)) ∈ J := by
    obtain ⟨r, _, _, _, hδ, _, hr'⟩ := exists_attained_positiveSplitHeight
      (show positiveSplitHeight (e ω) (s ω) (U 0 ω) δ < ⊤ by rw [← hr]; exact EReal.coe_lt_top _)
    have : r = h := EReal.coe_injective (hr'.trans hr.symm)
    subst r
    exact (ha 0).mpr (δ.property.trans_le hδ)
  have hl (i : Fin L.card) : π (blockIndex L hL i) = π 0 := by
    symm
    apply (heq _ hzero _ (blockIndex L hL i).property).mp
    rw [← positiveSplitTagPiece_eq_taggedCell hr]
    exact hω.2.1 _ (L.orderEmbOfFin_mem rfl i)
  have hsib (i : Fin R.card) : U (blockIndex R hR i) ω ∈
      positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ :=
    hω.2.2.2.1 _ (R.orderEmbOfFin_mem rfl i)
  by_cases hne : Nonempty (Fin R.card)
  · obtain ⟨j⟩ := hne
    refine ⟨π (blockIndex R hR j), hl, fun i => ?_, ?_⟩
    · exact (heq _ (blockIndex R hR i).property _ (blockIndex R hR j).property).mp
        (sibling_same_cell hf hr (hsib i) (hsib j))
    · intro he
      have hsj := hsib j
      rw [positiveSplitSiblingPiece_eq_of_height hr] at hsj
      exact hsj.2 ((heq _ hzero _ (blockIndex R hR j).property).mpr he)
  · have : Nontrivial (Fin (n+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨v, hv⟩ := exists_ne (π 0)
    exact ⟨v, hl, fun j => (hne ⟨j⟩).elim, hv.symm⟩

theorem stratum_test_eq (hnon : ∀ ω x, 0 ≤ e ω x)
    (hL : ∀ i ∈ L, i.succ ∈ J) (hR : ∀ i ∈ R, i.succ ∈ J)
    (B D : Set ℕ) {ω : Ω} (hω : ω ∈ splitStratum e s U δ k l J π L R)
    (hf : Regularity.HasStrictDistinctInteriorLocalMinima (e ω))
    (hp : ∀ i j : Fin n, i ≠ j → (ExcPrec (e ω) (s ω) (U i.succ ω) (U j.succ ω) ↔
      excPsi (e ω) (s ω) (U i.succ ω) < excPsi (e ω) (s ω) (U j.succ ω))) :
    blockTest (blockIndex L hL) (blockIndex R hR) B D (fun i =>
      actualRecord (e ω) (s ω) (positiveSplitStoppingHeight e s (U 0) δ ω).toReal (U i ω)) =
    (splitSuccess e s U δ B D).indicator (fun _ => 1) ω := by
  have hfin := hω.1.1
  rw [positiveSplitStoppingHeight, dite_eq_left (hnon ω)] at hfin ⊢
  obtain ⟨h, _, _, _, _, _, hh⟩ := exists_attained_positiveSplitHeight hfin
  rw [← hh, EReal.toReal_coe]
  have hl := orderEvent_actualRecord (e ω) (s ω) (fun i : Fin n => U i.succ ω) h
    (positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) L
    (fun i => ⟨hω.2.1 i, fun hi => Classical.byContradiction fun h => hω.2.2.1 i h hi⟩)
    (by
      rw [positiveSplitTagPiece_eq_taggedCell hh]
      intro u hu v hv
      rw [FragmentCells.taggedCell_eq_of_mem hu]
      exact hv) hp B
  have hr := orderEvent_actualRecord (e ω) (s ω) (fun i : Fin n => U i.succ ω) h
    (positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ) R
    (fun i => ⟨hω.2.2.2.1 i, fun hi => Classical.byContradiction fun h => hω.2.2.2.2 i h hi⟩)
    (fun _ hu _ hv => sibling_same_cell hf hh hu hv) hp D
  classical
  unfold blockTest
  unfold Set.indicator
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ ((and_congr hl hr).mp h₁)).elim
  · exact (h₁ ((and_congr hl hr).mpr h₂)).elim
  · rfl

end

end LISPowerLaw.Proofs.ChildLaw

end

