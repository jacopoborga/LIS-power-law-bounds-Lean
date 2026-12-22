module

public import LISPowerLaw.Proofs.ChildLaw.T175SampleStrata
public import LISPowerLaw.Proofs.ChildLaw.T175Orders

/-! At an attained split there is just one other component. Three separated points in the
parent would force two distinct interior local minima at the same height. -/

@[expose] public section

namespace LISPowerLaw.Proofs.ChildLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal


open FragmentCells LowerBoundCells

private theorem separating_minimum {f : C(I, ℝ)} {t x y : I} {h : ℝ}
    (hx : x ∈ ⋂ l ∈ Set.Iio h, taggedCell f t l)
    (hy : y ∈ ⋂ l ∈ Set.Iio h, taggedCell f t l)
    (hxf : x ∈ excursionFragment f h) (hyf : y ∈ excursionFragment f h)
    (hsep : y ∉ taggedCell f x h) :
    ∃ m : I, m ∈ Set.Ioo (0 : I) 1 ∧ IsLocalMin f m ∧ f m = h ∧
      (x < m ∧ m < y ∨ y < m ∧ m < x) := by
  have hparent (z : I) (hz : z ∈ Set.uIcc x y) :
      z ∈ ⋂ l ∈ Set.Iio h, taggedCell f t l :=
    Set.mem_iInter₂.mpr fun l hl => (ordConnected_taggedCell f t l).uIcc_subset
      (Set.mem_iInter₂.mp hx l hl) (Set.mem_iInter₂.mp hy l hl) hz
  rw [mem_taggedCell_iff] at hsep
  obtain ⟨m, hm, hm'⟩ := Set.not_subset.mp hsep
  have hmval : f m = h := leftLimitParent_sdiff_excursion_subset_levelSet
    (t := t) ⟨hparent m hm, hm'⟩
  have hmx : m ≠ x := fun he => hm' (he.symm ▸ hxf)
  have hmy : m ≠ y := fun he => hm' (he.symm ▸ hyf)
  have hbetween : x < m ∧ m < y ∨ y < m ∧ m < x := by
    rcases Set.mem_uIcc.mp hm with h | h
    · exact Or.inl ⟨h.1.lt_of_ne hmx.symm, h.2.lt_of_ne hmy⟩
    · exact Or.inr ⟨h.1.lt_of_ne hmy.symm, h.2.lt_of_ne hmx⟩
  have hnb : Set.uIcc x y ∈ 𝓝 m := by
    rcases hbetween with h | h
    · exact Filter.mem_of_superset (Icc_mem_nhds h.1 h.2) Set.Icc_subset_uIcc
    · exact Filter.mem_of_superset (Icc_mem_nhds h.1 h.2) Set.Icc_subset_uIcc'
  have hmi : m ∈ Set.Ioo (0 : I) 1 := by
    obtain ⟨l, hl⟩ := exists_lt h
    exact (connectedComponentIn_subset _ _ (Set.mem_iInter₂.mp (hparent m hm) l hl)).1
  refine ⟨m, hmi, ?_, hmval, hbetween⟩
  change ∀ᶠ z in 𝓝 m, f m ≤ f z
  filter_upwards [hnb] with z hz
  rw [hmval]
  by_cases hfz : z ∈ excursionFragment f h
  · exact hfz.2.le
  · exact le_of_eq (show f z = h from leftLimitParent_sdiff_excursion_subset_levelSet
      (t := t) ⟨hparent z hz, hfz⟩).symm

theorem sibling_same_cell {f : C(I, ℝ)} {s : ℕ → Sign} {t x y : I}
    {δ : Set.Ioi (0 : ℝ)} {h : ℝ}
    (hf : Regularity.HasStrictDistinctInteriorLocalMinima f)
    (hh : (h : EReal) = positiveSplitHeight f s t δ)
    (hx : x ∈ positiveSplitSiblingPiece f s t δ)
    (hy : y ∈ positiveSplitSiblingPiece f s t δ) :
    y ∈ taggedCell f x h := by
  rw [positiveSplitSiblingPiece_eq_of_height hh] at hx hy
  obtain ⟨r, _, _, _, hδ, _, hr⟩ := exists_attained_positiveSplitHeight
    (show positiveSplitHeight f s t δ < ⊤ by rw [← hh]; exact EReal.coe_lt_top _)
  have hrh := EReal.coe_injective (hr.trans hh.symm)
  subst r
  have ht : t ∈ excursionFragment f h := connectedComponentIn_nonempty_iff.mp
    ((taggedFragmentLength_pos_iff_taggedCell_nonempty f t h).mp (δ.property.trans_le hδ))
  have htp : t ∈ ⋂ l ∈ Set.Iio h, taggedCell f t l :=
    Set.mem_iInter₂.mpr fun l hl => mem_connectedComponentIn
      (show t ∈ excursionFragment f l from ⟨ht.1, lt_trans hl ht.2⟩)
  by_contra hsep
  obtain ⟨m, mi, ml, mv, mx⟩ := separating_minimum htp hx.1.1 ht hx.1.2 hx.2
  obtain ⟨a, ai, al, av, ay⟩ := separating_minimum htp hy.1.1 ht hy.1.2 hy.2
  obtain ⟨b, bi, bl, bv, bx⟩ := separating_minimum hx.1.1 hy.1.1 hx.1.2 hy.1.2 hsep
  have hma : m = a := by
    by_contra hne
    exact hf.2 m a mi.1 mi.2 ai.1 ai.2 ml al hne (mv.trans av.symm)
  have hmb : m = b := by
    by_contra hne
    exact hf.2 m b mi.1 mi.2 bi.1 bi.2 ml bl hne (mv.trans bv.symm)
  subst a b
  rcases mx with mx | mx <;> rcases ay with ay | ay <;> rcases bx with bx | bx <;> order

noncomputable def actualRecord (f : C(I, ℝ)) (s : ℕ → Sign) (h : ℝ) (x : I) : RealRecord :=
  if hlt : sInf (taggedCell f x h) < sSup (taggedCell f x h) then
    cellChild f s _ _ hlt h x
  else ((0, fun _ _ => False), 0)

/-- Sample indices in increasing original order, shifted to leave position zero for the tag. -/
def blockIndex {n : ℕ} {J : Finset (Fin (n + 1))} (L : Finset (Fin n))
    (hl : ∀ i ∈ L, i.succ ∈ J) (i : Fin L.card) : J :=
  ⟨(L.orderEmbOfFin rfl i).succ, hl _ (L.orderEmbOfFin_mem rfl i)⟩

theorem blockIndex_injective {n : ℕ} {J : Finset (Fin (n + 1))} (L : Finset (Fin n))
    (hl : ∀ i ∈ L, i.succ ∈ J) : Function.Injective (blockIndex L hl) := by
  intro i j hij
  exact (L.orderEmbOfFin rfl).injective (Fin.succ_injective _ (congrArg Subtype.val hij))

theorem orderEvent_actualRecord {n : ℕ} (f : C(I, ℝ)) (s : ℕ → Sign)
    (x : Fin n → I) (h : ℝ) (C : Set I) (L : Finset (Fin n))
    (hl : ∀ i, i ∈ L ↔ x i ∈ C)
    (hc : ∀ u ∈ C, ∀ v ∈ C, v ∈ taggedCell f u h)
    (hp : ∀ i j, i ≠ j → (ExcPrec f s (x i) (x j) ↔
      excPsi f s (x i) < excPsi f s (x j))) (B : Set ℕ) :
    (fun i => actualRecord f s h (x (L.orderEmbOfFin rfl i))) ∈ orderEvent L.card B ↔
      permLISOn (fun i => (x i, excPsi f s (x i))) C ∈ B := by
  rw [permLISOn_eq_inducedPerm_of_membershipFinset _ C L hl]
  apply mem_orderEvent_iff
  by_cases hne : L.Nonempty
  · obtain ⟨j, hj⟩ := hne
    let D := taggedCell f (x j) h
    have hmem (i : Fin L.card) : x (L.orderEmbOfFin rfl i) ∈ D :=
      hc _ ((hl j).mp hj) _ ((hl _).mp (L.orderEmbOfFin_mem rfl i))
    have hlt : sInf D < sSup D := (taggedCell_nonempty_iff_endpointOrder f (x j) h).mp
      ⟨x j, hc _ ((hl j).mp hj) _ ((hl j).mp hj)⟩
    have hrec : (fun i => actualRecord f s h (x (L.orderEmbOfFin rfl i))) =
        (fun i => cellChild f s _ _ hlt h (x (L.orderEmbOfFin rfl i))) := by
      funext i
      unfold actualRecord
      rw [show taggedCell f (x (L.orderEmbOfFin rfl i)) h = D from
        taggedCell_eq_of_mem (hmem i), dite_eq_left hlt]
    rw [hrec]
    apply orderCode_cellChild
    · intro i
      exact ⟨csInf_le (OrderBot.bddBelow D) (hmem i), le_csSup (OrderTop.bddAbove D) (hmem i)⟩
    · intro i j
      by_cases hij : i = j
      · subst j
        simp [ExcPrec, MinBetween]
      exact hp _ _ ((L.orderEmbOfFin rfl).injective.ne hij)
  · funext i
    exact (hne ⟨_, L.orderEmbOfFin_mem rfl i⟩).elim

end LISPowerLaw.Proofs.ChildLaw

end

