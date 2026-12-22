module

public import Mathlib
public import LISPowerLaw.Frozen.D108_discardRuleOf
public import LISPowerLaw.Proofs.BalancedCells.CellGeometry
public import LISPowerLaw.Proofs.FragmentCells.Core
public import LISPowerLaw.Proofs.BalancedCells.SurvivalInduction

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem notDiscardedUpTo_discardRuleOf_of_mem_balancedCell (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (O : Set I) (r : Set.Ioo (1 / 2 : ℝ) 1)
    {k : ℕ} {t v : I} (hv : v ∈ balancedCell f w r t k)
    (ht : NotDiscardedUpTo f w (discardRuleOf f O) r t k) :
    NotDiscardedUpTo f w (discardRuleOf f O) r v k := by
  classical
  intro m hm hsg hvSplit hfm
  have hτeq := nthBalancedNegHeight_eq_of_mem_balancedCell f hf w r hv
  have hτtTop : nthBalancedNegHeight f w r t k ≠ ⊤ := by
    intro htop
    simp [balancedCell, htop] at hv
  have hτtBot : nthBalancedNegHeight f w r t k ≠ ⊥ := by
    intro hbot
    simp [balancedCell, hbot] at hv
  have hτvTop : nthBalancedNegHeight f w r v k ≠ ⊤ := by simpa [hτeq] using hτtTop
  have hτvBot : nthBalancedNegHeight f w r v k ≠ ⊥ := by simpa [hτeq] using hτtBot
  let a := (nthBalancedNegHeight f w r t k).toReal
  have hτt : nthBalancedNegHeight f w r t k = (a : EReal) := by
    dsimp [a]
    exact (EReal.coe_toReal hτtTop hτtBot).symm
  have hτv : nthBalancedNegHeight f w r v k = (a : EReal) := by
    rw [hτeq, hτt]
  have hcellT : balancedCell f w r t k = taggedCell f t a := by
    simp [balancedCell, a, hτtTop, hτtBot]
  have hvTag : v ∈ taggedCell f t a := by simpa [hcellT] using hv
  have htFrag : t ∈ excursionFragment f a :=
    (LISPowerLaw.Proofs.FragmentCells.mem_taggedCell_iff f t v a).mp hvTag
      Set.left_mem_uIcc
  have hvFrag : v ∈ excursionFragment f a :=
    (LISPowerLaw.Proofs.FragmentCells.mem_taggedCell_iff f t v a).mp hvTag
      Set.right_mem_uIcc
  have hfmA : f m ≤ a := by
    have hfm' : (f m : EReal) ≤ (a : EReal) := by simpa [hτv] using hfm
    exact EReal.coe_le_coe_iff.mp hfm'
  have hS : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x :=
    minSign_splitCellWitness f w m Sign.minus hm hsg
  have hcellSub : taggedCell f t a ⊆ ⋂ l ∈ Set.Iio (f m), taggedCell f m l := by
    intro x hx
    apply Set.mem_iInter₂.mpr
    intro l hl
    have hla : l ≤ a := le_trans hl.le hfmA
    have hvLow : v ∈ taggedCell f m l := by
      change v ∈ interior (⋂ l ∈ Set.Iio (f m), taggedCell f m l) at hvSplit
      exact interior_subset hvSplit |> fun hh => Set.mem_iInter₂.mp hh l hl
    rcases LISPowerLaw.Proofs.FragmentCells.taggedCell_subset_or_disjoint f m t hla with hsub | hd
    · exact hsub hx
    · have hvnot : v ∉ taggedCell f m l := (Set.disjoint_left.mp hd) hvTag
      exact (hvnot hvLow).elim
  have htagOpen : IsOpen (taggedCell f t a) :=
    LISPowerLaw.Proofs.FragmentCells.isOpen_taggedCell f t a
  have htSplit : t ∈ splitCell f m hS := by
    change t ∈ interior (⋂ l ∈ Set.Iio (f m), taggedCell f m l)
    have htTag : t ∈ taggedCell f t a := by
      change t ∈ connectedComponentIn (excursionFragment f a) t
      exact mem_connectedComponentIn htFrag
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset (htagOpen.mem_nhds htTag) hcellSub
  have hside : (t : ℝ) < m ↔ (v : ℝ) < m := by
    constructor
    · intro htm
      by_contra hvm
      have hmv : (m : ℝ) ≤ (v : ℝ) := le_of_not_gt hvm
      have htmI : t ≤ m := by exact_mod_cast htm.le
      have hmvI : m ≤ v := by exact_mod_cast hmv
      have hmseg : m ∈ Set.uIcc t v := by
        exact Set.mem_uIcc_of_le htmI hmvI
      have hmFrag := (LISPowerLaw.Proofs.FragmentCells.mem_taggedCell_iff f t v a).mp hvTag hmseg
      exact (not_lt_of_ge hfmA) hmFrag.2
    · intro hvm
      by_contra htm
      have htm' : (m : ℝ) ≤ (t : ℝ) := le_of_not_gt htm
      have hmtI : m ≤ t := by exact_mod_cast htm'
      have hvmI : v ≤ m := by exact_mod_cast hvm.le
      have hmseg : m ∈ Set.uIcc t v := by
        exact Set.mem_uIcc_of_ge hvmI hmtI
      have hmFrag := (LISPowerLaw.Proofs.FragmentCells.mem_taggedCell_iff f t v a).mp hvTag hmseg
      exact (not_lt_of_ge hfmA) hmFrag.2
  have hvEtaImp : v ∈ discardRuleOf f O m → t ∈ discardRuleOf f O m := by
    let C_m : Set I := interior (⋂ l ∈ Set.Iio (f m), taggedCell f m l)
    change v ∈ (if (O ∩ (C_m ∩ Set.Iio m)).Nonempty then C_m ∩ Set.Ioi m
      else C_m ∩ Set.Iio m) →
      t ∈ (if (O ∩ (C_m ∩ Set.Iio m)).Nonempty then C_m ∩ Set.Ioi m
      else C_m ∩ Set.Iio m)
    by_cases hO : (O ∩ (C_m ∩ Set.Iio m)).Nonempty
    · intro hmem
      rw [ite_eq_left hO] at hmem ⊢
      refine ⟨htSplit, ?_⟩
      have htne : (t : ℝ) ≠ m := by
        intro heq
        have heqI : t = m := Subtype.ext heq
        subst t
        exact (not_lt_of_ge hfmA) htFrag.2
      have htnotlt : ¬ (t : ℝ) < m := by
        have hvm : ¬ (v : ℝ) < m := by
          have hmv : m < (v : ℝ) := by exact_mod_cast hmem.2
          exact not_lt_of_ge hmv.le
        intro hlt
        exact hvm ((hside).mp hlt)
      have hmtle : (m : ℝ) ≤ t := le_of_not_gt htnotlt
      exact lt_of_le_of_ne hmtle (Ne.symm htne)
    · intro hmem
      rw [ite_eq_right hO] at hmem ⊢
      exact ⟨htSplit, by
        have hvm : (v : ℝ) < m := by
          exact_mod_cast hmem.2
        exact (hside).mpr hvm⟩
  have hfmT : (f m : EReal) ≤ nthBalancedNegHeight f w r t k := by
    simpa [hτeq] using hfm
  have htNot := ht m hm hsg htSplit hfmT
  exact fun hvEta => htNot (hvEtaImp hvEta)

theorem notDiscardedUpTo_of_mem_balancedCell (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (η : I → Set I) (hη : IsDiscardingRule f w η)
    (r : Set.Ioo (1 / 2 : ℝ) 1) {k : ℕ} {t v : I}
    (hv : v ∈ balancedCell f w r t k)
    (ht : NotDiscardedUpTo f w η r t k) :
    NotDiscardedUpTo f w η r v k := by
  classical
  intro m hm hsg hvSplit hfm
  have hτeq := nthBalancedNegHeight_eq_of_mem_balancedCell f hf w r hv
  have hτtTop : nthBalancedNegHeight f w r t k ≠ ⊤ := by
    intro htop
    simp [balancedCell, htop] at hv
  have hτtBot : nthBalancedNegHeight f w r t k ≠ ⊥ := by
    intro hbot
    simp [balancedCell, hbot] at hv
  have hτvTop : nthBalancedNegHeight f w r v k ≠ ⊤ := by simpa [hτeq] using hτtTop
  have hτvBot : nthBalancedNegHeight f w r v k ≠ ⊥ := by simpa [hτeq] using hτtBot
  let a := (nthBalancedNegHeight f w r t k).toReal
  have hτt : nthBalancedNegHeight f w r t k = (a : EReal) := by
    dsimp [a]
    exact (EReal.coe_toReal hτtTop hτtBot).symm
  have hτv : nthBalancedNegHeight f w r v k = (a : EReal) := by rw [hτeq, hτt]
  have hcellT : balancedCell f w r t k = taggedCell f t a := by
    simp [balancedCell, a, hτtTop, hτtBot]
  have hvTag : v ∈ taggedCell f t a := by simpa [hcellT] using hv
  have htFrag : t ∈ excursionFragment f a :=
    (LISPowerLaw.Proofs.FragmentCells.mem_taggedCell_iff f t v a).mp hvTag
      Set.left_mem_uIcc
  have hvFrag : v ∈ excursionFragment f a :=
    (LISPowerLaw.Proofs.FragmentCells.mem_taggedCell_iff f t v a).mp hvTag
      Set.right_mem_uIcc
  have hfmA : f m ≤ a := by
    have hfm' : (f m : EReal) ≤ (a : EReal) := by simpa [hτv] using hfm
    exact EReal.coe_le_coe_iff.mp hfm'
  have hS : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x :=
    minSign_splitCellWitness f w m Sign.minus hm hsg
  have hcellSub : taggedCell f t a ⊆ ⋂ l ∈ Set.Iio (f m), taggedCell f m l := by
    intro x hx
    apply Set.mem_iInter₂.mpr
    intro l hl
    have hla : l ≤ a := le_trans hl.le hfmA
    have hvLow : v ∈ taggedCell f m l := by
      change v ∈ interior (⋂ l ∈ Set.Iio (f m), taggedCell f m l) at hvSplit
      exact interior_subset hvSplit |> fun hh => Set.mem_iInter₂.mp hh l hl
    rcases LISPowerLaw.Proofs.FragmentCells.taggedCell_subset_or_disjoint f m t hla with hsub | hd
    · exact hsub hx
    · have hvnot : v ∉ taggedCell f m l := (Set.disjoint_left.mp hd) hvTag
      exact (hvnot hvLow).elim
  have htagOpen : IsOpen (taggedCell f t a) :=
    LISPowerLaw.Proofs.FragmentCells.isOpen_taggedCell f t a
  have htSplit : t ∈ splitCell f m hS := by
    change t ∈ interior (⋂ l ∈ Set.Iio (f m), taggedCell f m l)
    have htTag : t ∈ taggedCell f t a := by
      change t ∈ connectedComponentIn (excursionFragment f a) t
      exact mem_connectedComponentIn htFrag
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset (htagOpen.mem_nhds htTag) hcellSub
  have hside : (t : ℝ) < m ↔ (v : ℝ) < m := by
    constructor
    · intro htm
      by_contra hvm
      have hmv : (m : ℝ) ≤ (v : ℝ) := le_of_not_gt hvm
      have htmI : t ≤ m := by exact_mod_cast htm.le
      have hmvI : m ≤ v := by exact_mod_cast hmv
      have hmseg : m ∈ Set.uIcc t v := Set.mem_uIcc_of_le htmI hmvI
      have hmFrag := (LISPowerLaw.Proofs.FragmentCells.mem_taggedCell_iff f t v a).mp hvTag hmseg
      exact (not_lt_of_ge hfmA) hmFrag.2
    · intro hvm
      by_contra htm
      have htm' : (m : ℝ) ≤ (t : ℝ) := le_of_not_gt htm
      have hmtI : m ≤ t := by exact_mod_cast htm'
      have hvmI : v ≤ m := by exact_mod_cast hvm.le
      have hmseg : m ∈ Set.uIcc t v := Set.mem_uIcc_of_ge hvmI hmtI
      have hmFrag := (LISPowerLaw.Proofs.FragmentCells.mem_taggedCell_iff f t v a).mp hvTag hmseg
      exact (not_lt_of_ge hfmA) hmFrag.2
  have hshape := hη m hm hsg
  have hvEtaImp : v ∈ η m → t ∈ η m := by
    rcases hshape with hleft | hright | ⟨hempty, _m', _hm', _hsg', _hle, _hback⟩
    · rw [hleft]
      rintro ⟨_, hvm⟩
      exact ⟨htSplit, hside.mpr hvm⟩
    · rw [hright]
      rintro ⟨_, hvm⟩
      have hvm' : ¬ (v : ℝ) < m := by exact_mod_cast (not_lt_of_ge (le_of_lt hvm))
      have htne : (t : ℝ) ≠ m := by
        intro heq
        have heqI : t = m := Subtype.ext heq
        subst t
        exact (not_lt_of_ge hfmA) htFrag.2
      have htnotlt : ¬ (t : ℝ) < m := fun htm => hvm' (hside.mp htm)
      exact ⟨htSplit, lt_of_le_of_ne (le_of_not_gt htnotlt) (Ne.symm htne)⟩
    · rw [hempty]
      simp
  have hfmT : (f m : EReal) ≤ nthBalancedNegHeight f w r t k := by simpa [hτeq] using hfm
  exact fun hvEta => ht m hm hsg htSplit hfmT (hvEtaImp hvEta)
end LISPowerLaw.Proofs.BalancedCells

end
