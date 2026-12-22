module

public import Mathlib
public import LISPowerLaw.Frozen.D107_balancedCell
public import LISPowerLaw.Proofs.BalancedCells.OrderStatistic
public import LISPowerLaw.Proofs.FragmentCells.Core

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem balancedCell_eq_or_disjoint (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) (k : ℕ) (t v : I) :
    balancedCell f w r t k = balancedCell f w r v k ∨
      Disjoint (balancedCell f w r t k) (balancedCell f w r v k) := by
  classical
  by_cases hdisj : Disjoint (balancedCell f w r t k) (balancedCell f w r v k)
  · exact Or.inr hdisj
  · let τ := fun x : I => nthBalancedNegHeight f w r x k
    let C := fun x : I => balancedCell f w r x k
    have hno_strict (u z : I) (hinter : ¬ Disjoint (C u) (C z)) :
        ¬ τ u < τ z := by
      intro hlt
      obtain ⟨x, hxu, hxz⟩ := Set.not_disjoint_iff.mp hinter
      have hutop : τ u ≠ ⊤ := by
        intro htop
        simp [C, balancedCell, τ, htop] at hxu
      have hubot : τ u ≠ ⊥ := by
        intro hbot
        simp [C, balancedCell, τ, hbot] at hxu
      have hztop : τ z ≠ ⊤ := by
        intro htop
        simp [C, balancedCell, τ, htop] at hxz
      have hzbot : τ z ≠ ⊥ := by
        intro hbot
        simp [C, balancedCell, τ, hbot] at hxz
      let a := (τ u).toReal
      let b := (τ z).toReal
      have hτu : τ u = (a : EReal) := by
        dsimp [a]
        exact (EReal.coe_toReal hutop hubot).symm
      have hτz : τ z = (b : EReal) := by
        dsimp [b]
        exact (EReal.coe_toReal hztop hzbot).symm
      have hab : a < b := by
        apply EReal.coe_lt_coe_iff.mp
        rw [← hτu, ← hτz]
        exact hlt
      have hcu : C u = taggedCell f u a := by
        simp [C, balancedCell, τ, hτu]
      have hcz : C z = taggedCell f z b := by
        simp [C, balancedCell, τ, hτz]
      rw [hcu] at hxu
      rw [hcz] at hxz
      have hzlow : taggedCell f z b ⊆ taggedCell f u a ∨
          Disjoint (taggedCell f z b) (taggedCell f u a) :=
        LISPowerLaw.Proofs.FragmentCells.taggedCell_subset_or_disjoint f u z hab.le
      have hzsub : taggedCell f z b ⊆ taggedCell f u a := by
        rcases hzlow with hsub | hd
        · exact hsub
        · have hxnot : x ∉ taggedCell f u a := (Set.disjoint_left.mp hd) hxz
          exact False.elim (hxnot hxu)
      have hzF : z ∈ excursionFragment f b :=
        (LISPowerLaw.Proofs.FragmentCells.mem_taggedCell_iff f z x b).mp hxz
          Set.left_mem_uIcc
      have hzself : z ∈ taggedCell f z b := by
        change z ∈ connectedComponentIn (excursionFragment f b) z
        exact mem_connectedComponentIn hzF
      have hzlowU : z ∈ taggedCell f u a := hzsub hzself
      have hsetEq := balancedNegHeights_inter_Iic_eq_of_mem f w r hzlowU
      have huF : u ∈ excursionFragment f a :=
        (LISPowerLaw.Proofs.FragmentCells.mem_taggedCell_iff f u x a).mp hxu
          Set.left_mem_uIcc
      have hnthU := nthBalancedNegHeight_eq_coe f hf w r hτu huF
      have hcountU := hnthU.2
      have hcountZ : (balancedNegHeights f w r z ∩ Set.Iic a).encard = k := by
        rw [hsetEq]
        exact hcountU
      have hqualZ : (k : ℕ∞) ≤ (balancedNegHeights f w r z ∩ Set.Iic a).encard := by
        rw [hcountZ]
      have hinf : nthBalancedNegHeight f w r z k ≤ (a : EReal) := by
        unfold nthBalancedNegHeight
        exact iInf_le_of_le a (iInf_le_of_le hqualZ le_rfl)
      change τ z ≤ (a : EReal) at hinf
      rw [hτz] at hinf
      exact (not_le_of_gt (EReal.coe_lt_coe_iff.mpr hab)) hinf
    have hdisjC : ¬ Disjoint (C t) (C v) := by simpa [C] using hdisj
    have hdisjRev : ¬ Disjoint (C v) (C t) := by
      simpa only [disjoint_comm] using hdisjC
    have hle₁ : τ t ≤ τ v := le_of_not_gt (hno_strict v t hdisjRev)
    have hle₂ : τ v ≤ τ t := le_of_not_gt (hno_strict t v hdisjC)
    have hτeq : τ t = τ v := le_antisymm hle₁ hle₂
    obtain ⟨x, hxt, hxv⟩ := Set.not_disjoint_iff.mp (by simpa [C] using hdisj)
    have hnotTop : τ t ≠ ⊤ := by
      intro htop
      simp [balancedCell, τ, htop] at hxt
    have hnotBot : τ t ≠ ⊥ := by
      intro hbot
      simp [balancedCell, τ, hbot] at hxt
    have hcellt : C t = taggedCell f t (τ t).toReal := by
      simp [C, balancedCell, τ, hnotTop, hnotBot]
    have hnotTopV : τ v ≠ ⊤ := by simpa [hτeq] using hnotTop
    have hnotBotV : τ v ≠ ⊥ := by simpa [hτeq] using hnotBot
    have hcellv : C v = taggedCell f v (τ t).toReal := by
      calc
        C v = taggedCell f v (τ v).toReal := by simp [C, balancedCell, τ, hnotTopV, hnotBotV]
        _ = taggedCell f v (τ t).toReal := by rw [hτeq]
    have hinter : ¬ Disjoint (taggedCell f t (τ t).toReal)
        (taggedCell f v (τ t).toReal) := by
      simpa [C, hcellt, hcellv] using hdisj
    obtain ⟨x, hxt, hxv⟩ := Set.not_disjoint_iff.mp hinter
    have heqT := LISPowerLaw.Proofs.FragmentCells.taggedCell_eq_of_mem hxt
    have heqV := LISPowerLaw.Proofs.FragmentCells.taggedCell_eq_of_mem hxv
    exact Or.inl (hcellt.trans (heqT.symm.trans (heqV.trans hcellv.symm)))

theorem nthBalancedNegHeight_eq_of_mem_balancedCell (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) {k : ℕ} {t v : I}
    (hv : v ∈ balancedCell f w r t k) :
    nthBalancedNegHeight f w r v k = nthBalancedNegHeight f w r t k := by
  classical
  let aE := nthBalancedNegHeight f w r t k
  let a := aE.toReal
  have hnotTopT : aE ≠ ⊤ := by
    intro htop
    simp [balancedCell, aE, htop] at hv
  have hnotBotT : aE ≠ ⊥ := by
    intro hbot
    simp [balancedCell, aE, hbot] at hv
  have haE : aE = (a : EReal) := by
    dsimp [a]
    exact (EReal.coe_toReal hnotTopT hnotBotT).symm
  have hcellT : balancedCell f w r t k = taggedCell f t a := by
    simp [balancedCell, aE, a, hnotTopT, hnotBotT]
  have hvTag : v ∈ taggedCell f t a := by simpa [hcellT] using hv
  have hvFragA : v ∈ excursionFragment f a :=
    (LISPowerLaw.Proofs.FragmentCells.mem_taggedCell_iff f t v a).mp hvTag
      Set.right_mem_uIcc
  have htFragA : t ∈ excursionFragment f a :=
    (LISPowerLaw.Proofs.FragmentCells.mem_taggedCell_iff f t v a).mp hvTag
      Set.left_mem_uIcc
  have hnthT := nthBalancedNegHeight_eq_coe f hf w r haE htFragA
  have hmemT := hnthT.1
  have hcountT := hnthT.2
  have hsets := balancedNegHeights_inter_Iic_eq_of_mem f w r hvTag
  have hcountVAtA : (balancedNegHeights f w r v ∩ Set.Iic a).encard = k := by
    rw [hsets]
    exact hcountT
  have hqualVAtA : (k : ℕ∞) ≤ (balancedNegHeights f w r v ∩ Set.Iic a).encard := by
    rw [hcountVAtA]
  have hleVA : nthBalancedNegHeight f w r v k ≤ (a : EReal) := by
    unfold nthBalancedNegHeight
    exact iInf_le_of_le a (iInf_le_of_le hqualVAtA le_rfl)
  have hposK : 0 < k := by
    have hposSet : 0 < (balancedNegHeights f w r t ∩ Set.Iic a).encard :=
      Set.encard_pos.mpr ⟨a, hmemT, le_rfl⟩
    rw [hcountT] at hposSet
    exact_mod_cast hposSet
  have hfinVA : (balancedNegHeights f w r v ∩ Set.Iic a).Finite :=
    finite_balancedNegHeights_inter_Iic f hf w r hvFragA
  have hsetVA : (balancedNegHeights f w r v ∩ Set.Iic a).Nonempty := by
    exact Set.encard_pos.mp (by rw [hcountVAtA]; exact Nat.cast_pos.mpr hposK)
  let F := hfinVA.toFinset
  have hFne : F.Nonempty := by simpa [F] using hsetVA
  let d := F.min' hFne
  have hdMem : d ∈ balancedNegHeights f w r v ∩ Set.Iic a := by
    simpa [F] using (Finset.min'_mem F hFne)
  have hdA : d ≤ a := hdMem.2
  have hminLower : (d : EReal) ≤ nthBalancedNegHeight f w r v k := by
    unfold nthBalancedNegHeight
    apply le_iInf
    intro h
    apply le_iInf
    intro hq
    by_contra hlt
    have hsetEmpty : (balancedNegHeights f w r v ∩ Set.Iic h) = ∅ := by
      ext x
      constructor
      · rintro ⟨hxS, hxh⟩
        have hhd : h < d := EReal.coe_lt_coe_iff.mp (lt_of_not_ge hlt)
        have hxA : x ∈ F := by
          simpa [F] using hfinVA.mem_toFinset.mpr
            ⟨hxS, le_trans hxh (le_trans (le_of_lt hhd) hdA)⟩
        have hdx : d ≤ x := Finset.min'_le F x hxA
        exact (not_le_of_gt hhd) (le_trans hdx hxh)
      · simp
    change (k : ℕ∞) ≤ (balancedNegHeights f w r v ∩ Set.Iic h).encard at hq
    rw [hsetEmpty] at hq
    exact (not_le_of_gt (by exact_mod_cast hposK : (0 : ℕ∞) < k)) (by simpa using hq)
  have hnotBotV : nthBalancedNegHeight f w r v k ≠ ⊥ := by
    intro hbot
    rw [hbot] at hminLower
    exact (not_le_of_gt (EReal.bot_lt_coe d)) hminLower
  have hnotTopV : nthBalancedNegHeight f w r v k ≠ ⊤ := by
    intro htop
    rw [htop] at hleVA
    exact (not_le_of_gt (EReal.coe_lt_top a)) hleVA
  let b := (nthBalancedNegHeight f w r v k).toReal
  have hbE : nthBalancedNegHeight f w r v k = (b : EReal) := by
    dsimp [b]
    exact (EReal.coe_toReal hnotTopV hnotBotV).symm
  have hdb : d ≤ b := by
    have hdbE : (d : EReal) ≤ (b : EReal) := by rw [← hbE]; exact hminLower
    exact EReal.coe_le_coe_iff.mp hdbE
  have hba : b ≤ a := by
    have hbaE : (b : EReal) ≤ (a : EReal) := by rw [← hbE]; exact hleVA
    exact EReal.coe_le_coe_iff.mp hbaE
  have hfragVb : v ∈ excursionFragment f b := by
    exact ⟨hvFragA.1, lt_of_le_of_lt hba hvFragA.2⟩
  have hnthV := nthBalancedNegHeight_eq_coe f hf w r hbE hfragVb
  have hcountV := hnthV.2
  have hsetB : balancedNegHeights f w r v ∩ Set.Iic b =
        balancedNegHeights f w r t ∩ Set.Iic b := by
      ext x
      constructor
      · rintro ⟨hxS, hxb⟩
        have hxa : x ≤ a := le_trans hxb hba
        have hxt : x ∈ balancedNegHeights f w r t ∩ Set.Iic a := by
          rw [← hsets]
          exact ⟨hxS, hxa⟩
        exact ⟨hxt.1, hxb⟩
      · rintro ⟨hxS, hxb⟩
        have hxa : x ≤ a := le_trans hxb hba
        have hxv : x ∈ balancedNegHeights f w r v ∩ Set.Iic a := by
          rw [hsets]
          exact ⟨hxS, hxa⟩
        exact ⟨hxv.1, hxb⟩
  have hqualTAtB : (k : ℕ∞) ≤ (balancedNegHeights f w r t ∩ Set.Iic b).encard := by
    rw [← hsetB, hcountV]
  have hleTB : nthBalancedNegHeight f w r t k ≤ (b : EReal) := by
    unfold nthBalancedNegHeight
    exact iInf_le_of_le b (iInf_le_of_le hqualTAtB le_rfl)
  have hleAT : a ≤ b := by
    have hleATE : (a : EReal) ≤ (b : EReal) := by rw [← haE]; exact hleTB
    exact EReal.coe_le_coe_iff.mp hleATE
  have hab : a = b := le_antisymm hleAT hba
  calc
    nthBalancedNegHeight f w r v k = (b : EReal) := hbE
    _ = (a : EReal) := by rw [hab]
    _ = nthBalancedNegHeight f w r t k := haE.symm

end LISPowerLaw.Proofs.BalancedCells

end
