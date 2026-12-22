module

public import Mathlib
public import LISPowerLaw.Frozen.D105_nthBalancedNegHeight
public import LISPowerLaw.Proofs.BalancedCells.Geometry

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem nthBalancedNegHeight_eq_coe (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign)
    (r : Set.Ioo (1 / 2 : ℝ) 1) {t : I} {k : ℕ} {b : ℝ}
    (hb : nthBalancedNegHeight f w r t k = (b : EReal))
    (hbt : t ∈ excursionFragment f b) :
    b ∈ balancedNegHeights f w r t ∧
      (balancedNegHeights f w r t ∩ Set.Iic b).encard = k := by
  classical
  let S : Set ℝ := balancedNegHeights f w r t
  let Q : ℝ → Prop := fun h => (k : ℕ∞) ≤ (S ∩ Set.Iic h).encard
  have hfinB : (S ∩ Set.Iic b).Finite := by
    exact finite_balancedNegHeights_inter_Iic f hf w r hbt
  let g := (b + f t) / 2
  have hbg : b < g := by dsimp [g]; linarith [hbt.2]
  have hgt : g < f t := by dsimp [g]; linarith [hbt.2]
  have htG : t ∈ excursionFragment f g := ⟨hbt.1, hgt⟩
  have hfinG : (S ∩ Set.Iic g).Finite := by
    exact finite_balancedNegHeights_inter_Iic f hf w r htG
  have hfinBelow (h : ℝ) (hh : h ≤ g) : (S ∩ Set.Iic h).Finite :=
    hfinG.subset (by intro x hx; exact ⟨hx.1, le_trans hx.2 hh⟩)
  have hqual_card (h : ℝ) (hh : h ≤ g) :
      Q h ↔ k ≤ (S ∩ Set.Iic h).ncard := by
    have henc := (hfinBelow h hh).encard_eq_coe
    change (k : ℕ∞) ≤ (S ∩ Set.Iic h).encard ↔ _
    rw [henc]
    exact_mod_cast (show (k : ℕ) ≤ (S ∩ Set.Iic h).ncard ↔ _ from Iff.rfl)
  have hthreshold_le : ∀ h, Q h → b ≤ h := by
    intro h hh
    have hi : nthBalancedNegHeight f w r t k ≤ (h : EReal) := by
      unfold nthBalancedNegHeight
      exact iInf_le_of_le h (iInf_le_of_le hh le_rfl)
    rw [hb] at hi
    exact EReal.coe_le_coe_iff.mp hi
  have happrox (c : ℝ) (hbc : b < c) (hcg : c < g) : ∃ h, Q h ∧ h < c := by
    by_contra hno
    have hc : (c : EReal) ≤ nthBalancedNegHeight f w r t k := by
      unfold nthBalancedNegHeight
      apply le_iInf
      intro h
      apply le_iInf
      intro hh
      have hnot : ¬ h < c := by
        intro hlt
        exact hno ⟨h, hh, hlt⟩
      exact EReal.coe_le_coe_iff.mpr (le_of_not_gt hnot)
    rw [hb] at hc
    exact (not_le_of_gt (EReal.coe_lt_coe_iff.mpr hbc)) hc
  let B : Set ℝ := S ∩ Set.Iic g ∩ Set.Ioi b
  have hBfinite : B.Finite := hfinG.subset (by
    intro x hx
    exact ⟨hx.1.1, hx.1.2⟩)
  have hnear : ∃ c, b < c ∧ c < g ∧ S ∩ Set.Iic c = S ∩ Set.Iic b := by
    by_cases hBne : B.Nonempty
    · let F := hBfinite.toFinset
      have hFne : F.Nonempty := by simpa [F] using hBne
      let a := F.min' hFne
      have haB : a ∈ B := by
        have hmem : a ∈ F := Finset.min'_mem _ _
        simpa [F] using hmem
      have haB' : (a ∈ S ∧ a ≤ g) ∧ b < a := by simpa [B] using haB
      have hag : a ≤ g := haB'.1.2
      let c := (b + a) / 2
      have hba : b < a := haB'.2
      have hbc : b < c := by dsimp [c]; linarith
      have hca : c < a := by dsimp [c]; linarith
      have hcg : c < g := by dsimp [c]; nlinarith [hag, hbg]
      refine ⟨c, hbc, hcg, ?_⟩
      ext x
      constructor
      · rintro ⟨hxS, hxc⟩
        by_contra hxb
        have hnotle : ¬ x ≤ b := by
          intro hle
          exact hxb ⟨hxS, hle⟩
        have hxB : x ∈ B := by
          apply And.intro
          · exact ⟨hxS, le_trans hxc hcg.le⟩
          · exact not_le.mp hnotle
        have hxF : x ∈ F := by simpa [F] using hBfinite.mem_toFinset.mpr hxB
        have halex : a ≤ x := Finset.min'_le _ _ hxF
        exact (not_le_of_gt hca) (le_trans halex hxc)
      · rintro ⟨hxS, hxb⟩
        exact ⟨hxS, le_trans hxb hbc.le⟩
    · let c := (b + g) / 2
      have hbc : b < c := by dsimp [c]; linarith
      have hcg : c < g := by dsimp [c]; linarith
      have hBempty : B = ∅ := Set.not_nonempty_iff_eq_empty.mp hBne
      refine ⟨c, hbc, hcg, ?_⟩
      ext x
      constructor
      · rintro ⟨hxS, hxc⟩
        by_contra hxb
        have hnotle : ¬ x ≤ b := by
          intro hle
          exact hxb ⟨hxS, hle⟩
        have hxB : x ∈ B := by
          apply And.intro
          · exact ⟨hxS, le_trans hxc hcg.le⟩
          · exact not_le.mp hnotle
        rw [hBempty] at hxB
        exact hxB
      · rintro ⟨hxS, hxb⟩
        exact ⟨hxS, le_trans hxb hbc.le⟩
  obtain ⟨c, hbc, hcg, hsets⟩ := hnear
  have hqualc : Q c := by
    obtain ⟨h, hq, hhc⟩ := happrox c hbc hcg
    have hsub : S ∩ Set.Iic h ⊆ S ∩ Set.Iic c := by
      intro x hx
      exact ⟨hx.1, le_trans hx.2 hhc.le⟩
    exact le_trans hq (Set.encard_mono hsub)
  have hge : k ≤ (S ∩ Set.Iic b).ncard := by
    have hqcard := (hqual_card c hcg.le).mp hqualc
    rwa [hsets] at hqcard
  let L : Set ℝ := S ∩ Set.Iio b
  let E : Set ℝ := S ∩ Set.Iic b
  have hL : L.Finite := hfinB.subset (by
      intro x hx
      exact ⟨hx.1, le_of_lt hx.2⟩)
  let H := hL.toFinset
  have hbelow : ∃ h, h < b ∧ E ∩ Set.Iic h = L := by
    by_cases hH : H.Nonempty
    · let d := H.max' hH
      have hdL : d ∈ L := by simpa [H] using (Finset.max'_mem H hH)
      have hdb : d < b := by simpa [L] using hdL.2
      let h := (d + b) / 2
      have hhbLocal : h < b := by dsimp [h]; nlinarith [hdb]
      refine ⟨h, ?_, ?_⟩
      · exact hhbLocal
      · ext x
        constructor
        · rintro ⟨⟨hxS, hxb⟩, hxh⟩
          change x ≤ b at hxb
          change x ≤ h at hxh
          exact ⟨hxS, lt_of_le_of_lt hxh hhbLocal⟩
        · rintro ⟨hxS, hxb⟩
          have hxH : x ∈ H := by
            have hxL : x ∈ L := ⟨hxS, hxb⟩
            simpa [H] using hL.mem_toFinset.mpr hxL
          change x < b at hxb
          have hxd : x ≤ d := Finset.le_max' H x hxH
          have hdh : d ≤ h := by dsimp [h]; linarith
          exact ⟨⟨hxS, le_of_lt hxb⟩, le_trans hxd hdh⟩
    · have hLempty : L = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hxH : x ∈ H := by simpa [H] using hL.mem_toFinset.mpr hx
        exact hH ⟨x, hxH⟩
      refine ⟨b - 1, by linarith, ?_⟩
      have hset : E ∩ Set.Iic (b - 1) = ∅ := by
        ext x
        constructor
        · rintro ⟨hxE, hxb⟩
          change x ≤ b - 1 at hxb
          have hxlt : x < b := by linarith
          have hxL : x ∈ L := ⟨hxE.1, hxlt⟩
          rw [hLempty] at hxL
          exact hxL
        · simp
      simpa [hLempty] using hset
  obtain ⟨h, hhb, hseth⟩ := hbelow
  have hnotQ : ¬ Q h := by
    intro hq
    exact (not_le_of_gt hhb) (hthreshold_le h hq)
  have hltcard : L.ncard < k := by
    have hqiff := hqual_card h (le_trans hhb.le hbg.le)
    have hnotnat : ¬ k ≤ (S ∩ Set.Iic h).ncard := by
      intro hn
      exact hnotQ (hqiff.mpr hn)
    have hnL : (S ∩ Set.Iic h).ncard = L.ncard := by
      calc
        (S ∩ Set.Iic h).ncard = (E ∩ Set.Iic h).ncard := by
          congr 1
          ext x
          simp only [E, Set.mem_inter_iff, Set.mem_Iic]
          constructor
          · rintro ⟨hxS, hxh⟩
            exact ⟨⟨hxS, le_of_lt (lt_of_le_of_lt hxh hhb)⟩, hxh⟩
          · rintro ⟨⟨hxS, _⟩, hxh⟩
            exact ⟨hxS, hxh⟩
        _ = L.ncard := congrArg Set.ncard hseth
    rw [hnL] at hnotnat
    exact Nat.lt_of_not_ge hnotnat
  have hmem : b ∈ S := by
    by_contra hnot
    have hEeqL : E = L := by
      ext x
      constructor
      · rintro ⟨hxS, hxb⟩
        change x ≤ b at hxb
        have hne : x ≠ b := by
          intro heq
          apply hnot
          simpa [heq] using hxS
        exact ⟨hxS, lt_of_le_of_ne hxb hne⟩
      · rintro ⟨hxS, hxb⟩
        change x < b at hxb
        exact ⟨hxS, le_of_lt hxb⟩
    change k ≤ E.ncard at hge
    rw [hEeqL] at hge
    exact (not_lt_of_ge hge) hltcard
  have hcardNat : E.ncard = k := by
    have hEeq : E = insert b L := by
      ext x
      constructor
      · rintro ⟨hxS, hxb⟩
        change x ≤ b at hxb
        rcases lt_or_eq_of_le hxb with hlt | heq
        · exact Or.inr ⟨hxS, hlt⟩
        · exact Or.inl heq
      · rintro (heq | hx)
        · subst x
          exact ⟨hmem, le_rfl⟩
        · exact ⟨hx.1, le_of_lt hx.2⟩
    change k ≤ E.ncard at hge
    rw [hEeq, Set.ncard_insert_of_notMem (a := b) (s := L) (by simp [L]) hL] at hge
    rw [hEeq, Set.ncard_insert_of_notMem (a := b) (s := L) (by simp [L]) hL]
    exact Nat.le_antisymm (Nat.succ_le_of_lt hltcard) hge
  have hcard : E.encard = k := by
    rw [← hfinB.cast_ncard_eq]
    exact_mod_cast hcardNat
  exact ⟨hmem, hcard⟩

end LISPowerLaw.Proofs.BalancedCells

end
