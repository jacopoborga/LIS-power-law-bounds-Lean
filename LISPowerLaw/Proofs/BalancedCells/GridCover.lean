module

public import Mathlib
public import LISPowerLaw.Frozen.D110_gridCell

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

def gridIndicesMeeting (ε : Set.Ioi (0 : ℝ)) (S : Set I) : Set ℕ :=
  {k | (gridCell ε k ∩ S).Nonempty}

theorem volume_ordConnected_eq_interval {C : Set I} (hC : C.Nonempty)
    (hconn : C.OrdConnected) :
    volume C = ENNReal.ofReal (((sSup C : I) : ℝ) - ((sInf C : I) : ℝ)) := by
  let a : I := sInf C
  let b : I := sSup C
  have hab : a ≤ b := le_trans (sInf_le hC.some_mem) (le_sSup hC.some_mem)
  have hbound : C ⊆ Set.Icc a b := by
    intro x hx
    exact ⟨sInf_le hx, le_sSup hx⟩
  have hinner : Set.Ioo a b ⊆ C := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := (sInf_lt_iff (s := C)).1 hy.1
    obtain ⟨z, hz, hyz⟩ := (lt_sSup_iff (s := C)).1 hy.2
    exact hconn.out hx hz (Set.mem_Icc.mpr ⟨le_of_lt hxy, le_of_lt hyz⟩)
  have hvolIoo : volume (Set.Ioo a b) =
      ENNReal.ofReal ((b : ℝ) - (a : ℝ)) := by
    exact unitInterval.volume_Ioo a b
  have hvolIcc : volume (Set.Icc a b) =
      ENNReal.ofReal ((b : ℝ) - (a : ℝ)) := by
    exact unitInterval.volume_Icc a b
  apply le_antisymm
  · exact (measure_mono hbound).trans_eq hvolIcc
  · calc
      ENNReal.ofReal ((b : ℝ) - (a : ℝ)) = volume (Set.Ioo a b) := hvolIoo.symm
      _ ≤ volume C := measure_mono hinner

theorem finite_gridIndicesMeeting_ordConnected (ε : Set.Ioi (0 : ℝ))
    (C : Set I) (_hconn : C.OrdConnected) : (gridIndicesMeeting ε C).Finite := by
  classical
  by_cases hC : C.Nonempty
  · let a : I := sInf C
    let b : I := sSup C
    have hab : a ≤ b := le_trans (sInf_le hC.some_mem) (le_sSup hC.some_mem)
    have hbound : C ⊆ Set.Icc a b := by
      intro x hx
      exact ⟨sInf_le hx, le_sSup hx⟩
    let lo : ℕ := ⌊(a : ℝ) / (ε : ℝ)⌋₊
    let hi : ℕ := ⌊(b : ℝ) / (ε : ℝ)⌋₊
    have hsubset : gridIndicesMeeting ε C ⊆ Set.Icc lo hi := by
      intro k hk
      obtain ⟨x, hx⟩ := hk
      rcases hx with ⟨⟨hkl, hku⟩, hxC⟩
      have hax : a ≤ x := (hbound hxC).1
      have hxb : x ≤ b := (hbound hxC).2
      have hεpos : 0 < (ε : ℝ) := ε.2
      have hleft : ((a : ℝ) / (ε : ℝ)) < (k : ℝ) + 1 := by
        apply (div_lt_iff₀ hεpos).2
        have hxu : (x : ℝ) < ((k : ℝ) + 1) * (ε : ℝ) := hku
        have haxR : (a : ℝ) ≤ (x : ℝ) := by exact_mod_cast hax
        nlinarith
      have haq : 0 ≤ (a : ℝ) / (ε : ℝ) :=
        div_nonneg (by exact_mod_cast a.property.1) ε.2.le
      have hlo : lo ≤ k := by
        dsimp [lo]
        have hleft' : (a : ℝ) / (ε : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hleft
        have hfloor : ⌊(a : ℝ) / (ε : ℝ)⌋₊ < k + 1 := (Nat.floor_lt haq).2 hleft'
        omega
      have hright : (k : ℝ) ≤ (b : ℝ) / (ε : ℝ) := by
        apply (le_div_iff₀ hεpos).2
        have hklR : (k : ℝ) * (ε : ℝ) ≤ (x : ℝ) := hkl
        have hxbR : (x : ℝ) ≤ (b : ℝ) := by exact_mod_cast hxb
        linarith
      have hbq : 0 ≤ (b : ℝ) / (ε : ℝ) :=
        div_nonneg (by exact_mod_cast b.property.1) ε.2.le
      have hhi : k ≤ hi := by
        dsimp [hi]
        exact (Nat.le_floor_iff hbq).2 hright
      exact ⟨hlo, hhi⟩
    exact (Set.finite_Icc lo hi).subset hsubset
  · have hempty : C = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => hC ⟨x, hx⟩
    simp [gridIndicesMeeting, hempty]

theorem ncard_gridIndicesMeeting_ordConnected_le (ε : Set.Ioi (0 : ℝ))
    (C : Set I) (hconn : C.OrdConnected) :
    ((gridIndicesMeeting ε C).ncard : ℝ) ≤
      (volume C).toReal / (ε : ℝ) + 2 := by
  classical
  by_cases hC : C.Nonempty
  · let a : I := sInf C
    let b : I := sSup C
    have hab : a ≤ b := le_trans (sInf_le hC.some_mem) (le_sSup hC.some_mem)
    have haq : 0 ≤ (a : ℝ) / (ε : ℝ) := div_nonneg (by exact_mod_cast a.property.1) ε.2.le
    have hbq : 0 ≤ (b : ℝ) / (ε : ℝ) := div_nonneg (by exact_mod_cast b.property.1) ε.2.le
    have hbound : C ⊆ Set.Icc a b := by
      intro x hx
      exact ⟨sInf_le hx, le_sSup hx⟩
    let lo : ℕ := ⌊(a : ℝ) / (ε : ℝ)⌋₊
    let hi : ℕ := ⌊(b : ℝ) / (ε : ℝ)⌋₊
    have hsubset : gridIndicesMeeting ε C ⊆ Set.Icc lo hi := by
      intro k hk
      obtain ⟨x, hx⟩ := hk
      rcases hx with ⟨⟨hkl, hku⟩, hxC⟩
      have hax : a ≤ x := (hbound hxC).1
      have hxb : x ≤ b := (hbound hxC).2
      have hεpos : 0 < (ε : ℝ) := ε.2
      have hleft : ((a : ℝ) / (ε : ℝ)) < (k : ℝ) + 1 := by
        apply (div_lt_iff₀ hεpos).2
        have hxu : (x : ℝ) < ((k : ℝ) + 1) * (ε : ℝ) := hku
        have haxR : (a : ℝ) ≤ (x : ℝ) := by exact_mod_cast hax
        nlinarith
      have hlo : lo ≤ k := by
        dsimp [lo]
        have hleft' : (a : ℝ) / (ε : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hleft
        have hfloor : ⌊(a : ℝ) / (ε : ℝ)⌋₊ < k + 1 :=
          (Nat.floor_lt haq).2 hleft'
        omega
      have hright : (k : ℝ) ≤ (b : ℝ) / (ε : ℝ) := by
        apply (le_div_iff₀ hεpos).2
        have hklR : (k : ℝ) * (ε : ℝ) ≤ (x : ℝ) := hkl
        have hxbR : (x : ℝ) ≤ (b : ℝ) := by exact_mod_cast hxb
        linarith
      have hhi : k ≤ hi := by
        dsimp [hi]
        exact (Nat.le_floor_iff hbq).2 hright
      exact ⟨hlo, hhi⟩
    have hfin : (gridIndicesMeeting ε C).Finite := (Set.finite_Icc lo hi).subset hsubset
    have hcard := Set.ncard_le_ncard hsubset (Set.finite_Icc lo hi)
    rw [Set.ncard_Icc_nat] at hcard
    have hlohi : lo ≤ hi := by
      dsimp [lo, hi]
      exact Nat.floor_mono (div_le_div_of_nonneg_right (by exact_mod_cast hab) ε.2.le)
    have hcast : ((hi + 1 - lo : ℕ) : ℝ) = (hi : ℝ) - lo + 1 := by
      have hn : hi + 1 - lo = hi - lo + 1 := by omega
      exact_mod_cast hn
    have hlo_bound : (a : ℝ) / (ε : ℝ) < (lo : ℝ) + 1 := by
      dsimp [lo]
      exact Nat.lt_floor_add_one ((a : ℝ) / (ε : ℝ))
    have hhi_bound : (hi : ℝ) ≤ (b : ℝ) / (ε : ℝ) := by
      dsimp [hi]
      exact Nat.floor_le hbq
    have hlen : (volume C).toReal = (b : ℝ) - (a : ℝ) := by
      rw [volume_ordConnected_eq_interval hC hconn]
      exact ENNReal.toReal_ofReal (sub_nonneg.mpr (by exact_mod_cast hab))
    have hcardR : ((gridIndicesMeeting ε C).ncard : ℝ) ≤
        (hi : ℝ) - lo + 1 := by
      calc
        _ ≤ ((hi + 1 - lo : ℕ) : ℝ) := by exact_mod_cast hcard
        _ = (hi : ℝ) - lo + 1 := hcast
    have hεpos : 0 < (ε : ℝ) := ε.2
    have hdiv : ((b : ℝ) - (a : ℝ)) / (ε : ℝ) =
        (b : ℝ) / (ε : ℝ) - (a : ℝ) / (ε : ℝ) := by rw [sub_div]
    rw [hlen]
    nlinarith [hcardR, hcast, hlo_bound, hhi_bound, hdiv]
  · have hempty : C = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => hC ⟨x, hx⟩
    simp [gridIndicesMeeting, hempty]

theorem grid_cover_lemma (ε : Set.Ioi (0 : ℝ)) (𝒞 : Set (Set I)) (h𝒞 : 𝒞.Finite)
    (hconn : ∀ C ∈ 𝒞, C.OrdConnected) (hdisj : 𝒞.PairwiseDisjoint id) :
    ((Set.ncard {k : ℕ | (gridCell ε k ∩ ⋃₀ 𝒞).Nonempty} : ℕ) : ℝ) ≤
      2 * ((Set.ncard {C ∈ 𝒞 | (volume C).toReal < (ε : ℝ)} : ℕ) : ℝ) +
        3 * (volume (⋃₀ 𝒞)).toReal / (ε : ℝ) := by
  classical
  let F := h𝒞.toFinset
  let K : Set I → Set ℕ := fun C => gridIndicesMeeting ε C
  let small : Finset (Set I) := F.filter fun C => (volume C).toReal < (ε : ℝ)
  have hfinite (C : Set I) (hC : C ∈ F) : (K C).Finite := by
    apply finite_gridIndicesMeeting_ordConnected
    exact hconn C (by simpa [F] using hC)
  have hpoint (C : Set I) (hC : C ∈ F) :
      ((K C).ncard : ℝ) ≤
        2 * (if (volume C).toReal < (ε : ℝ) then 1 else 0) +
          3 * (volume C).toReal / (ε : ℝ) := by
    have hcount := ncard_gridIndicesMeeting_ordConnected_le ε C
      (hconn C (by simpa [F] using hC))
    by_cases hs : (volume C).toReal < (ε : ℝ)
    · have hsmall : ((K C).ncard : ℝ) < 3 := by
        have hratio : (volume C).toReal / (ε : ℝ) < 1 :=
          (div_lt_iff₀ ε.2).2 (by simpa using hs)
        linarith [hcount, hratio]
      have hnat : (K C).ncard < 3 := by exact_mod_cast hsmall
      have hleN : (K C).ncard ≤ 2 := by omega
      have hle : ((K C).ncard : ℝ) ≤ 2 := by exact_mod_cast hleN
      have hnonneg : 0 ≤ 3 * (volume C).toReal / (ε : ℝ) :=
        div_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) ε.2.le
      simpa [hs] using le_trans hle (le_add_of_nonneg_right hnonneg)
    · have hlarge : (ε : ℝ) ≤ (volume C).toReal := le_of_not_gt hs
      have hratio : 1 ≤ (volume C).toReal / (ε : ℝ) :=
        (le_div_iff₀ ε.2).2 (by simpa using hlarge)
      have hle : ((K C).ncard : ℝ) ≤ 3 * (volume C).toReal / (ε : ℝ) := by
        calc
          ((K C).ncard : ℝ) ≤ (volume C).toReal / (ε : ℝ) + 2 := hcount
          _ ≤ 3 * (volume C).toReal / (ε : ℝ) := by
            have hmul : (volume C).toReal / (ε : ℝ) + 2 ≤
                (volume C).toReal / (ε : ℝ) +
                  2 * ((volume C).toReal / (ε : ℝ)) := by linarith [hratio]
            calc
              _ ≤ (volume C).toReal / (ε : ℝ) +
                    2 * ((volume C).toReal / (ε : ℝ)) := hmul
              _ = 3 * (volume C).toReal / (ε : ℝ) := by ring
      simpa [hs] using hle
  have hKunion :
      {k : ℕ | (gridCell ε k ∩ ⋃₀ 𝒞).Nonempty} = ⋃ C ∈ F, K C := by
    ext k
    change (gridCell ε k ∩ ⋃₀ 𝒞).Nonempty ↔ k ∈ ⋃ C ∈ F, K C
    simp only [Set.mem_iUnion, K, gridIndicesMeeting, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hxGrid, hxUnion⟩⟩
      obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp hxUnion
      exact ⟨C, by simpa [F] using hC, ⟨x, ⟨hxGrid, hxC⟩⟩⟩
    · rintro ⟨C, hC, x, hxGrid, hxC⟩
      refine ⟨x, ⟨hxGrid, ?_⟩⟩
      exact Set.mem_sUnion.mpr ⟨C, by simpa [F] using hC, hxC⟩
  have hcard := F.set_ncard_biUnion_le K
  have hsum :
      ((⋃ C ∈ F, K C).ncard : ℝ) ≤
        ∑ C ∈ F, (2 * (if (volume C).toReal < (ε : ℝ) then 1 else 0) +
          3 * (volume C).toReal / (ε : ℝ)) := by
    calc
      ((⋃ C ∈ F, K C).ncard : ℝ) ≤ ∑ C ∈ F, ((K C).ncard : ℝ) := by exact_mod_cast hcard
      _ ≤ ∑ C ∈ F, (2 * (if (volume C).toReal < (ε : ℝ) then 1 else 0) +
          3 * (volume C).toReal / (ε : ℝ)) := by
        apply Finset.sum_le_sum
        intro C hC
        exact hpoint C hC
  have hsum_eq :
      (∑ C ∈ F, (2 * (if (volume C).toReal < (ε : ℝ) then 1 else 0) +
          3 * (volume C).toReal / (ε : ℝ))) =
        2 * (small.card : ℝ) +
          3 * (∑ C ∈ F, (volume C).toReal) / (ε : ℝ) := by
    rw [Finset.sum_add_distrib]
    have hsmall :
        (∑ C ∈ F, (2 * (if (volume C).toReal < (ε : ℝ) then 1 else 0))) =
          2 * (small.card : ℝ) := by
      calc
        _ = ∑ C ∈ F, (if (volume C).toReal < (ε : ℝ) then (2 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro C hC
          by_cases hs : (volume C).toReal < (ε : ℝ) <;> simp [hs]
        _ = 2 * (small.card : ℝ) := by
          rw [← Finset.sum_filter]
          simp [small]
          ring
    have hlarge :
        (∑ C ∈ F, (3 * (volume C).toReal / (ε : ℝ))) =
          3 * (∑ C ∈ F, (volume C).toReal) / (ε : ℝ) := by
      calc
        _ = (∑ C ∈ F, (3 * (volume C).toReal)) / (ε : ℝ) := by
          rw [← Finset.sum_div]
        _ = 3 * (∑ C ∈ F, (volume C).toReal) / (ε : ℝ) := by
          rw [Finset.mul_sum]
    rw [hsmall, hlarge]
  have hmeasure : volume (⋃ C ∈ F, C) = ∑ C ∈ F, volume C := by
    apply measure_biUnion_finset
    · intro C hC D hD hCD
      exact hdisj (by simpa [F] using hC) (by simpa [F] using hD) hCD
    · intro C hC
      exact (hconn C (by simpa [F] using hC)).measurableSet
  have hFunion : (⋃ C ∈ F, C) = ⋃₀ 𝒞 := by
    ext x
    simp [F, Set.mem_sUnion]
  have hvolsum : (∑ C ∈ F, (volume C).toReal) = (volume (⋃₀ 𝒞)).toReal := by
    rw [← hFunion, hmeasure, ENNReal.toReal_sum (by
      intro C hC
      exact measure_ne_top _ _)]
  have hsmallcard :
      (Set.ncard {C ∈ 𝒞 | (volume C).toReal < (ε : ℝ)} : ℝ) = (small.card : ℝ) := by
    have hfin : {C ∈ 𝒞 | (volume C).toReal < (ε : ℝ)}.Finite := by
      exact h𝒞.subset (by intro C hC; exact hC.1)
    have hcard' : ({C ∈ 𝒞 | (volume C).toReal < (ε : ℝ)}).ncard = small.card := by
      rw [Set.ncard_eq_toFinset_card _ hfin]
      congr 1
      ext C
      simp [small, F, Set.Finite.mem_toFinset]
    exact_mod_cast hcard'
  rw [← hKunion, hsum_eq, ← hsmallcard, hvolsum] at hsum
  exact hsum

end LISPowerLaw.Proofs.BalancedCells

end
