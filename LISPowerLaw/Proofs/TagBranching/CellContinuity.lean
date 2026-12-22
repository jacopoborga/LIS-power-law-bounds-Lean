module

public import LISPowerLaw.Proofs.TagBranching.CellGeometry

/-! Monotonicity and right continuity of the open level cell as the cutoff decreases. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Raising the level can only shrink the component containing the tag. -/
theorem cellOf_mono_level (e : C(I, ℝ)) (t : I) {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂) :
    cellOf e t h₂ ⊆ cellOf e t h₁ := by
  apply connectedComponentIn_mono
  intro u hu
  exact ⟨hu.1, hh.trans_lt hu.2⟩

/-- A cell at level `h` is the increasing union of its cells at all strictly larger levels
below the tagged height. This is the set-valued right-continuity needed for level approximation. -/
theorem cellOf_eq_iUnion_strictIntermediateLevels (e : C(I, ℝ)) (t : I) (h : ℝ)
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    cellOf e t h = ⋃ k ∈ Set.Ioo h (e t), cellOf e t k := by
  ext x
  constructor
  · intro hx
    have hseg : Set.Icc (min t x) (max t x) ⊆ cellOf e t h := by
      apply isPreconnected_connectedComponentIn.Icc_subset
      · rcases le_total t x with htx | hxt
        · simpa [cellOf, min_eq_left htx] using mem_cellOf_self ht hh
        · simpa [cellOf, min_eq_right hxt] using hx
      · rcases le_total t x with htx | hxt
        · simpa [cellOf, max_eq_right htx] using hx
        · simpa [cellOf, max_eq_left hxt] using mem_cellOf_self ht hh
    have hstrict : ∀ z ∈ Set.Icc (min t x) (max t x), h < e z := by
      intro z hz
      exact (cellOf_subset_superlevel e t h (hseg hz)).2
    have hcompact : IsCompact (Set.Icc (min t x) (max t x)) := isCompact_Icc
    obtain ⟨m, hm, hmle⟩ := hcompact.exists_forall_le' e.continuous.continuousOn hstrict
    let k : ℝ := (h + m) / 2
    have hhk : h < k := by dsimp [k]; linarith
    have hkm : k < m := by dsimp [k]; linarith
    have hkt : k < e t := lt_of_lt_of_le hkm (hmle t (by
      exact ⟨min_le_left _ _, le_max_left _ _⟩))
    have hsegk : Set.Icc (min t x) (max t x) ⊆
        {z : I | z ∈ Set.Ioo (0 : I) 1 ∧ k < e z} := by
      intro z hz
      have hzcell := hseg hz
      exact ⟨(cellOf_subset_superlevel e t h hzcell).1,
        lt_of_lt_of_le hkm (hmle z hz)⟩
    have hxt : x ∈ Set.Icc (min t x) (max t x) :=
      ⟨min_le_right _ _, le_max_right _ _⟩
    apply Set.mem_iUnion.mpr
    refine ⟨k, Set.mem_iUnion.mpr ?_⟩
    exact ⟨⟨hhk, hkt⟩,
      isPreconnected_Icc.subset_connectedComponentIn
        (by exact ⟨min_le_left _ _, le_max_left _ _⟩) hsegk hxt⟩
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨k, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨hk, hxk⟩
    exact (cellOf_mono_level e t (le_of_lt hk.1)) hxk

/-- The corresponding cell endpoints move monotonically with the cutoff. -/
theorem cell_endpoints_mono_level (e : C(I, ℝ)) (t : I) {h₁ h₂ : ℝ}
    (hh : h₁ ≤ h₂) :
    cellLo e t h₁ ≤ cellLo e t h₂ ∧ cellHi e t h₂ ≤ cellHi e t h₁ := by
  have hcell : cellOf e t h₂ ⊆ cellOf e t h₁ := cellOf_mono_level e t hh
  constructor
  · change ((sInf (cellOf e t h₁) : I) : ℝ) ≤
      ((sInf (cellOf e t h₂) : I) : ℝ)
    exact_mod_cast sInf_le_sInf hcell
  · change ((sSup (cellOf e t h₂) : I) : ℝ) ≤
      ((sSup (cellOf e t h₁) : I) : ℝ)
    exact_mod_cast sSup_le_sSup hcell

/-- For a strictly positive interior path, the zero-level component is the whole open interval. -/
theorem cellOf_zero_eq_Ioo (e : C(I, ℝ)) (t : I)
    (ht : t ∈ Set.Ioo (0 : I) 1)
    (hpos : ∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < e u) :
    cellOf e t 0 = Set.Ioo (0 : I) 1 := by
  have hset : {u : I | u ∈ Set.Ioo (0 : I) 1 ∧ (0 : ℝ) < e u} =
      Set.Ioo (0 : I) 1 := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
    constructor
    · exact fun hu => hu.1
    · intro hu
      exact ⟨hu, hpos u ⟨hu.1, hu.2⟩⟩
  rw [cellOf, hset]
  apply Set.Subset.antisymm
  · exact connectedComponentIn_subset _ _
  · exact isPreconnected_Ioo.subset_connectedComponentIn ht subset_rfl

/-- At zero cutoff, a positive path has the full unit-interval endpoints. -/
theorem cell_endpoints_zero_eq_unit (e : C(I, ℝ)) (t : I)
    (ht : t ∈ Set.Ioo (0 : I) 1)
    (hpos : ∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < e u) :
    cellLo e t 0 = 0 ∧ cellHi e t 0 = 1 := by
  have hInf : sInf (Set.Ioo (0 : I) 1) = 0 := csInf_Ioo (by norm_num)
  have hSup : sSup (Set.Ioo (0 : I) 1) = 1 := csSup_Ioo (by norm_num)
  simp [cellLo, cellHi, cellOf_zero_eq_Ioo e t ht hpos, hInf, hSup]
/-- As the level decreases to an alive level, the left endpoint converges to the endpoint of
that level's cell. -/
theorem tendsto_cellLo_from_above (e : C(I, ℝ)) (t : I) (h : ℝ)
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    Tendsto (fun k : ℝ => cellLo e t k) (𝓝[>] h) (𝓝 (cellLo e t h)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with k hk
    have hmono := (cell_endpoints_mono_level e t (le_of_lt hk)).1
    exact lt_of_lt_of_le ha hmono
  · have htag : cellLo e t h < (t : ℝ) := cellLo_lt_tag_of_superlevel ht hh
    have hroom : 0 < min (b - cellLo e t h) ((t : ℝ) - cellLo e t h) :=
      lt_min (by linarith) (by linarith)
    let δ : ℝ := (min (b - cellLo e t h) ((t : ℝ) - cellLo e t h)) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hδb : δ < b - cellLo e t h := by
      dsimp [δ]
      have hm := min_le_left (b - cellLo e t h) ((t : ℝ) - cellLo e t h)
      linarith
    have hδt : δ < (t : ℝ) - cellLo e t h := by
      dsimp [δ]
      have hm := min_le_right (b - cellLo e t h) ((t : ℝ) - cellLo e t h)
      linarith
    let zval : ℝ := cellLo e t h + δ
    have hzlo : cellLo e t h < zval := by dsimp [zval]; linarith
    have hztag : zval < (t : ℝ) := by dsimp [zval]; linarith
    let z : I := ⟨zval, ⟨by
      have hlo : 0 ≤ cellLo e t h := by
        change (0 : ℝ) ≤ ((sInf (cellOf e t h) : I) : ℝ)
        exact_mod_cast (bot_le : (0 : I) ≤ sInf (cellOf e t h))
      dsimp [zval]
      linarith, by
      have htR : (t : ℝ) < 1 := by exact_mod_cast ht.2
      exact_mod_cast (le_of_lt (hztag.trans htR))⟩⟩
    have hz : (sInf (cellOf e t h) : I) < z := by
      exact_mod_cast hzlo
    have hbdd : BddBelow (cellOf e t h) := ⟨0, fun _ _ => bot_le⟩
    have hne : (cellOf e t h).Nonempty :=
      ⟨t, mem_cellOf_self ht hh⟩
    obtain ⟨x, hx, hxz⟩ := (csInf_lt_iff hbdd hne).mp hz
    have hxR : (x : ℝ) < zval := by exact_mod_cast hxz
    have hunion := cellOf_eq_iUnion_strictIntermediateLevels e t h ht hh
    rw [hunion] at hx
    rcases Set.mem_iUnion.mp hx with ⟨k₀, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨hk₀, hxk₀⟩
    filter_upwards [Ioo_mem_nhdsGT hk₀.1] with k hk
    have hkh : h < k := hk.1
    have hkk₀ : k < k₀ := hk.2
    have hxk : x ∈ cellOf e t k :=
      cellOf_mono_level e t (le_of_lt hkk₀) hxk₀
    have hlole : cellLo e t k ≤ (x : ℝ) := by
      change ((sInf (cellOf e t k) : I) : ℝ) ≤ (x : ℝ)
      exact_mod_cast sInf_le hxk
    have hbound : cellLo e t k < b := by
      dsimp [zval] at hxR
      linarith
    exact hbound

/-- As the level decreases to an alive level, the right endpoint converges to the endpoint of
that level's cell. -/
theorem tendsto_cellHi_from_above (e : C(I, ℝ)) (t : I) (h : ℝ)
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    Tendsto (fun k : ℝ => cellHi e t k) (𝓝[>] h) (𝓝 (cellHi e t h)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have htag : (t : ℝ) < cellHi e t h := tag_lt_cellHi_of_superlevel ht hh
    have hroom : 0 < min (cellHi e t h - a) (cellHi e t h - (t : ℝ)) :=
      lt_min (by linarith) (by linarith)
    let δ : ℝ := min (cellHi e t h - a) (cellHi e t h - (t : ℝ)) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hδa : δ < cellHi e t h - a := by
      dsimp [δ]
      have hm := min_le_left (cellHi e t h - a) (cellHi e t h - (t : ℝ))
      linarith
    have hδt : δ < cellHi e t h - (t : ℝ) := by
      dsimp [δ]
      have hm := min_le_right (cellHi e t h - a) (cellHi e t h - (t : ℝ))
      linarith
    let zval : ℝ := cellHi e t h - δ
    have hztag : (t : ℝ) < zval := by dsimp [zval]; linarith
    have hza : a < zval := by dsimp [zval]; linarith
    let z : I := ⟨zval, ⟨by
      have htR : 0 < (t : ℝ) := by exact_mod_cast ht.1
      exact_mod_cast (le_trans htR.le hztag.le), by
      have hhi : cellHi e t h ≤ 1 := by
        change ((sSup (cellOf e t h) : I) : ℝ) ≤ 1
        exact_mod_cast (le_top : sSup (cellOf e t h) ≤ (1 : I))
      have hzle : zval ≤ cellHi e t h := by dsimp [zval]; linarith
      exact_mod_cast (hzle.trans hhi)⟩⟩
    have hz : z < (sSup (cellOf e t h) : I) := by
      change zval < cellHi e t h
      dsimp [zval]
      linarith
    have hbdd : BddAbove (cellOf e t h) := ⟨1, fun _ _ => le_top⟩
    have hne : (cellOf e t h).Nonempty :=
      ⟨t, mem_cellOf_self ht hh⟩
    obtain ⟨x, hx, hzx⟩ := (lt_csSup_iff hbdd hne).mp hz
    have hxR : zval < (x : ℝ) := by exact_mod_cast hzx
    have hunion := cellOf_eq_iUnion_strictIntermediateLevels e t h ht hh
    rw [hunion] at hx
    rcases Set.mem_iUnion.mp hx with ⟨k₀, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨hk₀, hxk₀⟩
    filter_upwards [Ioo_mem_nhdsGT hk₀.1] with k hk
    have hkk₀ : k < k₀ := hk.2
    have hxk : x ∈ cellOf e t k :=
      cellOf_mono_level e t (le_of_lt hkk₀) hxk₀
    have hxle : (x : ℝ) ≤ cellHi e t k := by
      change (x : ℝ) ≤ ((sSup (cellOf e t k) : I) : ℝ)
      exact_mod_cast le_sSup hxk
    exact lt_of_lt_of_le (lt_trans hza hxR) hxle
  · filter_upwards [self_mem_nhdsWithin] with k hk
    have hmono := (cell_endpoints_mono_level e t (le_of_lt hk)).2
    exact lt_of_le_of_lt hmono hb

end LISPowerLaw.Proofs.TagBranching

end
