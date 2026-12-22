module

public import LISPowerLaw.Proofs.TagBranching.CellContinuity

/-! Membership in an active level cell is characterized by its endpoint interval. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- An active component of a continuous open superlevel set is the open interval between its
infimum and supremum. -/
theorem mem_cellOf_iff_between_endpoints {e : C(I, ℝ)} {t x : I} {h : ℝ}
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    x ∈ cellOf e t h ↔ cellLo e t h < (x : ℝ) ∧ (x : ℝ) < cellHi e t h := by
  constructor
  · intro hx
    have hxF : x ∈ {u : I | u ∈ Set.Ioo (0 : I) 1 ∧ h < e u} :=
      cellOf_subset_superlevel e t h hx
    have hopen := isOpen_cellOf e t h
    obtain ⟨a, b, hxI, hI⟩ :=
      (mem_nhds_iff_exists_Ioo_subset' ⟨0, hxF.1.1⟩ ⟨1, hxF.1.2⟩).mp
        (hopen.mem_nhds hx)
    obtain ⟨a', haa', hax⟩ := exists_between hxI.1
    have ha : a' ∈ cellOf e t h := hI ⟨haa', hax.trans hxI.2⟩
    have hlo : cellLo e t h ≤ (a' : ℝ) := by
      change ((sInf (cellOf e t h) : I) : ℝ) ≤ (a' : ℝ)
      exact_mod_cast sInf_le ha
    have haxR : (a' : ℝ) < (x : ℝ) := by exact_mod_cast hax
    obtain ⟨b', hxb, hb'b⟩ := exists_between hxI.2
    have hb : b' ∈ cellOf e t h := hI ⟨hxI.1.trans hxb, hb'b⟩
    have hhi : (b' : ℝ) ≤ cellHi e t h := by
      change (b' : ℝ) ≤ ((sSup (cellOf e t h) : I) : ℝ)
      exact_mod_cast le_sSup hb
    have hxbR : (x : ℝ) < (b' : ℝ) := by exact_mod_cast hxb
    exact ⟨lt_of_le_of_lt hlo haxR, lt_of_lt_of_le hxbR hhi⟩
  · rintro ⟨hxlo, hxhi⟩
    exact mem_cellOf_between_endpoints ht hh hxlo hxhi

/-- On an active tag, the level cell itself is exactly the open interval between its endpoints. -/
theorem cellOf_eq_Ioo_cellEndpoints {e : C(I, ℝ)} {t : I} {h : ℝ}
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    cellOf e t h =
      Set.Ioo (⟨cellLo e t h, by
        constructor
        · exact_mod_cast (bot_le : (0 : I) ≤ sInf (cellOf e t h))
        · exact_mod_cast (cellLo_le_tag ht hh).trans (le_of_lt ht.2)⟩ : I)
        (⟨cellHi e t h, by
          constructor
          · exact_mod_cast (le_of_lt ht.1).trans (tag_le_cellHi ht hh)
          · exact_mod_cast (sSup (cellOf e t h) : I).property.2⟩ : I) := by
  ext x
  rw [Set.mem_Ioo]
  exact mem_cellOf_iff_between_endpoints ht hh
end LISPowerLaw.Proofs.TagBranching

end
