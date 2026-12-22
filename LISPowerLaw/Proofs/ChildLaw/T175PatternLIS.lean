module

public import Mathlib
public import LISPowerLaw.Frozen.D114_permLISOn
public import LISPowerLaw.Frozen.D04_permLIS
public import LISPowerLaw.Frozen.D05_inducedPerm
public import LISPowerLaw.Proofs.ChildLaw.T175Permutations
public import LISPowerLaw.Proofs.ChildLaw.T175ChildStatistics
public import LISPowerLaw.Frozen.D100_cellChild

@[expose] public section

namespace LISPowerLaw.Proofs.ChildLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- Affine rescaling to a child interval preserves the weak order of sample coordinates. -/
theorem normalizedCellCoordinate_le_iff (a c x y : I) (hac : a < c) :
    ((x : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ)) ≤
      ((y : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ)) ↔ x ≤ y := by
  have hden : 0 < (c : ℝ) - (a : ℝ) := by
    exact sub_pos.mpr (by exact_mod_cast hac)
  rw [div_le_div_iff_of_pos_right hden]
  exact sub_le_sub_iff_right (a : ℝ)
/-- Points in the closed parent cell rescale into the unit interval. -/
theorem normalizedCellCoordinate_mem_Icc (a c x : I) (hac : a < c)
    (hax : a ≤ x) (hxc : x ≤ c) :
    ((x : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 0 < (c : ℝ) - (a : ℝ) := by
    exact sub_pos.mpr (by exact_mod_cast hac)
  constructor
  · exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hax)) hden.le
  · apply (div_le_one hden).2
    exact sub_le_sub_right (by exact_mod_cast hxc) (a : ℝ)
/-- The clipped normalized coordinate is the inverse of the affine cell map on the closed
parent interval. -/
theorem cellAffinePoint_clippedNormalizedCellCoordinate (a c x : I) (hac : a < c)
    (hax : a ≤ x) (hxc : x ≤ c) :
    cellAffinePoint a c
      (clippedUnitCoordinate (((x : ℝ) - a) / ((c : ℝ) - a))) = x := by
  have hcoord := normalizedCellCoordinate_mem_Icc a c x hac hax hxc
  have hden : (c : ℝ) - a ≠ 0 := by
    exact ne_of_gt (sub_pos.mpr (by exact_mod_cast hac))
  apply Subtype.ext
  change (1 - (clippedUnitCoordinate (((x : ℝ) - a) / ((c : ℝ) - a)) : ℝ)) * a +
      (clippedUnitCoordinate (((x : ℝ) - a) / ((c : ℝ) - a)) : ℝ) * c = x
  rw [clippedUnitCoordinate_coe_of_mem_Icc hcoord]
  field_simp
  ring
/-- A restricted parent LIS is the induced permutation of the indices in its finite membership
pattern, listed in increasing sample-index order. -/
theorem permLISOn_eq_inducedPerm_of_membershipFinset {n : ℕ}
    (z : Fin n → I × I) (C : Set I) (L : Finset (Fin n))
    (hL : ∀ i, i ∈ L ↔ (z i).1 ∈ C) :
    permLISOn z C = permLIS (inducedPerm fun j : Fin L.card =>
      z (L.orderEmbOfFin rfl j)) := by
  classical
  unfold permLISOn
  have hfilter : Finset.univ.filter (fun i : Fin n => (z i).1 ∈ C) = L := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hL i).symm
  cases hfilter
  rfl
end LISPowerLaw.Proofs.ChildLaw

end
