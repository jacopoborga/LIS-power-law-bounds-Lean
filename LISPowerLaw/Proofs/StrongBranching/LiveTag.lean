module

public import Mathlib
public import LISPowerLaw.Proofs.FragmentCells.Core
public import LISPowerLaw.Proofs.StrongBranching.DyadicApprox
public import LISPowerLaw.Proofs.TagBranching.CellIntervals

/-! Positive tagged-cell length is exactly the event that the tag is alive. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.StrongBranching

/-- A tagged fragment has positive length exactly when its tag lies in the interior and is above
the cutoff. -/
theorem taggedFragmentLength_pos_iff
    (f : C(I, ℝ)) (t : I) (h : ℝ) :
    0 < taggedFragmentLength f t h ↔ t ∈ Set.Ioo (0 : I) 1 ∧ h < f t := by
  constructor
  · intro hlen
    have hvol : 0 < volume (taggedCell f t h) :=
      (ENNReal.toReal_pos_iff).mp (by simpa [taggedFragmentLength] using hlen) |>.1
    have hne : (taggedCell f t h).Nonempty := by
      by_contra hempty
      have hset : taggedCell f t h = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
      rw [hset, measure_empty] at hvol
      exact (lt_irrefl 0 hvol)
    have hactive : t ∈ excursionFragment f h := by
      change (connectedComponentIn (excursionFragment f h) t).Nonempty at hne
      exact connectedComponentIn_nonempty_iff.mp hne
    exact hactive
  · rintro ⟨ht, hlevel⟩
    have hvol : 0 < volume (taggedCell f t h) :=
      LISPowerLaw.Proofs.FragmentCells.volume_taggedCell_pos ⟨ht, hlevel⟩
    rw [taggedFragmentLength]
    exact ENNReal.toReal_pos (ne_of_gt hvol) (measure_ne_top _ _)

/-- Positive tagged-fragment length is equivalently strict separation of its cell endpoints. -/
theorem taggedFragmentLength_pos_iff_cellWidth
    (f : C(I, ℝ)) (t : I) (h : ℝ) :
    0 < taggedFragmentLength f t h ↔
      sInf (taggedCell f t h) < sSup (taggedCell f t h) := by
  constructor
  · intro hlen
    obtain ⟨ht, hlevel⟩ := (taggedFragmentLength_pos_iff f t h).mp hlen
    have hwidth := TagBranching.cellLo_lt_cellHi_of_superlevel ht hlevel
    exact_mod_cast hwidth
  · intro hwidth
    have hne : (taggedCell f t h).Nonempty := by
      by_contra hempty
      have hset : taggedCell f t h = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
      simp [hset] at hwidth
    have hactive : t ∈ excursionFragment f h := by
      change (connectedComponentIn (excursionFragment f h) t).Nonempty at hne
      exact connectedComponentIn_nonempty_iff.mp hne
    exact (taggedFragmentLength_pos_iff f t h).2 hactive

/-- For a fixed tag, liveness at dyadic ceiling heights is eventually equivalent to liveness at
the limiting height. -/
theorem eventually_dyadic_liveTag_iff
    (f : C(I, ℝ)) (t : I) (h : ℝ) (hh : 0 ≤ h) :
    ∀ᶠ n : ℕ in atTop,
      (0 < taggedFragmentLength f t (dyadicCeiling h n) ↔
        0 < taggedFragmentLength f t h) := by
  simp only [taggedFragmentLength_pos_iff]
  by_cases ht : t ∈ Set.Ioo (0 : I) 1
  · by_cases hlevel : h < f t
    · have hclose : ∀ᶠ n : ℕ in atTop, dyadicCeiling h n < f t :=
        (tendsto_dyadicCeiling h hh).eventually (Iio_mem_nhds hlevel)
      filter_upwards [hclose] with n hn
      simp [ht, hn, hlevel]
    · have hnot : ¬ h < f t := hlevel
      filter_upwards [] with n
      have hnlevel : ¬ dyadicCeiling h n < f t := by
        exact not_lt.mpr (le_trans (le_of_not_gt hlevel)
          (dyadicCeiling_bounds h hh n).1)
      simp [ht, hnot, hnlevel]
  · filter_upwards [] with n
    simp [ht]

end LISPowerLaw.Proofs.StrongBranching

end
