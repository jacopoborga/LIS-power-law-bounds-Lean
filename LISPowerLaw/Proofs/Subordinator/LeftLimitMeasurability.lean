module

public import LISPowerLaw.Proofs.Subordinator.JumpMeasureMeasurability

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The left limit of a monotone path at a positive time is the supremum of its
values at nonnegative rational times strictly before that time. -/
theorem monotone_leftLim_eq_rat_iSup (x : ℝ≥0 → ℝ) (hx : Monotone x)
    (h0 : x 0 = 0) (t : ℝ≥0) (ht : 0 < t) :
    Function.leftLim x t = ⨆ q : ℚ≥0, if (q : ℝ≥0) < t then x q else 0 := by
  set_option linter.style.haveILetI false in
  letI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  rw [hx.leftLim_eq_sSup]
  have hsupBounded : BddAbove (Set.range fun q : ℚ≥0 =>
      if (q : ℝ≥0) < t then x q else 0) := by
    refine ⟨x t, ?_⟩
    rintro y ⟨q, rfl⟩
    change (if (q : ℝ≥0) < t then x q else 0) ≤ x t
    by_cases hq : (q : ℝ≥0) < t
    · rw [ite_eq_left hq]
      exact hx hq.le
    · rw [ite_eq_right hq]
      rw [← h0]
      exact hx (show (0 : ℝ≥0) ≤ t by exact le_of_lt ht)
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · rw [Set.image_nonempty]
      exact ⟨0, by simpa using ht⟩
    · rintro y ⟨u, hu, rfl⟩
      obtain ⟨q, hqu, hqt⟩ := exists_rat_btwn (show (u : ℝ) < (t : ℝ) by exact_mod_cast hu)
      have hu0 : (0 : ℝ) ≤ (u : ℝ) := NNReal.coe_nonneg u
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (hu0.trans_lt hqu).le
      let qn : ℚ≥0 := ⟨q, hq0⟩
      have hqn : (qn : ℝ≥0) < t := by exact_mod_cast hqt
      have huq : u ≤ qn := by
        exact NNReal.coe_le_coe.mp (show (u : ℝ) ≤ (qn : ℝ) by exact_mod_cast hqu.le)
      calc
        x u ≤ x qn := hx huq
        _ ≤ ⨆ r : ℚ≥0, if (r : ℝ≥0) < t then x r else 0 :=
          le_ciSup_of_le hsupBounded qn (by rw [ite_eq_left hqn])
  · apply ciSup_le
    intro q
    change (if (q : ℝ≥0) < t then x q else 0) ≤ sSup (x '' Set.Iio t)
    by_cases hq : (q : ℝ≥0) < t
    · have hbounded : BddAbove (x '' Set.Iio t) :=
        ⟨x t, by rintro y ⟨u, hu, rfl⟩; exact hx hu.le⟩
      rw [ite_eq_left hq]
      exact le_csSup hbounded (Set.mem_image_of_mem x (Set.mem_Iio.mpr hq))
    · rw [ite_eq_right hq]
      have hbounded : BddAbove (x '' Set.Iio t) :=
        ⟨x t, by rintro y ⟨u, hu, rfl⟩; exact hx hu.le⟩
      have hmem : x 0 ∈ x '' Set.Iio t := Set.mem_image_of_mem x (Set.mem_Iio.mpr ht)
      calc
        0 = x 0 := h0.symm
        _ ≤ sSup (x '' Set.Iio t) := le_csSup hbounded hmem
end LISPowerLaw.Proofs.Subordinator

end
