module

public import LISPowerLaw.Frozen.D65_levyMeasureSelected
public import LISPowerLaw.Frozen.D194_IsNonArithmeticLevyPair

/-! A selected Lévy measure with a density has no arithmetic support. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Asymptotics

open MeasureTheory
open scoped unitInterval ENNReal NNReal
open LISPowerLaw

/-- The selected Lévy measure is non-arithmetic because it is absolutely continuous with
respect to Lebesgue measure and nonzero. -/
theorem selectedLevy_nonArithmetic (p : Set.Ioo (0 : ℝ) 1)
    (hν : levyMeasureSelected p ≠ 0) :
    IsNonArithmeticLevyPair 0 (levyMeasureSelected p) := by
  unfold IsNonArithmeticLevyPair
  have hac : levyMeasureSelected p ≪ volume.comap
      ((↑) : Set.Ioi (0 : ℝ) → ℝ) := by
    have htag : levyMeasureTagged ≪ volume.comap
        ((↑) : Set.Ioi (0 : ℝ) → ℝ) := withDensity_absolutelyContinuous _ _
    have hleft : levyMeasureTagged.restrict {x | (x : ℝ) ≤ Real.log 2} ≪
        volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ) :=
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans htag
    have hright : levyMeasureTagged.restrict {x | Real.log 2 < (x : ℝ)} ≪
        volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ) :=
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans htag
    rw [levyMeasureSelected]
    exact hleft.add_left (Measure.smul_absolutelyContinuous.trans hright)
  right
  right
  intro r hr
  let L : Set (Set.Ioi (0 : ℝ)) := {x | ∃ n : ℤ, (x : ℝ) = n * r}
  have hsingle (n : ℤ) :
      (volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) {x : Set.Ioi (0 : ℝ) |
        (x : ℝ) = n * r} = 0 := by
    have hs : MeasurableSet {x : Set.Ioi (0 : ℝ) | (x : ℝ) = n * r} :=
      measurableSet_eq_fun measurable_subtypeVal measurable_const
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun s hs => (MeasurableEmbedding.subtypeVal measurableSet_Ioi).measurableSet_image' hs) _ hs]
    apply measure_mono_null
    · rintro y ⟨x, hx, rfl⟩
      exact Set.mem_singleton_iff.mpr hx
    · simp
  have hL : levyMeasureSelected p L = 0 := by
    rw [show L = ⋃ n : ℤ, {x : Set.Ioi (0 : ℝ) | (x : ℝ) = n * r} by
      ext x
      simp [L]]
    rw [measure_iUnion_null]
    intro n
    exact hac (hsingle n)
  have huniv : levyMeasureSelected p Set.univ ≠ 0 := by
    intro hzero
    exact hν (Measure.measure_univ_eq_zero.mp hzero)
  have hcomp : levyMeasureSelected p Lᶜ ≠ 0 := by
    intro hzero
    apply huniv
    apply le_antisymm
    · calc
        levyMeasureSelected p Set.univ ≤ levyMeasureSelected p (L ∪ Lᶜ) :=
          measure_mono (by intro x hx; simp)
        _ ≤ levyMeasureSelected p L + levyMeasureSelected p Lᶜ := measure_union_le _ _
        _ = 0 := by rw [hL, hzero]; exact zero_add 0
    · exact bot_le
  have hEq : Lᶜ = {x : Set.Ioi (0 : ℝ) | ∀ n : ℤ, (x : ℝ) ≠ n * r} := by
    ext x
    simp [L]
  simpa [hEq] using hcomp

end LISPowerLaw.Proofs.Paper.Asymptotics

end
