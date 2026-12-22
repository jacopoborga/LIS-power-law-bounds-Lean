module

public import LISPowerLaw.Proofs.Lamperti.PathBasics

@[expose] public section

namespace LISPowerLaw.Proofs.Lamperti

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {F : ℝ → ℝ} {H : ℝ}

/-- The transformed path has the left limit prescribed by the left limit of
the original path. -/
theorem xiOf_jump_leftLim (hF : IsLampertiPath F H) (h : ℝ) (hh : 0 < h)
    (hH : h < H) :
    Function.leftLim (fun u => (xiOf F u).toReal)
        (clockOf F ⟨h, hh.le⟩).toNNReal =
      -Real.log (⨅ l : Set.Iio h, F l) := by
  let T : ℝ≥0 := (clockOf F ⟨h, hh.le⟩).toNNReal
  have hTtop : clockOf F ⟨h, hh.le⟩ ≠ ⊤ :=
    clockOf_ne_top_of_lt hF hh.le hH
  have hTcast : (T : ℝ≥0∞) = clockOf F ⟨h, hh.le⟩ :=
    ENNReal.coe_toNNReal hTtop
  have hclockpos : 0 < clockOf F ⟨h, hh.le⟩ :=
    clockOf_pos_of_pos hF hh.le hH hh
  have hTpos : 0 < T := ENNReal.toNNReal_pos (ne_of_gt hclockpos) hTtop
  have hpath : Tendsto F (𝓝[<] h) (𝓝 (sInf (F '' Set.Iio h))) :=
    hF.tendsto_left_inf h
  have hLpos : 0 < sInf (F '' Set.Iio h) := by
    have hne : (Set.Iio h).Nonempty := ⟨h - 1, by simp⟩
    have hbound : F h ≤ sInf (F '' Set.Iio h) :=
      le_csInf (hne.image F) (by
        rintro y ⟨x, hx, rfl⟩
        exact hF.antitone hx.le)
    exact lt_of_lt_of_le (hF.pos_of_lt hh.le hH) hbound
  have hlog : ContinuousAt (fun x : ℝ => -Real.log x)
      (sInf (F '' Set.Iio h)) :=
    (Real.continuousAt_log (ne_of_gt hLpos)).neg
  have hlim : Tendsto (fun x => -Real.log (F x)) (𝓝[<] h)
      (𝓝 (-Real.log (sInf (F '' Set.Iio h)))) := hlog.tendsto.comp hpath
  have hcomp : Tendsto (fun u : ℝ≥0 => -Real.log (F (sInf {x : ℝ | ∃ hx : 0 ≤ x,
      (u : ℝ≥0∞) < clockOf F ⟨x, hx⟩}))) (𝓝[<] T)
      (𝓝 (-Real.log (sInf (F '' Set.Iio h)))) := hlim.comp
        (inverse_clock_tendsto_left hF hh hH)
  have heq : (fun u : ℝ≥0 => (xiOf F u).toReal) =ᶠ[𝓝[<] T]
      (fun u => -Real.log (F (sInf {x : ℝ | ∃ hx : 0 ≤ x,
        (u : ℝ≥0∞) < clockOf F ⟨x, hx⟩}))) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have huE : (u : ℝ≥0∞) < clockOf F ⟨h, hh.le⟩ := by
      rw [← hTcast]
      exact ENNReal.coe_lt_coe.mpr hu
    exact xiOf_toReal_eq_negLog_inverse hF hh hH u huE
  have hfinal := hcomp.congr' heq.symm
  have hTnebot : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hTpos⟩
  have hleft := @leftLim_eq_of_tendsto ℝ≥0 ℝ _ _ _ _ _
    (fun u : ℝ≥0 => (xiOf F u).toReal) T (-Real.log (sInf (F '' Set.Iio h)))
    hTnebot hfinal
  rw [hleft]
  have himage : F '' Set.Iio h = Set.range (fun l : Set.Iio h => F l) := by
    ext y
    simp
  rw [himage]
  congr 1

theorem xiOf_jump (hF : IsLampertiPath F H) (h : ℝ) (hh : 0 < h) (hH : h < H) :
    xiOf F (clockOf F ⟨h, hh.le⟩).toNNReal = ((-Real.log (F h) : ℝ) : EReal) ∧
    Function.leftLim (fun u => (xiOf F u).toReal) (clockOf F ⟨h, hh.le⟩).toNNReal =
      -Real.log (⨅ l : Set.Iio h, F l) := by
  exact ⟨xiOf_at_clock hF hh.le hH, xiOf_jump_leftLim hF h hh hH⟩

end LISPowerLaw.Proofs.Lamperti

end
