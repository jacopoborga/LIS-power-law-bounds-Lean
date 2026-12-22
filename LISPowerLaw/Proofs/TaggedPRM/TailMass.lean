module

public import LISPowerLaw.Proofs.Analytic.LevyIntegrability
public import LISPowerLaw.Frozen.D64_levyMeasureTagged

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem levyMeasureTagged_Ioi_log_two :
    levyMeasureTagged {x | Real.log 2 < (x : ℝ)} =
      ENNReal.ofReal (2 * Real.sqrt (2 / Real.pi)) := by
  let d : ℝ → ℝ := fun x =>
    2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)
  let A : Set (Set.Ioi (0 : ℝ)) := {x | Real.log 2 < (x : ℝ)}
  have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_subtypeVal
  have himage : (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' A = Set.Ioi (Real.log 2) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      refine ⟨⟨y, lt_trans (Real.log_pos (by norm_num)) hy⟩, hy, rfl⟩
  have hdint : Integrable d (volume.restrict (Set.Ioi (Real.log 2))) := by
    simpa [IntegrableOn, d] using
      LISPowerLaw.Proofs.Analytic.integrableOn_levyDensity_Ioi_log_two
  have hdnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (Real.log 2))] d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp [d]
    positivity
  calc
    levyMeasureTagged A =
        ∫⁻ x in A, ENNReal.ofReal (d (x : ℝ))
          ∂(volume.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) := by
      rw [levyMeasureTagged, withDensity_apply _ hA]
    _ = ∫⁻ x in Set.Ioi (Real.log 2), ENNReal.ofReal (d x) := by
      rw [MeasureTheory.setLIntegral_subtype measurableSet_Ioi A
        (fun x : ℝ => ENNReal.ofReal (d x))]
      rw [himage]
    _ = ENNReal.ofReal (∫ x in Set.Ioi (Real.log 2), d x) := by
      exact (ofReal_integral_eq_lintegral_ofReal hdint hdnonneg).symm
    _ = ENNReal.ofReal (2 * Real.sqrt (2 / Real.pi)) := by
      rw [LISPowerLaw.Proofs.Analytic.integral_levyDensity_Ioi_log_two]

end LISPowerLaw.Proofs.TaggedPRM

end
