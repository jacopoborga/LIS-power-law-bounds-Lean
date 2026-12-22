module

public import LISPowerLaw.Proofs.Analytic.LevyBetaIntegral
public import LISPowerLaw.Frozen.D64_levyMeasureTagged

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem phiGamma_eq_levyMeasureTagged (q : Set.Ioi (-(1 / 2 : ℝ))) :
    PhiGamma q = ∫ x, (1 - Real.exp (-((q : ℝ) * (x : ℝ)))) ∂levyMeasureTagged := by
  let d : Set.Ioi (0 : ℝ) → ℝ := fun x =>
    2 * Real.exp (x : ℝ) /
      Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3)
  have hd : Measurable (fun x : Set.Ioi (0 : ℝ) =>
      ENNReal.ofReal (d x)) := by
    apply ENNReal.measurable_ofReal.comp
    fun_prop
  have hd_nonneg (x : Set.Ioi (0 : ℝ)) : 0 ≤ d x := by
    dsimp [d]
    positivity
  have htop : ∀ᵐ x ∂(volume.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)),
      ENNReal.ofReal (d x) < ⊤ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  have hmeasure :
      (∫ x : Set.Ioi (0 : ℝ), 1 - Real.exp (-((q : ℝ) * (x : ℝ)))
        ∂levyMeasureTagged) =
      ∫ x : Set.Ioi (0 : ℝ), d x * (1 - Real.exp (-((q : ℝ) * (x : ℝ))))
        ∂(volume.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) := by
    rw [levyMeasureTagged, integral_withDensity_eq_integral_toReal_smul hd htop]
    apply integral_congr_ae
    filter_upwards [] with x
    simp [ENNReal.toReal_ofReal (hd_nonneg x), smul_eq_mul]
  calc
    PhiGamma q = ∫ x in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-((q : ℝ) * x))) *
          (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) := by
      exact (LISPowerLaw.Proofs.Analytic.integral_levyIntegrand_eq_phiGamma
        (q : ℝ) q.2).symm
    _ = ∫ x : Set.Ioi (0 : ℝ),
        d x * (1 - Real.exp (-((q : ℝ) * (x : ℝ))))
          ∂(volume.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) := by
      rw [← integral_subtype_comap measurableSet_Ioi
        (fun x : ℝ => (1 - Real.exp (-((q : ℝ) * x))) *
          (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)))]
      apply integral_congr_ae
      filter_upwards [] with x
      simp [d]
      ring
    _ = ∫ x : Set.Ioi (0 : ℝ),
        1 - Real.exp (-((q : ℝ) * (x : ℝ))) ∂levyMeasureTagged := hmeasure.symm

end LISPowerLaw.Proofs.TaggedPRM

end
