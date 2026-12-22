module

public import LISPowerLaw.Proofs.PoissonTime.Subordinator
public import LISPowerLaw.Proofs.Analytic.LevyIntegrability
public import LISPowerLaw.Proofs.P2Mirror.Defs
public import LISPowerLaw.Frozen.D64_levyMeasureTagged
public import LISPowerLaw.Frozen.D72_lebesgueNNReal
public import LISPowerLaw.Frozen.D91_IsSubordinatorWithLevyMeasure

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem taggedSubordinator_nonempty :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℝ≥0 → Ω → ℝ),
      @IsProbabilityMeasure Ω mΩ P ∧
        @IsSubordinatorWithLevyMeasure Ω mΩ X P levyMeasureTagged := by
  let d : Set.Ioi (0 : ℝ) → ℝ := fun x =>
    2 * Real.exp (x : ℝ) /
      Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3)
  have hd : Measurable (fun x : Set.Ioi (0 : ℝ) => ENNReal.ofReal (d x)) := by
    apply ENNReal.measurable_ofReal.comp
    fun_prop
  have htop : ∀ᵐ x ∂(volume.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)),
      ENNReal.ofReal (d x) < ⊤ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  have hbase : Integrable (fun x : Set.Ioi (0 : ℝ) =>
      d x * (1 - Real.exp (-(x : ℝ))))
      (volume.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) := by
    have h := LISPowerLaw.Proofs.Analytic.integrableOn_levyIntegrand 1 (by norm_num)
    have h' : IntegrableOn (fun x : ℝ =>
        (1 - Real.exp (-(1 * x))) *
          (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)))
        (Set.Ioi (0 : ℝ)) := by
      simpa using h
    have h'' := (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp h'
    convert h'' using 1
    funext x
    simp [d]
    ring
  have hν : Integrable (fun x : Set.Ioi (0 : ℝ) =>
      1 - Real.exp (-(x : ℝ))) levyMeasureTagged := by
    rw [levyMeasureTagged]
    apply (integrable_withDensity_iff_integrable_smul' hd htop).2
    apply hbase.congr
    filter_upwards [] with x
    simp [ENNReal.toReal_ofReal (by dsimp [d]; positivity : 0 ≤ d x)]
  obtain ⟨Ω, mΩ, P, X, _hXm, hX⟩ :=
    LISPowerLaw.Proofs.PoissonTime.exists_isSubordinatorLM
      (ν := levyMeasureTagged)
      hν
  exact ⟨Ω, mΩ, P, X, hX.1, hX⟩

end LISPowerLaw.Proofs.TaggedPRM

end
