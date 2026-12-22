module

public import LISPowerLaw.Proofs.Analytic.LevyIntegrability
public import LISPowerLaw.Frozen.D64_levyMeasureTagged
public import LISPowerLaw.Frozen.D65_levyMeasureSelected
public import LISPowerLaw.Frozen.D66_levyMeasureKilling
public import LISPowerLaw.Frozen.D67_levyMeasureMinus

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- The bounded-jump integrand is integrable for the tagged Lévy measure. -/
theorem integrable_one_sub_exp_neg_levyMeasureTagged :
    Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ)))
      levyMeasureTagged := by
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
    ring_nf
  rw [levyMeasureTagged]
  apply (integrable_withDensity_iff_integrable_smul' hd htop).2
  apply hbase.congr
  filter_upwards [] with x
  simp [ENNReal.toReal_ofReal (by dsimp [d]; positivity : 0 ≤ d x)]

/-- Integrability passes to the selected Lévy measure. -/
theorem integrable_one_sub_exp_neg_levyMeasureSelected (p : Set.Ioo (0 : ℝ) 1) :
    Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ)))
      (levyMeasureSelected p) := by
  let f : Set.Ioi (0 : ℝ) → ℝ := fun x => 1 - Real.exp (-(x : ℝ))
  have h := integrable_one_sub_exp_neg_levyMeasureTagged
  rw [levyMeasureSelected, integrable_add_measure]
  constructor
  · exact h.mono_measure Measure.restrict_le_self
  · exact (h.mono_measure Measure.restrict_le_self).smul_measure_nnreal

/-- Integrability passes to the killing Lévy measure. -/
theorem integrable_one_sub_exp_neg_levyMeasureKilling (p : Set.Ioo (0 : ℝ) 1) :
    Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ)))
      (levyMeasureKilling p) := by
  rw [levyMeasureKilling]
  exact (integrable_one_sub_exp_neg_levyMeasureTagged.mono_measure
    Measure.restrict_le_self).smul_measure_nnreal

/-- Integrability passes to the negative-mark Lévy measure. -/
theorem integrable_one_sub_exp_neg_levyMeasureMinus (p : Set.Ioo (0 : ℝ) 1) :
    Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ)))
      (levyMeasureMinus p) := by
  rw [levyMeasureMinus]
  exact integrable_one_sub_exp_neg_levyMeasureTagged.smul_measure_nnreal

end LISPowerLaw.Proofs.TaggedPRM

end
