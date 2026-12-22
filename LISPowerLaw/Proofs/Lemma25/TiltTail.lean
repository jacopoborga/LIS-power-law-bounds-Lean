module

public import LISPowerLaw.Proofs.P2Mirror.Defs

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.Lemma25

/-- On the large-jump tail, the exponential itself is integrable: subtracting
one reduces to the assumed exponential defect, and the tail has finite mass. -/
theorem exp_integrable_restrict_gt_one
    {ν : Measure (Set.Ioi (0 : ℝ))} {aStar : ℝ}
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
    (htail : ν {z : Set.Ioi (0 : ℝ) | 1 < (z : ℝ)} < ∞) :
    Integrable (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z))
      (ν.restrict {z | 1 < (z : ℝ)}) := by
  let A : Set (Set.Ioi (0 : ℝ)) := {z | 1 < (z : ℝ)}
  have hAmeas : MeasurableSet A := by
    dsimp [A]
    exact measurableSet_lt measurable_const measurable_subtypeVal
  have hAfinite : ν A < ∞ := by simpa [A] using htail
  have hdefect : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) (ν.restrict A) :=
    hext.mono_measure Measure.restrict_le_self
  have hone : Integrable (fun _ : Set.Ioi (0 : ℝ) => (1 : ℝ)) (ν.restrict A) :=
    integrableOn_const (μ := ν) (s := A) hAfinite.ne
  have hsum := hdefect.add hone
  have hfun : (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z)) =
      fun z : Set.Ioi (0 : ℝ) => (Real.exp (aStar * z) - 1) + 1 := by
    funext z
    ring
  rw [hfun]
  exact hsum

/-- The integral over all positive levels of the exponentially tilted Lévy
tail equals the tilted first moment. -/
theorem tilted_levy_tail_integral_eq_moment
    {ν : Measure (Set.Ioi (0 : ℝ))} (aStar : ℝ)
    (hderiv : Integrable
      (fun z : Set.Ioi (0 : ℝ) => (z : ℝ) * Real.exp (aStar * z)) ν) :
    ∫⁻ y in Set.Ioi (0 : ℝ),
      (ν.withDensity (fun z : Set.Ioi (0 : ℝ) =>
        ENNReal.ofReal (Real.exp (aStar * z))))
        {z : Set.Ioi (0 : ℝ) | y < (z : ℝ)} ∂volume =
      ENNReal.ofReal (∫ z, (z : ℝ) * Real.exp (aStar * z) ∂ν) := by
  let μa : Measure (Set.Ioi (0 : ℝ)) := ν.withDensity
    (fun z : Set.Ioi (0 : ℝ) => ENNReal.ofReal (Real.exp (aStar * z)))
  have hdensity : Measurable
      (fun z : Set.Ioi (0 : ℝ) => ENNReal.ofReal (Real.exp (aStar * z))) := by
    fun_prop
  have hid : AEMeasurable (fun z : Set.Ioi (0 : ℝ) => (z : ℝ)) μa :=
    measurable_subtypeVal.aemeasurable
  have hnonneg : 0 ≤ᵐ[μa] fun z : Set.Ioi (0 : ℝ) => (z : ℝ) :=
    Filter.Eventually.of_forall fun z => z.property.le
  have hlayer := lintegral_eq_lintegral_meas_lt μa hnonneg hid
  calc
    ∫⁻ y in Set.Ioi (0 : ℝ), μa {z : Set.Ioi (0 : ℝ) | y < (z : ℝ)} ∂volume =
        ∫⁻ z, ENNReal.ofReal (z : ℝ) ∂μa := hlayer.symm
    _ = ENNReal.ofReal (∫ z, (z : ℝ) * Real.exp (aStar * z) ∂ν) := by
      change (∫⁻ z, ENNReal.ofReal (z : ℝ) ∂
        (ν.withDensity (fun z : Set.Ioi (0 : ℝ) =>
          ENNReal.ofReal (Real.exp (aStar * z))))) = _
      calc
        (∫⁻ z, ENNReal.ofReal (z : ℝ) ∂
          (ν.withDensity (fun z : Set.Ioi (0 : ℝ) =>
            ENNReal.ofReal (Real.exp (aStar * z))))) =
            ∫⁻ z, ENNReal.ofReal (Real.exp (aStar * z)) * ENNReal.ofReal (z : ℝ) ∂ν := by
          simpa only [Function.comp_apply, Pi.mul_apply] using
            (lintegral_withDensity_eq_lintegral_mul ν hdensity
              (g := fun z : Set.Ioi (0 : ℝ) => ENNReal.ofReal (z : ℝ))
              (ENNReal.measurable_ofReal.comp measurable_subtypeVal))
        _ =
            ∫⁻ z, ENNReal.ofReal ((z : ℝ) * Real.exp (aStar * z)) ∂ν := by
          apply lintegral_congr_ae
          filter_upwards with z
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          congr 1
          ring
        _ = ENNReal.ofReal (∫ z, (z : ℝ) * Real.exp (aStar * z) ∂ν) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hderiv
            (Filter.Eventually.of_forall fun z => mul_nonneg z.property.le
              (Real.exp_nonneg _))]

/-- The integrated tilted Lévy tail beyond an integer cutoff vanishes as the
cutoff tends to infinity. -/
theorem tilted_levy_tail_tail_tendsto_zero
    {ν : Measure (Set.Ioi (0 : ℝ))} (aStar : ℝ)
    (hderiv : Integrable
      (fun z : Set.Ioi (0 : ℝ) => (z : ℝ) * Real.exp (aStar * z)) ν) :
    Tendsto (fun n : ℕ => ∫⁻ y in Set.Ioi (n : ℝ),
      (ν.withDensity (fun z : Set.Ioi (0 : ℝ) =>
        ENNReal.ofReal (Real.exp (aStar * z))))
        {z : Set.Ioi (0 : ℝ) | y < (z : ℝ)} ∂volume) atTop (𝓝 0) := by
  let μa : Measure (Set.Ioi (0 : ℝ)) := ν.withDensity
    (fun z : Set.Ioi (0 : ℝ) => ENNReal.ofReal (Real.exp (aStar * z)))
  let tail : ℝ → ℝ≥0∞ := fun y => μa {z : Set.Ioi (0 : ℝ) | y < (z : ℝ)}
  have hanti : Antitone tail := by
    intro y₁ y₂ hy
    dsimp [tail]
    apply measure_mono
    intro z hz
    exact lt_of_le_of_lt hy hz
  have htailMeas : Measurable tail := hanti.measurable
  let density : ℝ → ℝ≥0∞ := (Set.Ioi (0 : ℝ)).indicator tail
  have hdensity : Measurable density := htailMeas.indicator measurableSet_Ioi
  let μtail : Measure ℝ := volume.withDensity density
  have htotal : μtail Set.univ =
      ENNReal.ofReal (∫ z, (z : ℝ) * Real.exp (aStar * z) ∂ν) := by
    change (volume.withDensity density) Set.univ = _
    rw [withDensity_apply density MeasurableSet.univ]
    simpa [density, lintegral_indicator, measurableSet_Ioi] using
      (tilted_levy_tail_integral_eq_moment aStar hderiv)
  have hfinite : μtail Set.univ < ∞ := by
    rw [htotal]
    exact ENNReal.ofReal_lt_top
  have hsets : ∀ n : ℕ, MeasurableSet (Set.Ioi (n : ℝ)) := fun _ => measurableSet_Ioi
  have hantiSets : Antitone (fun n : ℕ => Set.Ioi (n : ℝ)) := by
    intro i j hij y hy
    exact lt_of_le_of_lt (by exact_mod_cast hij) hy
  have hintersection : (⋂ n : ℕ, Set.Ioi (n : ℝ)) = ∅ := by
    ext y
    simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false]
    intro hy
    obtain ⟨n, hn⟩ := exists_nat_gt y
    exact (not_lt_of_ge hn.le) (hy n)
  have hlim : Tendsto (μtail ∘ fun n : ℕ => Set.Ioi (n : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop
      (fun n => (hsets n).nullMeasurableSet) hantiSets
      ⟨0, lt_top_iff_ne_top.mp (lt_of_le_of_lt
        (measure_mono (Set.subset_univ _)) hfinite)⟩
    simpa [hintersection] using h
  have hEq : ∀ n : ℕ,
      μtail (Set.Ioi (n : ℝ)) =
        ∫⁻ y in Set.Ioi (n : ℝ), tail y ∂volume := by
    intro n
    change (volume.withDensity density) (Set.Ioi (n : ℝ)) = _
    rw [withDensity_apply density measurableSet_Ioi]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp [density]
    have hypos : y ∈ Set.Ioi (0 : ℝ) :=
      lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ n) hy
    simp [hypos]
  have hEq' : ∀ n : ℕ,
      μtail (Set.Ioi (n : ℝ)) =
        ∫⁻ y in Set.Ioi (n : ℝ),
          (ν.withDensity (fun z : Set.Ioi (0 : ℝ) =>
            ENNReal.ofReal (Real.exp (aStar * z))))
            {z : Set.Ioi (0 : ℝ) | y < (z : ℝ)} ∂volume := by
    intro n
    simpa [tail, μa] using hEq n
  have hlim' : Tendsto (fun n : ℕ => μtail (Set.Ioi (n : ℝ))) atTop (𝓝 0) := by
    exact hlim
  exact Tendsto.congr' (Filter.Eventually.of_forall hEq') hlim'
end LISPowerLaw.Proofs.Lemma25

end
