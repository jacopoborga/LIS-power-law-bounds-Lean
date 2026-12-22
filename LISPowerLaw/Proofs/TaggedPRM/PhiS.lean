module

public import LISPowerLaw.Proofs.Analytic.LevyDifferentiation
public import LISPowerLaw.Frozen.D65_levyMeasureSelected

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem phiS_eq_levyMeasureSelected (p : Set.Ioo (0 : ℝ) 1)
    (q : Set.Ioi (-(1 / 2 : ℝ))) :
    PhiS p q = ∫ x, (1 - Real.exp (-((q : ℝ) * (x : ℝ)))) * (1 : ℝ)
      ∂levyMeasureSelected p := by
  let f : Set.Ioi (0 : ℝ) → ℝ := fun x => 1 - Real.exp (-((q : ℝ) * (x : ℝ)))
  let d : Set.Ioi (0 : ℝ) → ℝ := fun x =>
    2 * Real.exp (x : ℝ) / Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3)
  let L : Set (Set.Ioi (0 : ℝ)) := {x | (x : ℝ) ≤ Real.log 2}
  let H : Set (Set.Ioi (0 : ℝ)) := {x | Real.log 2 < (x : ℝ)}
  let μ : Measure (Set.Ioi (0 : ℝ)) :=
    volume.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)
  have hL : MeasurableSet L := measurableSet_le measurable_subtypeVal measurable_const
  have hH : MeasurableSet H := measurableSet_lt measurable_const measurable_subtypeVal
  have hd : Measurable (fun x : Set.Ioi (0 : ℝ) => ENNReal.ofReal (d x)) := by
    apply ENNReal.measurable_ofReal.comp
    fun_prop
  have htop : ∀ᵐ x ∂μ, ENNReal.ofReal (d x) < ⊤ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  have hbase : Integrable (fun x : Set.Ioi (0 : ℝ) => f x * d x) μ := by
    have h := LISPowerLaw.Proofs.Analytic.integrableOn_levyIntegrand (q : ℝ) q.2
    have h' : IntegrableOn (fun x : ℝ =>
        (1 - Real.exp (-((q : ℝ) * x))) *
          (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)))
        (Set.Ioi (0 : ℝ)) := by
      simpa using h
    have h'' := (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp h'
    convert h'' using 1
    funext x
    simp [f, d]
  have hbaseL : Integrable
      (fun x : Set.Ioi (0 : ℝ) => (ENNReal.ofReal (d x)).toReal • f x) (μ.restrict L) := by
    have h : Integrable (fun x : Set.Ioi (0 : ℝ) => f x * d x) (μ.restrict L) := hbase.restrict
    apply h.congr
    filter_upwards [] with x
    rw [ENNReal.toReal_ofReal (by dsimp [d]; positivity), smul_eq_mul]
    ring
  have hbaseH : Integrable
      (fun x : Set.Ioi (0 : ℝ) => (ENNReal.ofReal (d x)).toReal • f x) (μ.restrict H) := by
    have h : Integrable (fun x : Set.Ioi (0 : ℝ) => f x * d x) (μ.restrict H) := hbase.restrict
    apply h.congr
    filter_upwards [] with x
    rw [ENNReal.toReal_ofReal (by dsimp [d]; positivity), smul_eq_mul]
    ring
  have hlow : Integrable f (levyMeasureTagged.restrict L) := by
    rw [levyMeasureTagged, restrict_withDensity hL]
    have htopL : ∀ᵐ x ∂μ.restrict L, ENNReal.ofReal (d x) < ⊤ := by
      filter_upwards [ae_restrict_of_ae htop] with x hx
      exact hx
    exact (integrable_withDensity_iff_integrable_smul' hd htopL).2 hbaseL
  have hhigh : Integrable f (levyMeasureTagged.restrict H) := by
    rw [levyMeasureTagged, restrict_withDensity hH]
    have htopH : ∀ᵐ x ∂μ.restrict H, ENNReal.ofReal (d x) < ⊤ := by
      filter_upwards [ae_restrict_of_ae htop] with x hx
      exact hx
    exact (integrable_withDensity_iff_integrable_smul' hd htopH).2 hbaseH
  have hscaled : Integrable f ((Real.toNNReal p : ℝ≥0∞) • levyMeasureTagged.restrict H) := by
    exact hhigh.smul_measure (by simp)
  have hlowInt : ∫ x, f x ∂levyMeasureTagged.restrict L = ∫ x in L, f x * d x ∂μ := by
    rw [levyMeasureTagged, restrict_withDensity hL,
      integral_withDensity_eq_integral_toReal_smul hd]
    · apply integral_congr_ae
      filter_upwards [] with x
      rw [ENNReal.toReal_ofReal (by dsimp [d]; positivity), smul_eq_mul]
      ac_rfl
    · exact ae_restrict_of_ae htop
  have hhighInt : ∫ x, f x ∂levyMeasureTagged.restrict H = ∫ x in H, f x * d x ∂μ := by
    rw [levyMeasureTagged, restrict_withDensity hH,
      integral_withDensity_eq_integral_toReal_smul hd]
    · apply integral_congr_ae
      filter_upwards [] with x
      rw [ENNReal.toReal_ofReal (by dsimp [d]; positivity), smul_eq_mul]
      ac_rfl
    · exact ae_restrict_of_ae htop
  have hRHS : ∫ x, f x ∂levyMeasureSelected p =
      ∫ x in L, f x * d x ∂μ + (p : ℝ) * ∫ x in H, f x * d x ∂μ := by
    change ∫ x, f x ∂(levyMeasureTagged.restrict L +
      (Real.toNNReal p : ℝ≥0∞) • levyMeasureTagged.restrict H) = _
    rw [integral_add_measure hlow hscaled, integral_smul_measure, hlowInt, hhighInt]
    congr 1
    · simp [ENNReal.coe_toReal, Real.toNNReal_of_nonneg p.2.1.le]
  let g : Set.Ioi (0 : ℝ) → ℝ := fun x => f x * d x
  have hsplit : ∀ x : Set.Ioi (0 : ℝ),
      f x * (Set.Ioc (0 : ℝ) (Real.log 2)).indicator (fun _ => (1 : ℝ)) x * d x +
        f x * ((p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x) * d x =
      (L.indicator g x) + (p : ℝ) • (H.indicator g x) := by
    intro x
    by_cases hx : (x : ℝ) ≤ Real.log 2
    · have hxpos : 0 < (x : ℝ) := x.2
      simp [L, H, g, f, d, Set.indicator, hx, hxpos]
      ring_nf
    · have hxH : Real.log 2 < (x : ℝ) := lt_of_not_ge hx
      simp [L, H, g, f, d, Set.indicator, hx, hxH]
      ring
  have hLHS : LISPowerLaw.Proofs.Analytic.phiSIntegralExtension p (q : ℝ) =
      ∫ x in L, g x ∂μ + (p : ℝ) * ∫ x in H, g x ∂μ := by
    rw [LISPowerLaw.Proofs.Analytic.phiSIntegralExtension,
      ← integral_subtype_comap measurableSet_Ioi]
    have hIL : Integrable (L.indicator g) μ := hbase.indicator hL
    have hIH : Integrable (H.indicator g) μ := hbase.indicator hH
    calc
      _ = ∫ x, L.indicator g x + (p : ℝ) • H.indicator g x ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        calc
          _ = f x * (Set.Ioc (0 : ℝ) (Real.log 2)).indicator (fun _ => (1 : ℝ)) x * d x +
              f x * ((p : ℝ) * (Set.Ioi (Real.log 2)).indicator (fun _ => (1 : ℝ)) x) * d x := by
            simp [LISPowerLaw.Proofs.Analytic.levySWeight,
              LISPowerLaw.Proofs.Analytic.levyDensity, f, d]
            ring
          _ = L.indicator g x + (p : ℝ) • H.indicator g x := hsplit x
      _ = ∫ x, L.indicator g x ∂μ + ∫ x, (p : ℝ) • H.indicator g x ∂μ :=
        integral_add hIL (hIH.const_mul (p : ℝ))
      _ = ∫ x in L, g x ∂μ + (p : ℝ) * ∫ x in H, g x ∂μ := by
        rw [integral_indicator hL, integral_smul, integral_indicator hH]
        rfl
  calc
    PhiS p q = LISPowerLaw.Proofs.Analytic.phiSIntegralExtension p (q : ℝ) :=
      (LISPowerLaw.Proofs.Analytic.phiSIntegralExtension_eq_PhiS p q).symm
    _ = ∫ x, f x ∂levyMeasureSelected p := by rw [hLHS, ← hRHS]
    _ = ∫ x, (1 - Real.exp (-((q : ℝ) * (x : ℝ)))) * (1 : ℝ)
        ∂levyMeasureSelected p := by simp [f]

end LISPowerLaw.Proofs.TaggedPRM

end
