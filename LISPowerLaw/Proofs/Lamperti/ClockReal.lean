module

public import LISPowerLaw.Proofs.Lamperti.ClockBasics

@[expose] public section

namespace LISPowerLaw.Proofs.Lamperti

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {F : ℝ → ℝ} {H : ℝ}

/-- The clock density is continuous wherever the positive path is continuous. -/
theorem lampertiDensity_continuousAt {h : ℝ}
    (hpos : 0 < F h) (hcont : ContinuousAt F h) :
    ContinuousAt (fun r => 1 / Real.sqrt (F r)) h := by
  have hsqrt : ContinuousAt (fun r => Real.sqrt (F r)) h := hcont.sqrt
  exact continuousAt_const.div hsqrt (ne_of_gt (Real.sqrt_pos.2 hpos))

/-- The real Lamperti density is integrable on every compact alive interval. -/
theorem lampertiDensity_integrableOn (hF : IsLampertiPath F H)
    {h : ℝ} (hh : 0 ≤ h) (hH : h < H) :
    IntegrableOn (fun r => 1 / Real.sqrt (F r)) (Set.Ioc (0 : ℝ) h) := by
  let f : ℝ → ℝ := fun r => 1 / Real.sqrt (F r)
  have hFm : Measurable F := hF.antitone.measurable
  have hf : Measurable f := by
    dsimp [f]
    exact measurable_const.div hFm.sqrt
  have hFh : 0 < F h := hF.pos_of_lt hh hH
  let C : ℝ := 1 / Real.sqrt (F h)
  have hf_bound : ∀ r ∈ Set.Ioc (0 : ℝ) h, ‖f r‖ ≤ C := by
    intro r hr
    have hrF : 0 < F r :=
      hF.pos_of_lt (le_of_lt hr.1) (lt_of_le_of_lt hr.2 hH)
    have hFr : F h ≤ F r := hF.antitone hr.2
    have hsqrt : Real.sqrt (F h) ≤ Real.sqrt (F r) := Real.sqrt_le_sqrt hFr
    have hratio : 1 / Real.sqrt (F r) ≤ 1 / Real.sqrt (F h) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.2 hFh) hsqrt
    rw [Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))]
    exact hratio
  have hmeasure : volume (Set.Ioc (0 : ℝ) h) < ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  exact IntegrableOn.of_bound hmeasure hf.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hf_bound))

/-- Before extinction, the ENNReal clock is the real integral of its density. -/
theorem clockOf_toReal_eq_lintegrand_integral (hF : IsLampertiPath F H)
    {h : ℝ} (hh : 0 ≤ h) (hH : h < H) :
    (clockOf F ⟨h, hh⟩).toReal =
      ∫ r in Set.Ioc (0 : ℝ) h, 1 / Real.sqrt (F r) := by
  let f : ℝ → ℝ := fun r => 1 / Real.sqrt (F r)
  have hFm : Measurable F := hF.antitone.measurable
  have hf : Measurable f := by
    dsimp [f]
    exact measurable_const.div hFm.sqrt
  have hFh : 0 < F h := hF.pos_of_lt hh hH
  let C : ℝ := 1 / Real.sqrt (F h)
  have hCpos : 0 < C := by
    dsimp [C]
    exact one_div_pos.mpr (Real.sqrt_pos.2 hFh)
  have hf_bound : ∀ r ∈ Set.Ioc (0 : ℝ) h, ‖f r‖ ≤ C := by
    intro r hr
    have hrF : 0 < F r :=
      hF.pos_of_lt (le_of_lt hr.1) (lt_of_le_of_lt hr.2 hH)
    have hFr : F h ≤ F r := hF.antitone hr.2
    have hsqrt : Real.sqrt (F h) ≤ Real.sqrt (F r) := Real.sqrt_le_sqrt hFr
    have hratio : 1 / Real.sqrt (F r) ≤ 1 / Real.sqrt (F h) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.2 hFh) hsqrt
    rw [Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))]
    exact hratio
  have hmeasure : volume (Set.Ioc (0 : ℝ) h) < ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hInt : IntegrableOn f (Set.Ioc (0 : ℝ) h) :=
    IntegrableOn.of_bound hmeasure hf.aestronglyMeasurable C
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hf_bound))
  have hf_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) h)] f :=
    Eventually.of_forall fun _ => one_div_nonneg.mpr (Real.sqrt_nonneg _)
  have hlin := ofReal_integral_eq_lintegral_ofReal hInt hf_nonneg
  have hclock : clockOf F ⟨h, hh⟩ =
      ∫⁻ r in Set.Ioc (0 : ℝ) h, ENNReal.ofReal (f r) := by
    rw [clockOf]
    change (∫⁻ r in Set.Ioc (0 : ℝ) h,
      (if F r = 0 then ⊤ else ENNReal.ofReal (1 / Real.sqrt (F r)))) = _
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hrF : 0 < F r :=
      hF.pos_of_lt (le_of_lt hr.1) (lt_of_le_of_lt hr.2 hH)
    simp [f, ne_of_gt hrF]
  rw [hclock, ← hlin, ENNReal.toReal_ofReal]
  exact integral_nonneg_of_ae hf_nonneg

/-- The real clock is the usual interval integral of its density. -/
theorem clockOf_toReal_eq_intervalIntegral (hF : IsLampertiPath F H)
    {h : ℝ} (hh : 0 ≤ h) (hH : h < H) :
    (clockOf F ⟨h, hh⟩).toReal =
      ∫ r in (0 : ℝ)..h, 1 / Real.sqrt (F r) := by
  rw [clockOf_toReal_eq_lintegrand_integral hF hh hH]
  exact (intervalIntegral.integral_of_le hh).symm

/-- At continuity points of the reciprocal-square-root density, its
indefinite integral has that density as derivative. -/
theorem lampertiDensity_indefinite_hasDerivAt (hF : IsLampertiPath F H)
    {h : ℝ} (hh : 0 ≤ h) (hH : h < H)
    (hcont : ContinuousAt (fun r => 1 / Real.sqrt (F r)) h) :
    HasDerivAt (fun t => ∫ r in (0 : ℝ)..t, 1 / Real.sqrt (F r))
      (1 / Real.sqrt (F h)) h := by
  let f : ℝ → ℝ := fun r => 1 / Real.sqrt (F r)
  have hInt : IntervalIntegrable f volume 0 h :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).2
      (lampertiDensity_integrableOn hF hh hH)
  have hFm : Measurable F := hF.antitone.measurable
  have hf : Measurable f := by
    dsimp [f]
    exact measurable_const.div hFm.sqrt
  have hmeas : StronglyMeasurableAtFilter f (𝓝 h) :=
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter
  simpa only [f] using intervalIntegral.integral_hasDerivAt_right hInt hmeas hcont

/-- At a continuity point of the density, the real Lamperti clock has the
density as its derivative. -/
theorem clockOf_toReal_hasDerivAt (hF : IsLampertiPath F H) {h : ℝ}
    (hh : 0 < h) (hH : h < H)
    (hcont : ContinuousAt (fun r => 1 / Real.sqrt (F r)) h) :
    HasDerivAt (fun t =>
      (clockOf F ⟨max t 0, le_max_right t 0⟩).toReal)
      (1 / Real.sqrt (F h)) h := by
  have hder := lampertiDensity_indefinite_hasDerivAt hF hh.le hH hcont
  have hevent : ∀ᶠ t in 𝓝 h, t ∈ Set.Ioo (0 : ℝ) H :=
    IsOpen.mem_nhds isOpen_Ioo ⟨hh, hH⟩
  have heq : (fun t => (clockOf F ⟨max t 0, le_max_right t 0⟩).toReal) =ᶠ[𝓝 h]
      (fun t => ∫ r in (0 : ℝ)..t, 1 / Real.sqrt (F r)) := by
    filter_upwards [hevent] with t ht
    simpa only [max_eq_left ht.1.le] using
      (clockOf_toReal_eq_intervalIntegral hF ht.1.le ht.2)
  exact hder.congr_of_eventuallyEq heq

end LISPowerLaw.Proofs.Lamperti

end
