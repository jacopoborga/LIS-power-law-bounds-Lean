module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import LISPowerLaw.Proofs.Lamperti.ClockReal
public import LISPowerLaw.Proofs.Lamperti.PathBasics

@[expose] public section

namespace LISPowerLaw.Proofs.Lamperti

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {F : ℝ → ℝ} {H : ℝ}

/-- Integrating the Lamperti density up to the clock of an alive point
recovers the original time. -/
theorem lamperti_area_at_clock (hF : IsLampertiPath F H) {h : ℝ}
    (hh : 0 < h) (hH : h < H) :
    ∫⁻ r in Set.Ioc (0 : ℝ) (clockOf F ⟨h, hh.le⟩).toReal,
      ENNReal.ofReal (Real.exp
        (-((fun u : ℝ≥0 => (xiOf F u).toReal) r.toNNReal) / 2)) =
        ENNReal.ofReal h := by
  let C : ℝ → ℝ := fun x =>
    (clockOf F ⟨max x 0, le_max_right x 0⟩).toReal
  let bad : Set ℝ := {x | ¬ ContinuousAt F x}
  let good : Set ℝ := Set.Ioc (0 : ℝ) h \ bad
  let q : ℝ → ℝ≥0∞ := fun r =>
    ENNReal.ofReal (Real.exp
      (-((fun u : ℝ≥0 => (xiOf F u).toReal) r.toNNReal) / 2))
  have hbad : bad.Countable := by
    dsimp [bad]
    exact hF.antitone.countable_not_continuousAt
  have hgood_meas : MeasurableSet good := by
    dsimp [good]
    exact measurableSet_Ioc.diff hbad.measurableSet
  have hCcont : ContinuousOn C (Set.Icc (0 : ℝ) h) :=
    clockOf_continuousOn_Icc hF hh.le hH
  have hCstrict : StrictMonoOn C (Set.Icc (0 : ℝ) h) := by
    intro x hx y hy hxy
    have hx' : x ∈ Set.Ico (0 : ℝ) H := ⟨hx.1, lt_of_le_of_lt hx.2 hH⟩
    have hy' : y ∈ Set.Ico (0 : ℝ) H := ⟨hy.1, lt_of_le_of_lt hy.2 hH⟩
    exact clockOf_toReal_strictMonoOn hF hx' hy' hxy
  have hC0 : C 0 = 0 := by
    simp [C, clockOf_zero]
  have hCh : C h = (clockOf F ⟨h, hh.le⟩).toReal := by
    simp [C, max_eq_left hh.le]
  have hImage : C '' Set.Ioc (0 : ℝ) h = Set.Ioc (C 0) (C h) :=
    hCcont.image_Ioc_of_strictMonoOn (by linarith) hCstrict
  have hImageGood : C '' good =ᵐ[volume] C '' Set.Ioc (0 : ℝ) h := by
    apply ae_eq_set.2
    constructor
    · have hempty : C '' good \ C '' Set.Ioc (0 : ℝ) h = ∅ := by
        ext y
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hy⟩
          exact hy ⟨x, hx.1, rfl⟩
        · simp
      simp [hempty]
    · refine measure_mono_null (t := C '' bad) ?_ ((hbad.image C).measure_zero volume)
      intro y hy
      rcases hy.1 with ⟨x, hxA, rfl⟩
      have hxBad : x ∈ bad := by
        by_contra hxNot
        exact hy.2 ⟨x, ⟨hxA, hxNot⟩, rfl⟩
      exact ⟨x, hxBad, rfl⟩
  have hderiv : ∀ x ∈ good,
      HasDerivWithinAt C (1 / Real.sqrt (F x)) good x := by
    intro x hx
    have hx0 : 0 < x := hx.1.1
    have hxh : x ≤ h := hx.1.2
    have hxH : x < H := lt_of_le_of_lt hxh hH
    have hFx : 0 < F x := hF.pos_of_lt hx0.le hxH
    have hcontF : ContinuousAt F x := by
      simpa [bad] using hx.2
    have hcontdensity : ContinuousAt (fun r => 1 / Real.sqrt (F r)) x :=
      lampertiDensity_continuousAt hFx hcontF
    have hder := clockOf_toReal_hasDerivAt hF hx0 hxH hcontdensity
    exact hder.hasDerivWithinAt
  have hmono : MonotoneOn C good := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hxy
    · rfl
    · exact (hCstrict ⟨hx.1.1.le, hx.1.2⟩ ⟨hy.1.1.le, hy.1.2⟩ hxy).le
  have hsubst := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    hgood_meas hderiv hmono q
  have hImage' : C '' Set.Ioc (0 : ℝ) h =
      Set.Ioc (0 : ℝ) (clockOf F ⟨h, hh.le⟩).toReal := by
    rw [hImage, hC0, hCh]
  have hareaImage :
      ∫⁻ r in Set.Ioc (0 : ℝ) (clockOf F ⟨h, hh.le⟩).toReal, q r =
        ∫⁻ r in C '' good, q r := by
    rw [← hImage']
    exact setLIntegral_congr hImageGood.symm
  have hpoint : ∀ x ∈ good,
      ENNReal.ofReal (1 / Real.sqrt (F x)) * q (C x) = 1 := by
    intro x hx
    have hx0 : 0 < x := hx.1.1
    have hxH : x < H := lt_of_le_of_lt hx.1.2 hH
    have hCx : C x = (clockOf F ⟨x, hx0.le⟩).toReal := by
      simp [C, max_eq_left hx0.le]
    have hCxNN : (C x).toNNReal = (clockOf F ⟨x, hx0.le⟩).toNNReal := by
      rw [hCx]
      exact ENNReal.toNNReal_toReal_eq _
    have hq : q (C x) = ENNReal.ofReal (Real.sqrt (F x)) := by
      dsimp [q]
      rw [hCxNN]
      exact xiOf_exp_at_clock_eq_sqrt hF hx0.le hxH
    rw [hq, ← ENNReal.ofReal_mul (by positivity)]
    rw [show (1 / Real.sqrt (F x)) * Real.sqrt (F x) = 1 by
      field_simp [ne_of_gt (Real.sqrt_pos.2 (hF.pos_of_lt hx0.le hxH))]]
    norm_num
  have hright :
      ∫⁻ x in good,
          ENNReal.ofReal (1 / Real.sqrt (F x)) * q (C x) = ENNReal.ofReal h := by
    calc
      ∫⁻ x in good,
          ENNReal.ofReal (1 / Real.sqrt (F x)) * q (C x) = volume good := by
        rw [setLIntegral_congr_fun hgood_meas hpoint]
        simp
      _ = volume (Set.Ioc (0 : ℝ) h) := by
        apply measure_congr
        apply ae_eq_set.2
        constructor
        · simp [good]
        · refine measure_mono_null (t := bad) ?_ (hbad.measure_zero volume)
          intro x hx
          change x ∈ Set.Ioc (0 : ℝ) h \ good at hx
          rcases hx with ⟨hxA, hxNotGood⟩
          have hxBad : x ∈ bad := by
            by_contra hxNotBad
            exact hxNotGood ⟨hxA, hxNotBad⟩
          exact hxBad
      _ = ENNReal.ofReal h := by rw [Real.volume_Ioc]; simp
  calc
    ∫⁻ r in Set.Ioc (0 : ℝ) (clockOf F ⟨h, hh.le⟩).toReal, q r
        = ∫⁻ r in C '' good, q r := hareaImage
    _ = ∫⁻ x in good,
          ENNReal.ofReal (1 / Real.sqrt (F x)) * q (C x) := hsubst
    _ = ENNReal.ofReal h := hright

/-- The clock area identity also holds at the initial time. -/
theorem lamperti_area_at_clock_nonneg (hF : IsLampertiPath F H) {h : ℝ}
    (hh : 0 ≤ h) (hH : h < H) :
    ∫⁻ r in Set.Ioc (0 : ℝ) (clockOf F ⟨h, hh⟩).toReal,
      ENNReal.ofReal (Real.exp
        (-((fun u : ℝ≥0 => (xiOf F u).toReal) r.toNNReal) / 2)) =
        ENNReal.ofReal h := by
  rcases hh.eq_or_lt with rfl | hhpos
  · simp [clockOf_zero]
  · exact lamperti_area_at_clock hF hhpos hH

/-- Enlarging the terminal time can only increase the Lamperti area. -/
theorem lamperti_area_mono (F : ℝ → ℝ) {u v : ℝ} (huv : u ≤ v) :
    ∫⁻ r in Set.Ioc (0 : ℝ) u,
      ENNReal.ofReal (Real.exp
        (-((fun t : ℝ≥0 => (xiOf F t).toReal) r.toNNReal) / 2)) ≤
    ∫⁻ r in Set.Ioc (0 : ℝ) v,
      ENNReal.ofReal (Real.exp
        (-((fun t : ℝ≥0 => (xiOf F t).toReal) r.toNNReal) / 2)) := by
  apply lintegral_mono_set
  intro r hr
  exact ⟨hr.1, le_trans hr.2 huv⟩

/-- A time no later than the clock at `h` has accumulated area at most `h`. -/
theorem lamperti_area_le_of_le_clock (hF : IsLampertiPath F H)
    {h : ℝ}
    (hh : 0 ≤ h) (hH : h < H) (u : ℝ≥0)
    (hu : (u : ℝ≥0∞) ≤ clockOf F ⟨h, hh⟩) :
    ∫⁻ r in Set.Ioc (0 : ℝ) (u : ℝ),
      ENNReal.ofReal (Real.exp
        (-((fun t : ℝ≥0 => (xiOf F t).toReal) r.toNNReal) / 2)) ≤
      ENNReal.ofReal h := by
  have hclockTop : clockOf F ⟨h, hh⟩ ≠ ⊤ :=
    clockOf_ne_top_of_lt hF hh hH
  have huNN : u ≤ (clockOf F ⟨h, hh⟩).toNNReal := by
    apply ENNReal.coe_le_coe.mp
    rw [ENNReal.coe_toNNReal hclockTop]
    exact hu
  have huReal : (u : ℝ) ≤ (clockOf F ⟨h, hh⟩).toReal := by
    exact_mod_cast huNN
  calc
    _ ≤ ∫⁻ r in Set.Ioc (0 : ℝ) (clockOf F ⟨h, hh⟩).toReal,
        ENNReal.ofReal (Real.exp
          (-((fun t : ℝ≥0 => (xiOf F t).toReal) r.toNNReal) / 2)) :=
      lamperti_area_mono _ huReal
    _ = ENNReal.ofReal h :=
      lamperti_area_at_clock_nonneg hF hh hH

/-- Every time whose accumulated area exceeds `h` lies after the clock at `h`. -/
theorem lamperti_threshold_lower_bound (hF : IsLampertiPath F H)
    {h : ℝ}
    (hh : 0 ≤ h) (hH : h < H) :
    clockOf F ⟨h, hh⟩ ≤
      ⨅ u ∈ {u : ℝ≥0 | 0 < u ∧ ENNReal.ofReal h <
        ∫⁻ r in Set.Ioc (0 : ℝ) (u : ℝ),
          ENNReal.ofReal (Real.exp
            (-((fun t : ℝ≥0 => (xiOf F t).toReal) r.toNNReal) / 2))},
        (u : ℝ≥0∞) := by
  apply le_iInf
  intro u
  apply le_iInf
  intro hu
  have hclocklt : clockOf F ⟨h, hh⟩ < (u : ℝ≥0∞) := by
    by_contra hnot
    have huarea := lamperti_area_le_of_le_clock hF hh hH u (le_of_not_gt hnot)
    exact (not_lt_of_ge huarea) hu.2
  exact hclocklt.le

/-- Clock values just after `h` belong to the strict superlevel set of area. -/
theorem lamperti_threshold_le_clock_after (hF : IsLampertiPath F H)
    {h k : ℝ}
    (hh : 0 ≤ h) (hhk : h < k) (hkH : k < H) :
    (⨅ u ∈ {u : ℝ≥0 | 0 < u ∧ ENNReal.ofReal h <
        ∫⁻ r in Set.Ioc (0 : ℝ) (u : ℝ),
          ENNReal.ofReal (Real.exp
            (-((fun t : ℝ≥0 => (xiOf F t).toReal) r.toNNReal) / 2))},
        (u : ℝ≥0∞)) ≤ clockOf F ⟨k, le_trans hh hhk.le⟩ := by
  let u : ℝ≥0 := (clockOf F ⟨k, le_trans hh hhk.le⟩).toNNReal
  have hclockTop : clockOf F ⟨k, le_trans hh hhk.le⟩ ≠ ⊤ :=
    clockOf_ne_top_of_lt hF (le_trans hh hhk.le) hkH
  have huCast : (u : ℝ≥0∞) = clockOf F ⟨k, le_trans hh hhk.le⟩ := by
    exact ENNReal.coe_toNNReal hclockTop
  have huEnd : (u : ℝ) = (clockOf F ⟨k, le_trans hh hhk.le⟩).toReal := by
    have h := congrArg ENNReal.toReal huCast
    simpa [u] using h
  have huPos : 0 < u := by
    have hclockPos := clockOf_pos_of_pos hF (le_trans hh hhk.le) hkH
      (lt_of_le_of_lt hh hhk)
    have : (0 : ℝ≥0∞) < (u : ℝ≥0∞) := by rw [huCast]; exact hclockPos
    exact_mod_cast this
  have harea := lamperti_area_at_clock_nonneg hF
    (le_trans hh hhk.le) hkH
  have huMem : u ∈ {u : ℝ≥0 | 0 < u ∧ ENNReal.ofReal h <
      ∫⁻ r in Set.Ioc (0 : ℝ) (u : ℝ),
        ENNReal.ofReal (Real.exp
          (-((fun t : ℝ≥0 => (xiOf F t).toReal) r.toNNReal) / 2))} := by
    refine ⟨huPos, ?_⟩
    rw [huEnd, harea]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hhk
  have hle : (⨅ u ∈ {u : ℝ≥0 | 0 < u ∧ ENNReal.ofReal h <
      ∫⁻ r in Set.Ioc (0 : ℝ) (u : ℝ),
        ENNReal.ofReal (Real.exp
          (-((fun t : ℝ≥0 => (xiOf F t).toReal) r.toNNReal) / 2))},
      (u : ℝ≥0∞)) ≤ (u : ℝ≥0∞) :=
    iInf_le_of_le u (iInf_le_of_le huMem le_rfl)
  rw [huCast] at hle
  exact hle

/-- Continuity of the clock gives the matching upper bound on the threshold infimum. -/
theorem lamperti_threshold_upper_bound (hF : IsLampertiPath F H)
    {h : ℝ}
    (hh : 0 ≤ h) (hH : h < H) :
    (⨅ u ∈ {u : ℝ≥0 | 0 < u ∧ ENNReal.ofReal h <
        ∫⁻ r in Set.Ioc (0 : ℝ) (u : ℝ),
          ENNReal.ofReal (Real.exp
            (-((fun t : ℝ≥0 => (xiOf F t).toReal) r.toNNReal) / 2))},
        (u : ℝ≥0∞)) ≤ clockOf F ⟨h, hh⟩ := by
  let T : ℝ≥0∞ := ⨅ u ∈ {u : ℝ≥0 | 0 < u ∧ ENNReal.ofReal h <
      ∫⁻ r in Set.Ioc (0 : ℝ) (u : ℝ),
        ENNReal.ofReal (Real.exp
          (-((fun t : ℝ≥0 => (xiOf F t).toReal) r.toNNReal) / 2))},
      (u : ℝ≥0∞)
  let C : ℝ → ℝ := fun x => (clockOf F ⟨max x 0, le_max_right x 0⟩).toReal
  have hIco : Set.Ico (0 : ℝ) H ∈ 𝓝[>] h := by
    have hHnbhd : Set.Iio H ∈ 𝓝 h := isOpen_Iio.mem_nhds hH
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds hHnbhd] with k hhk hkH
    exact ⟨le_trans hh hhk.le, hkH⟩
  have hfilter : 𝓝[>] h ≤ 𝓝[Set.Ico (0 : ℝ) H] h :=
    nhdsWithin_le_iff.mpr hIco
  have hcont : ContinuousWithinAt C (Set.Ico (0 : ℝ) H) h := by
    exact clockOf_continuousOn_Ico hF h ⟨hh, hH⟩
  have hlim : Tendsto C (𝓝[>] h) (𝓝 (C h)) :=
    hcont.tendsto.mono_left hfilter
  have hlimENN : Tendsto (fun k => ENNReal.ofReal (C k))
      (𝓝[>] h) (𝓝 (ENNReal.ofReal (C h))) := ENNReal.tendsto_ofReal hlim
  have hHwithin : Set.Iio H ∈ 𝓝[>] h :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hH)
  have hTle : ∀ᶠ k : ℝ in 𝓝[>] h, T ≤ ENNReal.ofReal (C k) := by
    filter_upwards [self_mem_nhdsWithin, hHwithin] with k hhk hkH
    have hk0 : 0 ≤ k := le_trans hh hhk.le
    have hclockTop : clockOf F ⟨k, hk0⟩ ≠ ⊤ :=
      clockOf_ne_top_of_lt hF hk0 hkH
    have hbound := lamperti_threshold_le_clock_after hF hh hhk hkH
    change T ≤ clockOf F ⟨k, hk0⟩ at hbound
    have hCk : C k = (clockOf F ⟨k, hk0⟩).toReal := by
      simp [C, max_eq_left hk0]
    rw [← ENNReal.ofReal_toReal hclockTop, ← hCk] at hbound
    exact hbound
  have hTleLimit : T ≤ ENNReal.ofReal (C h) := ge_of_tendsto hlimENN hTle
  have hclockTop : clockOf F ⟨h, hh⟩ ≠ ⊤ := clockOf_ne_top_of_lt hF hh hH
  rw [← ENNReal.ofReal_toReal hclockTop]
  simpa [T, C, max_eq_left hh] using hTleLimit

end LISPowerLaw.Proofs.Lamperti

end
