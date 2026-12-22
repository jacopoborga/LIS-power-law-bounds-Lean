module

public import LISPowerLaw.Proofs.Lamperti.PathBasics
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

namespace LISPowerLaw.Proofs.Lamperti

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {F G : ℝ → ℝ} {H H' : ℝ}

/-- Under the concatenation scaling, the shifted path is alive exactly while
the rescaled tail path is alive. -/
theorem concat_alive_iff (hF : IsLampertiPath F H) (hG : IsLampertiPath G H')
    {a r : ℝ} (ha : 0 ≤ a) (haH : a < H) (hr : 0 ≤ r)
    (hscale : F (a + r) = F a * G (r / Real.sqrt (F a))) :
    (0 < F (a + r) ↔ r / Real.sqrt (F a) < H') := by
  have hFa : 0 < F a := hF.pos_of_lt ha haH
  have hrscaled : 0 ≤ r / Real.sqrt (F a) :=
    div_nonneg hr (Real.sqrt_nonneg _)
  rw [hscale, mul_pos_iff_of_pos_left hFa, hG.pos_iff _ hrscaled]

/-- The scaling law forces the remaining lifetime to scale by the square root
of the path value at the concatenation point. -/
theorem concat_horizon_eq (hF : IsLampertiPath F H) (hG : IsLampertiPath G H')
    {a : ℝ} (ha : 0 ≤ a) (haH : a < H)
    (hscale : ∀ r, 0 ≤ r →
      F (a + r) = F a * G (r / Real.sqrt (F a))) :
    H = a + Real.sqrt (F a) * H' := by
  have hFa : 0 < F a := hF.pos_of_lt ha haH
  have hc : 0 < Real.sqrt (F a) := Real.sqrt_pos.2 hFa
  apply le_antisymm
  · by_contra hn
    have hgap : Real.sqrt (F a) * H' < H - a := by linarith
    let r : ℝ := ((H - a) + Real.sqrt (F a) * H') / 2
    have hr0 : 0 ≤ r := by
      dsimp [r]
      have hHa : 0 < H - a := by linarith
      have hH' : 0 < H' := hG.pos_H
      positivity
    have hrscaled : H' < r / Real.sqrt (F a) := by
      rw [lt_div_iff₀ hc]
      dsimp [r]
      nlinarith
    have hnotpos : ¬ 0 < F (a + r) := by
      intro hpos
      have hlt := (concat_alive_iff hF hG ha haH hr0 (hscale r hr0)).1 hpos
      exact (not_lt_of_ge (le_of_lt hrscaled)) hlt
    have hzero : F (a + r) = 0 :=
      le_antisymm (le_of_not_gt hnotpos) (hF.nonneg _)
    have hendpoint : H ≤ a + r := by
      have hlt : ¬ a + r < H := by
        intro hend
        exact hnotpos ((hF.pos_iff (a + r)
          (le_trans ha (le_add_of_nonneg_right hr0))).2 hend)
      exact le_of_not_gt hlt
    dsimp [r] at hendpoint
    linarith
  · by_contra hn
    have hgap : H - a < Real.sqrt (F a) * H' := by linarith
    let r : ℝ := ((H - a) + Real.sqrt (F a) * H') / 2
    have hr0 : 0 ≤ r := by
      dsimp [r]
      have hHa : 0 < H - a := by linarith
      have hH' : 0 < H' := hG.pos_H
      positivity
    have hrscaled : r / Real.sqrt (F a) < H' := by
      rw [div_lt_iff₀ hc]
      dsimp [r]
      nlinarith
    have hpos : 0 < F (a + r) :=
      (concat_alive_iff hF hG ha haH hr0 (hscale r hr0)).2 hrscaled
    have hendpoint : a + r < H :=
      (hF.pos_iff (a + r) (le_trans ha (le_add_of_nonneg_right hr0))).1 hpos
    dsimp [r] at hendpoint
    linarith

/-- A finite clock threshold is attained at the inverse clock time. -/
theorem clockOf_eq_at_inverse (hF : IsLampertiPath F H) (u : ℝ≥0)
    (hu : xiOf F u ≠ ⊤) :
    clockOf F ⟨sInf {x : ℝ | ∃ hx : 0 ≤ x,
      (u : ℝ≥0∞) < clockOf F ⟨x, hx⟩},
      inverse_clock_nonneg hF u⟩ = u := by
  let S : Set ℝ := {x : ℝ | ∃ hx : 0 ≤ x,
    (u : ℝ≥0∞) < clockOf F ⟨x, hx⟩}
  let a : ℝ := sInf S
  have hS : S.Nonempty := inverse_clock_nonempty hF u
  have hbelow : BddBelow S := ⟨0, fun _ hx => hx.choose⟩
  have ha0 : 0 ≤ a := inverse_clock_nonneg hF u
  have haH : a < H := (inverse_clock_lt_H_iff hF u).2
    ((xiOf_ne_top_iff hF u).1 hu)
  let C : ℝ → ℝ := fun x => (clockOf F ⟨max x 0, le_max_right x 0⟩).toReal
  have hCcont : ContinuousWithinAt C (Set.Ico (0 : ℝ) H) a :=
    clockOf_continuousOn_Ico hF a ⟨ha0, haH⟩
  have hCa : C a = (clockOf F ⟨a, ha0⟩).toReal := by
    simp [C, max_eq_left ha0]
  have hclockTop : clockOf F ⟨a, ha0⟩ ≠ ⊤ :=
    clockOf_ne_top_of_lt hF ha0 haH
  have hUreal : ∀ x ∈ Set.Ico (0 : ℝ) H,
      x ∈ S → (u : ℝ) < C x := by
    intro x hx hxS
    rcases hxS with ⟨hx0, hxclock⟩
    have hxTop : clockOf F ⟨x, hx0⟩ ≠ ⊤ := clockOf_ne_top_of_lt hF hx0 hx.2
    have hxNN : u < (clockOf F ⟨x, hx0⟩).toNNReal := by
      apply ENNReal.coe_lt_coe.mp
      rw [ENNReal.coe_toNNReal hxTop]
      exact hxclock
    have hCx : C x = (clockOf F ⟨x, hx0⟩).toReal := by
      simp [C, max_eq_left hx0]
    rw [hCx]
    exact_mod_cast hxNN
  have hlower : ∀ x ∈ S, a ≤ x := by
    intro x hx
    exact csInf_le hbelow hx
  have hUle : (u : ℝ) ≤ C a := by
    by_contra hn
    have hCaLt : C a < (u : ℝ) := lt_of_not_ge hn
    have hnear : {x : ℝ | C x < (u : ℝ)} ∈ 𝓝[Set.Ico (0 : ℝ) H] a :=
      hCcont.eventually (isOpen_Iio.mem_nhds hCaLt)
    rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnear with ⟨U, hU, hUsub⟩
    rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
    let y : ℝ := a + min ε (H - a) / 2
    have hay : a < y := by
      dsimp [y]
      have hHa : 0 < H - a := sub_pos.mpr haH
      have hminpos : 0 < min ε (H - a) := lt_min hε hHa
      linarith
    have hyH : y < H := by
      dsimp [y]
      have hHa : 0 < H - a := sub_pos.mpr haH
      have hmin : min ε (H - a) ≤ H - a := min_le_right _ _
      linarith
    have hmemS : ∃ x ∈ S, x < y := by
      by_contra hnS
      have hly : ∀ x ∈ S, y ≤ x := by
        intro x hx
        exact le_of_not_gt (fun hxy => hnS ⟨x, hx, hxy⟩)
      have : y ≤ sInf S := le_csInf hS hly
      exact (not_le_of_gt hay) (by simpa [a] using this)
    rcases hmemS with ⟨x, hxS, hxy⟩
    have hxa : a ≤ x := hlower x hxS
    have hx0 : 0 ≤ x := hxS.choose
    have hxH : x < H := lt_trans hxy hyH
    have hxball : x ∈ Metric.ball a ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      dsimp [y] at hxy
      have hminε : min ε (H - a) / 2 < ε := by
        have hmin : min ε (H - a) ≤ ε := min_le_left _ _
        linarith
      rw [abs_of_nonneg (sub_nonneg.mpr hxa)]
      linarith
    have hxU : x ∈ U := hball hxball
    have hCxlt : C x < (u : ℝ) := hUsub ⟨hxU, ⟨hx0, hxH⟩⟩
    have hUx := hUreal x ⟨hx0, hxH⟩ hxS
    exact (not_lt_of_ge (le_of_lt hUx)) hCxlt
  have hUge : (u : ℝ) ≥ C a := by
    by_contra hn
    have hCaLt : (u : ℝ) < C a := lt_of_not_ge hn
    have hnear : {x : ℝ | (u : ℝ) < C x} ∈ 𝓝[Set.Ico (0 : ℝ) H] a :=
      hCcont.eventually (isOpen_Ioi.mem_nhds hCaLt)
    rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnear with ⟨U, hU, hUsub⟩
    rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
    have haPos : 0 < a := by
      by_contra hn0
      have : a = 0 := le_antisymm (le_of_not_gt hn0) ha0
      have hCzero : C a = 0 := by rw [this]; simp [C, clockOf_zero]
      rw [hCzero] at hCaLt
      exact (not_lt_of_ge (show (0 : ℝ) ≤ (u : ℝ) by positivity)) hCaLt
    let x : ℝ := a - min ε a / 2
    have hx0 : 0 ≤ x := by
      dsimp [x]
      have hmin : min ε a ≤ a := min_le_right _ _
      linarith
    have hxa : x < a := by
      dsimp [x]
      have hmina : 0 < min ε a := lt_min hε haPos
      linarith
    have hxH : x < H := lt_trans hxa haH
    have hxball : x ∈ Metric.ball a ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [abs_of_nonpos (sub_nonpos.mpr hxa.le)]
      dsimp [x]
      have hminε : min ε a / 2 < ε := by
        have hmin : min ε a ≤ ε := min_le_left _ _
        linarith
      linarith
    have hxU : x ∈ U := hball hxball
    have hCxgt : (u : ℝ) < C x := hUsub ⟨hxU, ⟨hx0, hxH⟩⟩
    have hxS : x ∈ S := by
      refine ⟨hx0, ?_⟩
      have hxTop : clockOf F ⟨x, hx0⟩ ≠ ⊤ := clockOf_ne_top_of_lt hF hx0 hxH
      have hCx : C x = (clockOf F ⟨x, hx0⟩).toReal := by
        simp [C, max_eq_left hx0]
      rw [hCx] at hCxgt
      have hxNN : u < (clockOf F ⟨x, hx0⟩).toNNReal := by exact_mod_cast hCxgt
      exact (ENNReal.coe_lt_coe.mpr hxNN).trans_eq (ENNReal.coe_toNNReal hxTop)
    have hax := hlower x hxS
    exact (not_lt_of_ge hax) hxa
  have hreal : (u : ℝ) = (clockOf F ⟨a, ha0⟩).toReal := by
    calc
      (u : ℝ) = C a := le_antisymm hUle hUge
      _ = (clockOf F ⟨a, ha0⟩).toReal := hCa
  have hcast : ((u : ℝ≥0∞)) = clockOf F ⟨a, ha0⟩ := by
    exact (ENNReal.toReal_eq_toReal_iff' ENNReal.coe_ne_top hclockTop).mp
      (by simpa only [ENNReal.coe_toReal] using hreal)
  exact hcast.symm
/-- Before extinction, the clock after a concatenation point is the sum of the
initial clock and the rescaled tail clock. -/
theorem clockOf_concat_segment (hF : IsLampertiPath F H)
    (hG : IsLampertiPath G H') {a b : ℝ}
    (ha : 0 ≤ a) (haH : a < H) (hb : 0 ≤ b) (hbH : b < H')
    (hscale : ∀ r, 0 ≤ r →
      F (a + r) = F a * G (r / Real.sqrt (F a))) :
    clockOf F ⟨a + Real.sqrt (F a) * b,
      le_trans ha (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) hb))⟩ =
      clockOf F ⟨a, ha⟩ + clockOf G ⟨b, hb⟩ := by
  let c : ℝ := Real.sqrt (F a)
  have hFa : 0 < F a := hF.pos_of_lt ha haH
  have hc : 0 < c := by dsimp [c]; exact Real.sqrt_pos.2 hFa
  have hHsplit := concat_horizon_eq hF hG ha haH hscale
  have habH : a + c * b < H := by
    rw [hHsplit]
    dsimp [c]
    nlinarith [mul_pos (Real.sqrt_pos.2 hFa) (sub_pos.mpr hbH)]
  let L : ℝ → ℝ := fun y => a + c * y
  let fF : ℝ → ℝ≥0∞ := fun x =>
    if F x = 0 then ⊤ else ENNReal.ofReal (1 / Real.sqrt (F x))
  let fG : ℝ → ℝ≥0∞ := fun y =>
    if G y = 0 then ⊤ else ENNReal.ofReal (1 / Real.sqrt (G y))
  have hLcont : ContinuousOn L (Set.Icc (0 : ℝ) b) := by
    exact continuous_const.add (continuous_const.mul continuous_id) |>.continuousOn
  have hLstrict : StrictMonoOn L (Set.Icc (0 : ℝ) b) := by
    intro x hx y hy hxy
    dsimp [L]
    nlinarith [mul_lt_mul_of_pos_left hxy hc]
  have hL0 : L 0 = a := by simp [L]
  have hLb : L b = a + c * b := by rfl
  have hImage : L '' Set.Ioc (0 : ℝ) b = Set.Ioc a (a + c * b) := by
    simpa [hL0, hLb] using
      hLcont.image_Ioc_of_strictMonoOn (by linarith) hLstrict
  have hLderiv : ∀ y ∈ Set.Ioc (0 : ℝ) b,
      HasDerivWithinAt L c (Set.Ioc (0 : ℝ) b) y := by
    intro y hy
    dsimp [L]
    simpa using ((hasDerivAt_id y).const_mul c).const_add a |>.hasDerivWithinAt
  have hLmono : MonotoneOn L (Set.Ioc (0 : ℝ) b) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hxy
    · rfl
    · exact (hLstrict ⟨le_of_lt hx.1, hx.2⟩ ⟨le_of_lt hy.1, hy.2⟩ hxy).le
  have hFpos : ∀ y ∈ Set.Ioc (0 : ℝ) b, 0 < F (L y) := by
    intro y hy
    have hyH' : y < H' := lt_of_le_of_lt hy.2 hbH
    have hGy : 0 < G y := hG.pos_of_lt (le_of_lt hy.1) hyH'
    have hratio : c * y / Real.sqrt (F a) = y := by
      dsimp [c]
      field_simp [ne_of_gt (Real.sqrt_pos.2 hFa)]
    have hpath : F (L y) = F a * G y := by
      dsimp [L]
      have hs := hscale (c * y) (mul_nonneg hc.le hy.1.le)
      rw [hratio] at hs
      exact hs
    rw [hpath]
    exact mul_pos hFa hGy
  have hsubst := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    measurableSet_Ioc hLderiv hLmono fF
  have hpoint : ∀ y ∈ Set.Ioc (0 : ℝ) b,
      ENNReal.ofReal c * fF (L y) = fG y := by
    intro y hy
    have hGy : 0 < G y :=
      hG.pos_of_lt (le_of_lt hy.1) (lt_of_le_of_lt hy.2 hbH)
    have hFy := hFpos y hy
    have hpath : F (L y) = F a * G y := by
      have hratio : c * y / Real.sqrt (F a) = y := by
        dsimp [c]
        field_simp [ne_of_gt (Real.sqrt_pos.2 hFa)]
      dsimp [L]
      have hs := hscale (c * y) (mul_nonneg hc.le hy.1.le)
      rw [hratio] at hs
      exact hs
    simp [fF, fG, ne_of_gt hGy, hpath, ne_of_gt hFa]
    rw [← ENNReal.ofReal_mul (le_of_lt hc)]
    congr 1
    rw [Real.sqrt_mul hFa.le]
    dsimp [c]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hFa), ne_of_gt (Real.sqrt_pos.2 hGy)]
  have hinterval :
      ∫⁻ x in Set.Ioc a (a + c * b), fF x = clockOf G ⟨b, hb⟩ := by
    rw [← hImage, hsubst]
    rw [setLIntegral_congr_fun measurableSet_Ioc hpoint]
    rfl
  have hsplit := clockOf_add F (a := ⟨a, ha⟩)
    (b := ⟨a + c * b, le_trans ha (le_add_of_nonneg_right (mul_nonneg hc.le hb))⟩)
    (le_add_of_nonneg_right (mul_nonneg hc.le hb))
  rw [show (fun x => if F x = 0 then ⊤ else ENNReal.ofReal (1 / Real.sqrt (F x))) = fF by rfl] at hsplit
  rw [hinterval] at hsplit
  exact hsplit
/-- At finite clock parameters, the logarithmic Lamperti values add under
concatenation. -/
theorem xiOf_concat_finite (hF : IsLampertiPath F H)
    (hG : IsLampertiPath G H') (u v : ℝ≥0)
    (hu : xiOf F u ≠ ⊤) (hv : xiOf G v ≠ ⊤)
    (hscale : ∀ r, 0 ≤ r →
      F (sInf {h : ℝ | ∃ hh : 0 ≤ h,
          (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩} + r) =
        F (sInf {h : ℝ | ∃ hh : 0 ≤ h,
          (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩}) *
          G (r / Real.sqrt (F (sInf {h : ℝ | ∃ hh : 0 ≤ h,
            (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩})))) :
    xiOf F (u + v) = xiOf F u + xiOf G v := by
  let a : ℝ := sInf {x : ℝ | ∃ hx : 0 ≤ x,
    (u : ℝ≥0∞) < clockOf F ⟨x, hx⟩}
  let b : ℝ := sInf {y : ℝ | ∃ hy : 0 ≤ y,
    (v : ℝ≥0∞) < clockOf G ⟨y, hy⟩}
  have ha0 : 0 ≤ a := inverse_clock_nonneg hF u
  have hb0 : 0 ≤ b := inverse_clock_nonneg hG v
  have haH : a < H := (inverse_clock_lt_H_iff hF u).2
    ((xiOf_ne_top_iff hF u).1 hu)
  have hbH : b < H' := (inverse_clock_lt_H_iff hG v).2
    ((xiOf_ne_top_iff hG v).1 hv)
  have haClock : clockOf F ⟨a, ha0⟩ = (u : ℝ≥0∞) := by
    simpa [a] using clockOf_eq_at_inverse hF u hu
  have hbClock : clockOf G ⟨b, hb0⟩ = (v : ℝ≥0∞) := by
    simpa [b] using clockOf_eq_at_inverse hG v hv
  have hFa : 0 < F a := hF.pos_of_lt ha0 haH
  have hGb : 0 < G b := hG.pos_of_lt hb0 hbH
  let c : ℝ := Real.sqrt (F a)
  have hc : 0 < c := by dsimp [c]; exact Real.sqrt_pos.2 hFa
  have hend0 : 0 ≤ a + c * b :=
    le_trans ha0 (le_add_of_nonneg_right (mul_nonneg hc.le hb0))
  have hendH : a + c * b < H := by
    rw [concat_horizon_eq hF hG ha0 haH (by simpa [a] using hscale)]
    dsimp [c]
    nlinarith [mul_pos (Real.sqrt_pos.2 hFa) (sub_pos.mpr hbH)]
  have hsplit := clockOf_concat_segment hF hG ha0 haH hb0 hbH
    (by simpa [a] using hscale)
  have hclock : clockOf F ⟨a + c * b, hend0⟩ =
      ((u + v : ℝ≥0) : ℝ≥0∞) := by
    simpa [c, haClock, hbClock] using hsplit
  have huparam : (clockOf F ⟨a, ha0⟩).toNNReal = u := by
    rw [haClock]
    simp
  have hvparam : (clockOf G ⟨b, hb0⟩).toNNReal = v := by
    rw [hbClock]
    simp
  have hendparam : (clockOf F ⟨a + c * b, hend0⟩).toNNReal = u + v := by
    rw [hclock]
    exact ENNReal.toNNReal_coe _
  have hxiU := xiOf_at_clock hF ha0 haH
  have hxiV := xiOf_at_clock hG hb0 hbH
  have hxiEnd := xiOf_at_clock hF hend0 hendH
  rw [huparam] at hxiU
  rw [hvparam] at hxiV
  rw [hendparam] at hxiEnd
  have hpath : F (a + c * b) = F a * G b := by
    have hratio : c * b / Real.sqrt (F a) = b := by
      dsimp [c]
      field_simp [ne_of_gt (Real.sqrt_pos.2 hFa)]
    change F (sInf {h : ℝ | ∃ hh : 0 ≤ h,
      (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩} + c * b) =
      F (sInf {h : ℝ | ∃ hh : 0 ≤ h,
        (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩}) * G b
    have hratio' : c * b / Real.sqrt (F (sInf {h : ℝ | ∃ hh : 0 ≤ h,
        (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩})) = b := by
      simpa [a] using hratio
    simpa only [hratio'] using hscale (c * b) (mul_nonneg hc.le hb0)
  rw [hxiEnd, hxiU, hxiV]
  congr 1
  rw [hpath, Real.log_mul (ne_of_gt hFa) (ne_of_gt hGb)]
  ring

/-- An infinite tail value forces the concatenated transform to be infinite. -/
theorem xiOf_concat_top (hF : IsLampertiPath F H)
    (hG : IsLampertiPath G H') (u v : ℝ≥0)
    (hu : xiOf F u ≠ ⊤) (hv : xiOf G v = ⊤)
    (hscale : ∀ r, 0 ≤ r →
      F (sInf {h : ℝ | ∃ hh : 0 ≤ h,
          (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩} + r) =
        F (sInf {h : ℝ | ∃ hh : 0 ≤ h,
          (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩}) *
          G (r / Real.sqrt (F (sInf {h : ℝ | ∃ hh : 0 ≤ h,
            (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩})))) :
    xiOf F (u + v) = ⊤ := by
  by_contra hfinite
  let a : ℝ := sInf {x : ℝ | ∃ hx : 0 ≤ x,
    (u : ℝ≥0∞) < clockOf F ⟨x, hx⟩}
  let x : ℝ := sInf {z : ℝ | ∃ hz : 0 ≤ z,
    ((u + v : ℝ≥0) : ℝ≥0∞) < clockOf F ⟨z, hz⟩}
  have ha0 : 0 ≤ a := inverse_clock_nonneg hF u
  have hx0 : 0 ≤ x := inverse_clock_nonneg hF (u + v)
  have haH : a < H := (inverse_clock_lt_H_iff hF u).2
    ((xiOf_ne_top_iff hF u).1 hu)
  have hxH : x < H := (inverse_clock_lt_H_iff hF (u + v)).2
    ((xiOf_ne_top_iff hF (u + v)).1 hfinite)
  have haClock : clockOf F ⟨a, ha0⟩ = (u : ℝ≥0∞) := by
    simpa [a] using clockOf_eq_at_inverse hF u hu
  have hxClock : clockOf F ⟨x, hx0⟩ = ((u + v : ℝ≥0) : ℝ≥0∞) := by
    simpa [x] using clockOf_eq_at_inverse hF (u + v) hfinite
  have hax : a ≤ x := by
    dsimp [a, x]
    exact inverse_clock_mono hF (show u ≤ u + v from le_add_of_nonneg_right v.2)
  have hFa : 0 < F a := hF.pos_of_lt ha0 haH
  have hFx : 0 < F x := hF.pos_of_lt hx0 hxH
  let c : ℝ := Real.sqrt (F a)
  let y : ℝ := (x - a) / c
  have hc : 0 < c := by dsimp [c]; exact Real.sqrt_pos.2 hFa
  have hy0 : 0 ≤ y := by
    dsimp [y]
    exact div_nonneg (sub_nonneg.mpr hax) hc.le
  have hratio : (x - a) / Real.sqrt (F a) = y := by rfl
  have hpath : F x = F a * G y := by
    have hs := hscale (x - a) (sub_nonneg.mpr hax)
    have hleft : a + (x - a) = x := by ring
    rw [hleft, hratio] at hs
    exact hs
  have hGy : 0 < G y := (mul_pos_iff_of_pos_left hFa).mp (by simpa [hpath] using hFx)
  have hyH : y < H' := (hG.pos_iff y hy0).mp hGy
  have hyrepr : a + c * y = x := by
    dsimp [y]
    field_simp [ne_of_gt hc]
    ring
  have hsegment := clockOf_concat_segment hF hG ha0 haH hy0 hyH
    (by simpa [a] using hscale)
  have hclockSplit : clockOf F ⟨x, hx0⟩ =
      clockOf F ⟨a, ha0⟩ + clockOf G ⟨y, hy0⟩ := by
    simpa [c, hyrepr] using hsegment
  have hyClock : clockOf G ⟨y, hy0⟩ = (v : ℝ≥0∞) := by
    have hsum : (↑u : ℝ≥0∞) + clockOf G ⟨y, hy0⟩ = (↑u : ℝ≥0∞) + (↑v : ℝ≥0∞) := by
      simpa [haClock, hxClock, add_comm] using hclockSplit.symm
    have hgyTop : clockOf G ⟨y, hy0⟩ ≠ ⊤ := clockOf_ne_top_of_lt hG hy0 hyH
    have hsum' := congrArg ENNReal.toNNReal hsum
    rw [ENNReal.toNNReal_add ENNReal.coe_ne_top hgyTop,
      ENNReal.toNNReal_add ENNReal.coe_ne_top ENNReal.coe_ne_top,
      ENNReal.toNNReal_coe, ENNReal.toNNReal_coe] at hsum'
    have hgyNN : (clockOf G ⟨y, hy0⟩).toNNReal = v := add_left_cancel hsum'
    exact (ENNReal.toNNReal_eq_toNNReal_iff' hgyTop ENNReal.coe_ne_top).mp hgyNN
  let z : ℝ := (y + H') / 2
  have hyz : y < z := by dsimp [z]; linarith
  have hzH : z < H' := by dsimp [z]; linarith
  have hz0 : 0 ≤ z := le_trans hy0 hyz.le
  have hclockStrict : clockOf G ⟨y, hy0⟩ < clockOf G ⟨z, hz0⟩ :=
    clockOf_strict_of_lt hG hy0 hyz hzH
  have hcross : (v : ℝ≥0∞) < clockOf G ⟨z, hz0⟩ := by
    rw [← hyClock]
    exact hclockStrict
  have hGfinite := (xiOf_ne_top_iff hG v).2 ⟨z, hz0, hzH, hcross⟩
  have hGnotTop : xiOf G v ≠ ⊤ := hGfinite
  exact hGnotTop hv

end LISPowerLaw.Proofs.Lamperti

end
