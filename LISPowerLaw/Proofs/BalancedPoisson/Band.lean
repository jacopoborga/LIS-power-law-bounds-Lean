module

public import Mathlib
public import LISPowerLaw.Frozen.D64_levyMeasureTagged

/-! The tagged Lévy measure of the closed balanced band. -/

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

private noncomputable def levyDensity (x : ℝ) : ℝ :=
  2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)

private noncomputable def bandAntiderivative (x : ℝ) : ℝ :=
  (-4 / Real.sqrt (2 * Real.pi)) * (Real.sqrt (Real.exp x - 1))⁻¹

private theorem levyDensity_deriv_bandAntiderivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt bandAntiderivative (levyDensity x) x := by
  have hu : 0 < Real.exp x - 1 := by
    have h := Real.add_one_le_exp x
    linarith
  have hs : Real.sqrt (Real.exp x - 1) ≠ 0 := (Real.sqrt_pos.2 hu).ne'
  have hroot : Real.sqrt (Real.exp x - 1) ^ 3 =
      Real.sqrt ((Real.exp x - 1) ^ 3) := by
    calc
      Real.sqrt (Real.exp x - 1) ^ 3 =
          Real.sqrt (Real.exp x - 1) * Real.sqrt (Real.exp x - 1) ^ 2 := by ring
      _ = Real.sqrt (Real.exp x - 1) * (Real.exp x - 1) := by rw [Real.sq_sqrt hu.le]
      _ = Real.sqrt ((Real.exp x - 1) ^ 3) := by
        rw [show (Real.exp x - 1) ^ 3 =
          (Real.exp x - 1) * (Real.exp x - 1) ^ 2 by ring,
          Real.sqrt_mul hu.le, Real.sqrt_sq_eq_abs, abs_of_pos hu]
  have hrootA : Real.sqrt (2 * Real.pi) * Real.sqrt (Real.exp x - 1) ^ 3 =
      Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) := by
    calc
      Real.sqrt (2 * Real.pi) * Real.sqrt (Real.exp x - 1) ^ 3 =
          Real.sqrt (2 * Real.pi) * Real.sqrt ((Real.exp x - 1) ^ 3) := by rw [hroot]
      _ = Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) :=
        (Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) _).symm
  have hbase := (Real.hasDerivAt_exp x).sub_const (1 : ℝ)
  have hsqrt := hbase.sqrt hu.ne'
  have hinv := hsqrt.inv hs
  have hF := hinv.const_mul (-4 / Real.sqrt (2 * Real.pi))
  convert hF using 1
  · dsimp [bandAntiderivative]
    rfl
  · dsimp [levyDensity]
    rw [← hrootA]
    field_simp [hs, Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2 * Real.pi)]
    ring_nf

theorem levyMeasureTagged_band (r : Set.Ioo (1 / 2 : ℝ) 1) :
    levyMeasureTagged {x : Set.Ioi (0 : ℝ) |
        -Real.log (r : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ -Real.log (1 - (r : ℝ))} =
      ENNReal.ofReal (2 * Real.sqrt (2 / Real.pi) * (2 * (r : ℝ) - 1) /
        Real.sqrt ((r : ℝ) * (1 - (r : ℝ)))) := by
  let a : ℝ := -Real.log (r : ℝ)
  let b : ℝ := -Real.log (1 - (r : ℝ))
  let f : ℝ → ℝ := levyDensity
  let S : Set (Set.Ioi (0 : ℝ)) := {x | a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b}
  have hr0 : 0 < (r : ℝ) := by linarith [r.2.1]
  have hr1 : (r : ℝ) < 1 := r.2.2
  have hq0 : 0 < 1 - (r : ℝ) := by linarith
  have hq1 : 1 - (r : ℝ) < 1 := by linarith
  have ha : 0 < a := by
    dsimp [a]
    exact neg_pos.mpr (Real.log_neg hr0 hr1)
  have hab : a < b := by
    dsimp [a, b]
    apply neg_lt_neg
    exact Real.log_lt_log hq0 (by linarith [r.2.1])
  have hb : 0 < b := lt_trans ha hab
  have hS : MeasurableSet S := by
    dsimp [S, a, b]
    measurability
  have himage : ((↑) : Set.Ioi (0 : ℝ) → ℝ) '' S = Set.Icc a b := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨⟨x, lt_of_lt_of_le ha hx.1⟩, hx, rfl⟩
  have hcont : ContinuousOn f (Set.Icc a b) := by
    have hpos : ∀ x ∈ Set.Icc a b, 0 < Real.exp x - 1 := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
      have h := Real.add_one_le_exp x
      linarith
    have hnum : ContinuousOn (fun x : ℝ => 2 * Real.exp x) (Set.Icc a b) := by fun_prop
    have hargcont : ContinuousOn
        (fun x : ℝ => 2 * Real.pi * (Real.exp x - 1) ^ 3) (Set.Icc a b) := by fun_prop
    have hden : ContinuousOn
        (fun x : ℝ => Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) (Set.Icc a b) :=
      Real.continuous_sqrt.continuousOn.comp hargcont (fun _ _ => Set.mem_univ _)
    have hden0 : ∀ x ∈ Set.Icc a b,
        Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) ≠ 0 := by
      intro x hx
      have hpx := hpos x hx
      exact (Real.sqrt_pos.2 (mul_pos (by positivity) (pow_pos hpx 3))).ne'
    change ContinuousOn
      (fun x : ℝ => 2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3))
      (Set.Icc a b)
    exact hnum.div hden hden0
  have hfi : IntegrableOn f (Set.Icc a b) := hcont.integrableOn_compact isCompact_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    dsimp [f, levyDensity]
    positivity
  have hlin : (∫⁻ x in Set.Icc a b, ENNReal.ofReal (f x)) =
      ENNReal.ofReal (∫ x in Set.Icc a b, f x) := by
    symm
    exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hfi hnn
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt bandAntiderivative (f x) x := by
    intro x hx
    exact levyDensity_deriv_bandAntiderivative (lt_trans ha hx.1)
  have hinterval : (∫ x in Set.Icc a b, f x) =
      bandAntiderivative b - bandAntiderivative a := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
    have hFcont : ContinuousOn bandAntiderivative (Set.Icc a b) := by
      intro x hx
      exact (levyDensity_deriv_bandAntiderivative (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      hFcont hderiv
      (by
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 hfi)
  have hsource : {x : Set.Ioi (0 : ℝ) |
      -Real.log (r : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ -Real.log (1 - (r : ℝ))} = S := by
    ext x
    change (-Real.log (r : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ -Real.log (1 - (r : ℝ))) ↔
      (a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b)
    simp [a, b]
  rw [hsource, levyMeasureTagged, withDensity_apply _ hS]
  change (∫⁻ x : Set.Ioi (0 : ℝ) in S, ENNReal.ofReal (f (x : ℝ))
    ∂(volume.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ))) = _
  rw [MeasureTheory.setLIntegral_subtype measurableSet_Ioi S
      (fun x : ℝ => ENNReal.ofReal (f x)), himage, hlin, hinterval]
  -- The endpoint evaluation is the elementary closed-band value.
  have hval : bandAntiderivative b - bandAntiderivative a =
      2 * Real.sqrt (2 / Real.pi) * (2 * (r : ℝ) - 1) /
        Real.sqrt ((r : ℝ) * (1 - (r : ℝ))) := by
    have hexpa : Real.exp a - 1 = (1 - (r : ℝ)) / (r : ℝ) := by
      dsimp [a]
      rw [Real.exp_neg, Real.exp_log hr0]
      field_simp
    have hexpb : Real.exp b - 1 = (r : ℝ) / (1 - (r : ℝ)) := by
      dsimp [b]
      rw [Real.exp_neg, Real.exp_log hq0]
      field_simp
      ring
    have hroota : Real.sqrt (Real.exp a - 1) =
        Real.sqrt (1 - (r : ℝ)) / Real.sqrt (r : ℝ) := by
      rw [hexpa, Real.sqrt_div hq0.le]
    have hrootb : Real.sqrt (Real.exp b - 1) =
        Real.sqrt (r : ℝ) / Real.sqrt (1 - (r : ℝ)) := by
      rw [hexpb, Real.sqrt_div hr0.le]
    have hsr : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.2 hr0).ne'
    have hsq : Real.sqrt (1 - (r : ℝ)) ≠ 0 := (Real.sqrt_pos.2 hq0).ne'
    have hcoef : 2 * Real.sqrt (2 / Real.pi) = 4 / Real.sqrt (2 * Real.pi) := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
      field_simp [hsp]
      nlinarith [hs2]
    rw [bandAntiderivative, bandAntiderivative, hroota, hrootb]
    rw [hcoef]
    have hprod : Real.sqrt ((r : ℝ) * (1 - (r : ℝ))) =
        Real.sqrt (r : ℝ) * Real.sqrt (1 - (r : ℝ)) :=
      (Real.sqrt_mul hr0.le _)
    rw [hprod]
    field_simp [hsr, hsq]
    rw [Real.sq_sqrt hr0.le, Real.sq_sqrt hq0.le]
    ring
  rw [hval]

/-- The closed balanced band has strictly positive Lévy intensity. -/
theorem levyMeasureTagged_band_pos (r : Set.Ioo (1 / 2 : ℝ) 1) :
    0 < levyMeasureTagged {x : Set.Ioi (0 : ℝ) |
        -Real.log (r : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ -Real.log (1 - (r : ℝ))} := by
  rw [levyMeasureTagged_band]
  apply ENNReal.ofReal_pos.mpr
  have hrpos : 0 < (r : ℝ) := by linarith [r.2.1]
  have hr : 0 < (r : ℝ) * (1 - (r : ℝ)) := mul_pos hrpos (by linarith [r.2.2])
  have hnum : 0 < 2 * Real.sqrt (2 / Real.pi) * (2 * (r : ℝ) - 1) := by
    apply mul_pos
    · apply mul_pos (by norm_num)
      exact Real.sqrt_pos.2 (by positivity)
    · linarith [r.2.1]
  exact div_pos hnum (Real.sqrt_pos.2 hr)

end LISPowerLaw.Proofs.BalancedPoisson

end
