module

public import LISPowerLaw.Proofs.KillingEstimates.SelectedMeasureIntegral

/-! Integrability of the jump weight in the T126 compensation step for T155. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TwoTagBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- The marked-jump factor arising from the inverse product of the parent and sibling lengths
is integrable against the tagged excursion Lévy measure for the T155 exponent. -/
theorem t155_levy_jump_weight_integrable (lam : ℝ) (hlam0 : 0 < lam)
    (hlamHalf : lam < 1 / 2) :
    Integrable (fun x : Set.Ioi (0 : ℝ) =>
      Real.exp (lam * (x : ℝ)) *
        (1 - Real.exp (-(x : ℝ))) ^ (1 - lam)) levyMeasureTagged := by
  let d : Set.Ioi (0 : ℝ) → ℝ := fun x =>
    2 * Real.exp (x : ℝ) /
      Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3)
  let w : Set.Ioi (0 : ℝ) → ℝ := fun x =>
    Real.exp (lam * (x : ℝ)) *
      (1 - Real.exp (-(x : ℝ))) ^ (1 - lam)
  let μ : Measure (Set.Ioi (0 : ℝ)) :=
    volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)
  have hd : Measurable fun x : Set.Ioi (0 : ℝ) => ENNReal.ofReal (d x) := by
    apply ENNReal.measurable_ofReal.comp
    dsimp [d]
    fun_prop
  have hdtop : ∀ᵐ x ∂μ, ENNReal.ofReal (d x) < ⊤ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  have hwmeas : Measurable w := by
    dsimp [w]
    fun_prop
  have hwpos : ∀ x, 0 ≤ w x := by
    intro x
    dsimp [w]
    have hx : 0 < 1 - Real.exp (-(x : ℝ)) := by
      have he : Real.exp (-(x : ℝ)) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr x.property)
      linarith
    positivity
  have hnearPow : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 + lam))) (Set.Ioc 0 1) := by
    have hpow : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 + lam))) (Set.Ioo 0 1) := by
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos]
      linarith
    rw [integrableOn_Ioc_iff_integrableOn_Ioo (by finiteness)]
    exact hpow
  have hnear : IntegrableOn (fun x : ℝ =>
      Real.exp (lam * x) * (1 - Real.exp (-x)) ^ (1 - lam) *
        (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)))
      (Set.Ioc 0 1) := by
    let C : ℝ := (2 * Real.exp 1 / Real.sqrt (2 * Real.pi)) * Real.exp lam
    have hmajor : IntegrableOn (fun x : ℝ => C * x ^ (-(1 / 2 + lam)))
        (Set.Ioc 0 1) := hnearPow.const_mul C
    have hmeas : AEStronglyMeasurable (fun x : ℝ =>
        Real.exp (lam * x) * (1 - Real.exp (-x)) ^ (1 - lam) *
          (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)))
        (volume.restrict (Set.Ioc 0 1)) := by fun_prop
    apply hmajor.mono' hmeas
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have hkernel : 1 - Real.exp (-x) ≤ x := by
      have he := Real.add_one_le_exp (-x)
      linarith
    have hexp : Real.exp (lam * x) ≤ Real.exp lam :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right hlam0.le hx1)
    have hden : 2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) ≤
        (2 * Real.exp 1 / Real.sqrt (2 * Real.pi)) / (x * Real.sqrt x) := by
      have hex : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
      have hpow : x ^ 3 ≤ (Real.exp x - 1) ^ 3 := pow_le_pow_left₀ (by linarith) hex 3
      have hden' : 2 * Real.pi * x ^ 3 ≤
          2 * Real.pi * (Real.exp x - 1) ^ 3 := mul_le_mul_of_nonneg_left hpow (by positivity)
      have hxroot : Real.sqrt (x ^ 3) = x * Real.sqrt x := by
        rw [show x ^ 3 = x ^ 2 * x by ring, Real.sqrt_mul (sq_nonneg x),
          Real.sqrt_sq_eq_abs, abs_of_pos hx0]
      have hroot : Real.sqrt (2 * Real.pi) * (x * Real.sqrt x) ≤
          Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) := by
        calc
          _ = Real.sqrt (2 * Real.pi) * Real.sqrt (x ^ 3) := by rw [hxroot]
          _ = Real.sqrt (2 * Real.pi * x ^ 3) :=
            (Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) _).symm
          _ ≤ _ := Real.sqrt_le_sqrt hden'
      have hpos : 0 < Real.sqrt (2 * Real.pi) * (x * Real.sqrt x) := by positivity
      have hfrac : (2 * Real.exp x) / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) ≤
          (2 * Real.exp 1) / (Real.sqrt (2 * Real.pi) * (x * Real.sqrt x)) :=
        div_le_div₀ (by positivity) (by nlinarith [Real.exp_le_exp.mpr hx1]) hpos hroot
      calc
        _ ≤ (2 * Real.exp 1) / (Real.sqrt (2 * Real.pi) * (x * Real.sqrt x)) := hfrac
        _ = _ := by field_simp
    have hrpow : x ^ (1 - lam) / (x * Real.sqrt x) = x ^ (-(1 / 2 + lam)) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => arg 2; arg 1; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx0, ← Real.rpow_sub hx0]
      congr 1
      ring_nf
    have hbase : 0 ≤ 1 - Real.exp (-x) := by
      have he : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx0)
      linarith
    have hpowle : (1 - Real.exp (-x)) ^ (1 - lam) ≤ x ^ (1 - lam) :=
      Real.rpow_le_rpow hbase hkernel (by linarith)
    have htargetNonneg : 0 ≤ Real.exp (lam * x) * (1 - Real.exp (-x)) ^ (1 - lam) *
        (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg htargetNonneg]
    dsimp [C]
    have hscaled : Real.exp (lam * x) * (1 - Real.exp (-x)) ^ (1 - lam) ≤
        Real.exp lam * x ^ (1 - lam) :=
      mul_le_mul hexp hpowle (by positivity) (by positivity)
    calc
      _ ≤ (Real.exp lam * x ^ (1 - lam)) *
          (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) :=
        mul_le_mul_of_nonneg_right hscaled (by positivity)
      _ ≤ (Real.exp lam * x ^ (1 - lam)) *
          ((2 * Real.exp 1 / Real.sqrt (2 * Real.pi)) / (x * Real.sqrt x)) :=
        mul_le_mul_of_nonneg_left hden (by positivity)
      _ = Real.exp lam * (2 * Real.exp 1 / Real.sqrt (2 * Real.pi)) *
          (x ^ (1 - lam) / (x * Real.sqrt x)) := by ring
      _ = C * x ^ (-(1 / 2 + lam)) := by rw [hrpow]; dsimp [C]; ring
  have htail : IntegrableOn (fun x : ℝ =>
      Real.exp (lam * x) * (1 - Real.exp (-x)) ^ (1 - lam) *
        (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)))
      (Set.Ioi 1) := by
    let C : ℝ := 2 / Real.sqrt (2 * Real.pi * (1 - Real.exp (-1)) ^ 3)
    let c : ℝ := 1 / 2 - lam
    have hc : 0 < c := by dsimp [c]; linarith
    have hbase : IntegrableOn (fun x : ℝ => Real.exp (-c * x)) (Set.Ioi 1) := by
      exact (integrableOn_exp_mul_Ioi (a := -c) (by linarith) 1)
    have hmajor : IntegrableOn (fun x : ℝ => C * Real.exp (-c * x))
        (Set.Ioi 1) := hbase.const_mul C
    have hmeas : AEStronglyMeasurable (fun x : ℝ =>
        Real.exp (lam * x) * (1 - Real.exp (-x)) ^ (1 - lam) *
          (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)))
        (volume.restrict (Set.Ioi 1)) := by fun_prop
    apply hmajor.mono' hmeas
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := by linarith
    have hratio : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have hc' : 0 < 1 - Real.exp (-1) := by
      have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    have hkernel : (1 - Real.exp (-1)) * Real.exp x ≤ Real.exp x - 1 := by
      have hmul := mul_le_mul_of_nonneg_right (sub_le_sub_left hratio 1)
        (le_of_lt (Real.exp_pos x))
      have heq : Real.exp (-x) * Real.exp x = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hmul' : 1 ≤ Real.exp (-1) * Real.exp x := by nlinarith [hmul, heq]
      calc
        (1 - Real.exp (-1)) * Real.exp x =
            Real.exp x - Real.exp (-1) * Real.exp x := by ring
        _ ≤ Real.exp x - 1 := by linarith
    have hd : 2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) ≤
        C * Real.exp (-x / 2) := by
      have hpow : ((1 - Real.exp (-1)) * Real.exp x) ^ 3 ≤
          (Real.exp x - 1) ^ 3 := pow_le_pow_left₀ (by positivity) hkernel 3
      have hexp3 : Real.exp (3 * x) = Real.exp x ^ 3 := by
        calc
          Real.exp (3 * x) = Real.exp (x + x + x) := by congr 1; ring
          _ = Real.exp (x + x) * Real.exp x := Real.exp_add _ _
          _ = (Real.exp x * Real.exp x) * Real.exp x := by rw [Real.exp_add]
          _ = Real.exp x ^ 3 := by ring
      have hsq : Real.sqrt (2 * Real.pi * ((1 - Real.exp (-1)) * Real.exp x) ^ 3) =
          Real.sqrt (2 * Real.pi * (1 - Real.exp (-1)) ^ 3) * Real.exp (3 * x / 2) := by
        rw [show ((1 - Real.exp (-1)) * Real.exp x) ^ 3 =
          (1 - Real.exp (-1)) ^ 3 * Real.exp (3 * x) by rw [mul_pow, hexp3]]
        rw [show 2 * Real.pi * ((1 - Real.exp (-1)) ^ 3 * Real.exp (3 * x)) =
          (2 * Real.pi * (1 - Real.exp (-1)) ^ 3) * Real.exp (3 * x) by ring]
        rw [Real.sqrt_mul (by positivity), (Real.exp_half (3 * x)).symm]
      have hroot : Real.sqrt (2 * Real.pi * (1 - Real.exp (-1)) ^ 3) *
          Real.exp (3 * x / 2) ≤
            Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) := by
        rw [← hsq]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hpow (by positivity))
      have hsmallpos : 0 < Real.sqrt (2 * Real.pi * (1 - Real.exp (-1)) ^ 3) *
          Real.exp (3 * x / 2) := by positivity
      have hfrac : (2 * Real.exp x) / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) ≤
          (2 * Real.exp x) /
            (Real.sqrt (2 * Real.pi * (1 - Real.exp (-1)) ^ 3) * Real.exp (3 * x / 2)) :=
        div_le_div₀ (by positivity) le_rfl hsmallpos hroot
      dsimp [C]
      calc
        _ ≤ (2 * Real.exp x) /
            (Real.sqrt (2 * Real.pi * (1 - Real.exp (-1)) ^ 3) * Real.exp (3 * x / 2)) := hfrac
        _ = C * Real.exp (-x / 2) := by
          have he : Real.exp x / Real.exp (3 * x / 2) = Real.exp (-x / 2) := by
            rw [← Real.exp_sub]
            congr 1
            ring
          dsimp [C]
          rw [show 2 * Real.exp x /
              (Real.sqrt (2 * Real.pi * (1 - Real.exp (-1)) ^ 3) * Real.exp (3 * x / 2)) =
              (2 / Real.sqrt (2 * Real.pi * (1 - Real.exp (-1)) ^ 3)) *
                (Real.exp x / Real.exp (3 * x / 2)) by field_simp]
          rw [he]
    have hbase : 0 ≤ 1 - Real.exp (-x) := by
      have he : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx0)
      linarith
    have hw : (1 - Real.exp (-x)) ^ (1 - lam) ≤ 1 := by
      have h01 : 0 ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ 1 := by
        constructor
        · exact hbase
        · have := Real.exp_pos (-x); linarith
      exact (Real.rpow_le_one h01.1 h01.2 (by linarith))
    have hexp : Real.exp (lam * x) * Real.exp (-x / 2) = Real.exp (-c * x) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [c]
      ring
    have hnonneg : 0 ≤ Real.exp (lam * x) *
        (1 - Real.exp (-x)) ^ (1 - lam) *
        (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hw' : Real.exp (lam * x) * (1 - Real.exp (-x)) ^ (1 - lam) ≤
        Real.exp (lam * x) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hw (Real.exp_nonneg (lam * x))
    have hstep1 :
        (Real.exp (lam * x) * (1 - Real.exp (-x)) ^ (1 - lam)) *
            (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) ≤
          Real.exp (lam * x) *
            (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) :=
      mul_le_mul_of_nonneg_right hw' (by positivity)
    have hstep2 : Real.exp (lam * x) *
        (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) ≤
          Real.exp (lam * x) * (C * Real.exp (-x / 2)) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    calc
      _ ≤ Real.exp (lam * x) * (C * Real.exp (-x / 2)) := hstep1.trans hstep2
      _ = C * Real.exp (-c * x) := by
        calc
          _ = C * (Real.exp (lam * x) * Real.exp (-x / 2)) := by ring
          _ = C * Real.exp (-c * x) := congrArg (fun z : ℝ => C * z) hexp
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
  have hreal : IntegrableOn (fun x : ℝ =>
      Real.exp (lam * x) * (1 - Real.exp (-x)) ^ (1 - lam) *
        (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)))
      (Set.Ioi 0) := by
    rw [hsplit, integrableOn_union]
    exact ⟨hnear, htail⟩
  have hbase : Integrable (fun x : Set.Ioi (0 : ℝ) => w x * d x) μ := by
    exact (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).1 hreal
  rw [show levyMeasureTagged = μ.withDensity (fun x => ENNReal.ofReal (d x)) by rfl,
    integrable_withDensity_iff hd hdtop]
  convert hbase using 1
  · ext x
    simp [d, w, ENNReal.toReal_ofReal (by positivity : 0 ≤ d x)]

/-- The jump-weight integral used after T126 compensation is finite. -/
theorem t155_levy_jump_weight_lintegral_lt_top (lam : ℝ) (hlam0 : 0 < lam)
    (hlamHalf : lam < 1 / 2) :
    (∫⁻ x : Set.Ioi (0 : ℝ), ENNReal.ofReal
      (Real.exp (lam * (x : ℝ)) *
        (1 - Real.exp (-(x : ℝ))) ^ (1 - lam)) ∂levyMeasureTagged) < ⊤ :=
  (t155_levy_jump_weight_integrable lam hlam0 hlamHalf).lintegral_lt_top

/-- A parent cell and the sibling cut off by a Lamperti jump contribute the compensation
kernel after weighting by the sibling's selection mass. -/
theorem t155_parent_sibling_inverse_power_eq_compensation_weight
    (lam ξ x : ℝ) (hx : 0 < x) :
    (Real.exp (-(ξ + x)) *
        (Real.exp (-ξ) * (1 - Real.exp (-x)))) ^ (-lam) *
        (Real.exp (-ξ) * (1 - Real.exp (-x))) =
      Real.exp (-(1 - 2 * lam) * ξ) *
        (Real.exp (lam * x) * (1 - Real.exp (-x)) ^ (1 - lam)) := by
  let r : ℝ := 1 - Real.exp (-x)
  have hr : 0 < r := by
    dsimp [r]
    have hxexp : Real.exp (-x) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
    linarith
  have hrdef : r = 1 - Real.exp (-x) := rfl
  have hbase : Real.exp (-(ξ + x)) * (Real.exp (-ξ) * r) =
      Real.exp (-2 * ξ - x) * r := by
    calc
      _ = Real.exp (-(ξ + x)) * Real.exp (-ξ) * r := by ring
      _ = Real.exp (-(ξ + x) + -ξ) * r := by rw [← Real.exp_add]
      _ = _ := by congr 2; ring
  have hlog : Real.log (Real.exp (-2 * ξ - x) * r) =
      -2 * ξ - x + Real.log r := by
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hr), Real.log_exp]
  rw [show (Real.exp (-(ξ + x)) * (Real.exp (-ξ) * (1 - Real.exp (-x)))) =
      Real.exp (-2 * ξ - x) * r by simpa [r] using hbase]
  rw [← hrdef]
  rw [Real.rpow_def_of_pos (mul_pos (Real.exp_pos _) hr) (-lam), hlog]
  rw [Real.rpow_def_of_pos hr (1 - lam)]
  conv_lhs => arg 2; arg 2; rw [← Real.exp_log hr]
  have hL : Real.exp ((-2 * ξ - x + Real.log r) * (-lam)) *
      (Real.exp (-ξ) * Real.exp (Real.log r)) =
      Real.exp ((-2 * ξ - x + Real.log r) * (-lam) + (-ξ + Real.log r)) := by
    rw [← Real.exp_add, ← Real.exp_add]
  have hR : Real.exp (-(1 - 2 * lam) * ξ) *
      (Real.exp (lam * x) * Real.exp (Real.log r * (1 - lam))) =
      Real.exp (-(1 - 2 * lam) * ξ + (lam * x + Real.log r * (1 - lam))) := by
    rw [← Real.exp_add, ← Real.exp_add]
  rw [hL, hR]
  congr 1
  ring

/-- The exponential Laplace-time factor has mass `1 / q` on the nonnegative time axis. -/
theorem t155_exponential_time_lintegral_eq (q : ℝ) (hq : 0 < q) :
    (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q * (t : ℝ)))
      ∂lebesgueNNReal) = ENNReal.ofReal (1 / q) := by
  let e : ℝ≥0 → ℝ := NNReal.toReal
  have he : MeasurableEmbedding e := by
    have hrange : Set.range e = Set.Ici 0 := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact y.2
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
    exact MeasurableEmbedding.of_measurable_inverse measurable_coe_nnreal_real
      (by rw [hrange]; exact measurableSet_Ici) measurable_real_toNNReal
      (by intro x; exact Real.toNNReal_coe (r := x))
  have hmap : lebesgueNNReal.map e = (volume : Measure ℝ).restrict (Set.Ici 0) := by
    rw [lebesgueNNReal, he.map_comap]
    congr 1
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact t.2
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-q * x))) := by
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hhalf : (Set.Ici (0 : ℝ)) =ᵐ[volume] Set.Ioi 0 :=
    (Ioi_ae_eq_Ici (μ := (volume : Measure ℝ)) (a := 0)).symm
  have hIntegrable : Integrable (fun x : ℝ => Real.exp (-q * x))
      ((volume : Measure ℝ).restrict (Set.Ioi 0)) :=
    integrableOn_exp_mul_Ioi (by linarith : -q < 0) 0
  have hnonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 0)]
      (fun x : ℝ => Real.exp (-q * x)) := by
    filter_upwards [] with x
    exact le_of_lt (Real.exp_pos _)
  have hRealIntegral : (∫ x : ℝ, Real.exp (-q * x)
      ∂(volume : Measure ℝ).restrict (Set.Ioi 0)) = 1 / q := by
    rw [integral_exp_mul_Ioi (by linarith : -q < 0) 0]
    simp
  have hlintegral : (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-q * x))
      ∂(volume : Measure ℝ).restrict (Set.Ioi 0)) = ENNReal.ofReal (1 / q) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hIntegrable hnonneg, hRealIntegral]
  calc
    (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q * (t : ℝ))) ∂lebesgueNNReal) =
        ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-q * x)) ∂lebesgueNNReal.map e := by
      exact (lintegral_map hmeas he.measurable).symm
    _ = ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-q * x))
        ∂(volume : Measure ℝ).restrict (Set.Ici 0) := by rw [hmap]
    _ = ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-q * x))
        ∂(volume : Measure ℝ).restrict (Set.Ioi 0) := by
      rw [Measure.restrict_congr_set hhalf]
    _ = ENNReal.ofReal (1 / q) := hlintegral
end LISPowerLaw.Proofs.TwoTagBranching

end
