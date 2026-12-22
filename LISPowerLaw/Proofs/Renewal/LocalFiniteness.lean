module

public import LISPowerLaw.Proofs.Renewal.Laplace

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace LISPowerLaw.Proofs.Renewal

/-- Chernoff's exponential bound for a renewal sum below a fixed level. -/
theorem renewal_term_le_laplace_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hnonneg : ∀ i, 0 ≤ᵐ[P] X i) (n : ℕ) (x : ℝ) :
    P {ω | renewalSum X n ω ≤ x} ≤
      ENNReal.ofReal ((Real.exp x) * (∫ ω, Real.exp (-X 0 ω) ∂P) ^ n) := by
  let F : Ω → ℝ := fun ω => Real.exp (x - renewalSum X n ω)
  have hS_nonneg : 0 ≤ᵐ[P] renewalSum X n := ae_nonneg_renewalSum P X hnonneg n
  have hF_nonneg : 0 ≤ᵐ[P] F := by
    exact ae_of_all P fun ω => (Real.exp_pos _).le
  have hF_bound : ∀ᵐ ω ∂P, ‖F ω‖ ≤ Real.exp x := by
    filter_upwards [hS_nonneg] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (sub_le_self x hω)
  have hF_meas : AEStronglyMeasurable F P := by
    dsimp [F]
    exact ((measurable_const.sub (measurable_renewalSum X hX n)).exp).aestronglyMeasurable
  have hF_int : Integrable F P := Integrable.of_bound hF_meas (Real.exp x) hF_bound
  have hF_lower : ∀ ω ∈ {ω | renewalSum X n ω ≤ x}, 1 ≤ F ω := by
    intro ω hω
    dsimp [F]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (sub_nonneg.mpr hω)
  have hmeasure : P {ω | renewalSum X n ω ≤ x} ≤ ENNReal.ofReal (∫ ω, F ω ∂P) :=
    hF_int.measure_le_integral hF_nonneg hF_lower
  have hEval : ∫ ω, F ω ∂P =
      Real.exp x * (∫ ω, Real.exp (-X 0 ω) ∂P) ^ n := by
    calc
      ∫ ω, F ω ∂P = ∫ ω, Real.exp x * Real.exp (-renewalSum X n ω) ∂P := by
        congr 1
        funext ω
        dsimp [F]
        rw [← Real.exp_add]
        congr 1
      _ = Real.exp x * ∫ ω, Real.exp (-renewalSum X n ω) ∂P :=
        integral_const_mul _ _
      _ = Real.exp x * (∫ ω, Real.exp (-X 0 ω) ∂P) ^ n := by
        rw [integral_exp_neg_renewalSum_eq_pow P X hX hindep hident n]
  rw [hEval] at hmeasure
  exact hmeasure

/-- A strict Laplace-transform gap makes the total renewal mass below a level finite. -/
theorem renewal_mass_finite_from_laplace {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hnonneg : ∀ i, 0 ≤ᵐ[P] X i)
    (hnonlattice : ∀ r : ℝ, 0 < r →
      P {ω | ∀ n : ℤ, X 0 ω ≠ n * r} ≠ 0)
    (x : ℝ) :
    ∑' n : ℕ, P {ω | renewalSum X n ω ≤ x} < ⊤ := by
  let q : ℝ := ∫ ω, Real.exp (-X 0 ω) ∂P
  let r : ENNReal := ENNReal.ofReal q
  let c : ENNReal := ENNReal.ofReal (Real.exp x)
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    exact integral_nonneg (fun ω => (Real.exp_pos _).le)
  have hq_lt_one : q < 1 := by
    dsimp [q]
    exact integral_exp_neg_lt_one P (X 0) (hX 0) (hnonneg 0) hnonlattice
  have hr_lt_one : r < 1 := by
    dsimp [r]
    exact ENNReal.ofReal_lt_one.mpr hq_lt_one
  have hconvert (n : ℕ) :
      ENNReal.ofReal (Real.exp x * q ^ n) = c * r ^ n := by
    dsimp [c, r]
    rw [ENNReal.ofReal_mul (Real.exp_nonneg x), ENNReal.ofReal_pow hq_nonneg]
  have hterm (n : ℕ) :
      P {ω | renewalSum X n ω ≤ x} ≤ c * r ^ n := by
    calc
      P {ω | renewalSum X n ω ≤ x} ≤
          ENNReal.ofReal (Real.exp x * q ^ n) := by
        dsimp [q]
        exact renewal_term_le_laplace_bound P X hX hindep hident hnonneg n x
      _ = c * r ^ n := hconvert n
  have hgeom : ∑' n : ℕ, r ^ n < ⊤ := tsum_geometric_lt_top.mpr hr_lt_one
  calc
    ∑' n : ℕ, P {ω | renewalSum X n ω ≤ x} ≤ ∑' n : ℕ, c * r ^ n :=
      tsum_le_tsum (fun n => hterm n)
    _ = c * ∑' n : ℕ, r ^ n := ENNReal.tsum_mul_left
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgeom

end LISPowerLaw.Proofs.Renewal

end
