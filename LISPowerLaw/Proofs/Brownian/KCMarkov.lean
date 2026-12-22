module

public import Mathlib.Probability.Process.Kolmogorov
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import LISPowerLaw.Proofs.Brownian.KCGrid

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace LISPowerLaw.Proofs.Brownian

/-- Markov's inequality applied to the `p`th power of a Kolmogorov increment. -/
theorem increment_markov {T Ω E : Type*} [PseudoEMetricSpace T] [PseudoEMetricSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : T → Ω → E} {p q : ℝ} {M : ℝ≥0}
    (hX : IsKolmogorovProcess X P p q M) (s t : T) {ε : ℝ≥0∞}
    (hε₀ : ε ≠ 0) (hεTop : ε ≠ ⊤) :
    P {ω | ε ≤ edist (X s ω) (X t ω) ^ p} ≤
      (∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P) / ε := by
  have hf : AEMeasurable (fun ω => edist (X s ω) (X t ω) ^ p) P :=
    (hX.measurable_edist).aemeasurable.pow_const p
  exact meas_ge_le_lintegral_div hf hε₀ hεTop

/-- Markov's bound with the Kolmogorov estimate substituted for the increment moment. -/
theorem kolmogorov_increment_tail_bound {T Ω E : Type*} [PseudoEMetricSpace T]
    [PseudoEMetricSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : T → Ω → E} {p q : ℝ} {M : ℝ≥0}
    (hX : IsKolmogorovProcess X P p q M) (s t : T) {ε : ℝ≥0∞}
    (hε₀ : ε ≠ 0) (hεTop : ε ≠ ⊤) :
    P {ω | ε ≤ edist (X s ω) (X t ω) ^ p} ≤
      (M * edist s t ^ q) / ε := by
  calc
    P {ω | ε ≤ edist (X s ω) (X t ω) ^ p} ≤
        (∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P) / ε :=
      increment_markov hX s t hε₀ hεTop
    _ ≤ (M * edist s t ^ q) / ε := by
      gcongr
      exact hX.kolmogorovCondition s t

/-- Tail bound for the ordinary real distance of a process increment. -/
theorem real_increment_tail_bound {T Ω : Type*} [PseudoEMetricSpace T]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : T → Ω → ℝ} {p q : ℝ} {M : ℝ≥0}
    (hX : IsKolmogorovProcess X P p q M) (s t : T) (δ : ℝ≥0) (hδ : 0 < δ) :
    P {ω | (δ : ℝ) ≤ dist (X s ω) (X t ω)} ≤
      (M * edist s t ^ q) / (ENNReal.ofReal δ) ^ p := by
  let ε : ℝ≥0∞ := (ENNReal.ofReal δ) ^ p
  have hε₀ : ε ≠ 0 := by
    dsimp [ε]
    simp [ENNReal.rpow_eq_zero_iff_of_pos hX.p_pos, hδ.ne']
  have hεTop : ε ≠ ⊤ := by
    dsimp [ε]
    exact ENNReal.rpow_ne_top_of_nonneg hX.p_pos.le ENNReal.ofReal_ne_top
  have hsubset : {ω | (δ : ℝ) ≤ dist (X s ω) (X t ω)} ⊆
      {ω | ε ≤ edist (X s ω) (X t ω) ^ p} := by
    intro ω hω
    have hdist : ENNReal.ofReal δ ≤ edist (X s ω) (X t ω) := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal hω
    dsimp [ε]
    exact ENNReal.rpow_le_rpow hdist hX.p_pos.le
  calc
    P {ω | (δ : ℝ) ≤ dist (X s ω) (X t ω)} ≤
        P {ω | ε ≤ edist (X s ω) (X t ω) ^ p} := measure_mono hsubset
    _ ≤ (M * edist s t ^ q) / ε :=
      kolmogorov_increment_tail_bound hX s t hε₀ hεTop

/-- Markov's bound for one adjacent increment in a dyadic level. -/
theorem dyadic_increment_tail_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {p q : ℝ} {M : ℝ≥0}
    (hX : IsKolmogorovProcess X P p q M) (n k : ℕ) (δ : ℝ≥0) (hδ : 0 < δ) :
    P {ω | (δ : ℝ) ≤ dist (X (dyadicPoint n (k + 1)) ω)
        (X (dyadicPoint n k) ω)} ≤
      (M * (ENNReal.ofNNReal (1 / (2 ^ n : ℝ≥0))) ^ q) /
        (ENNReal.ofReal δ) ^ p := by
  simpa only [dyadicPoint_succ_edist] using
    real_increment_tail_bound hX (dyadicPoint n (k + 1)) (dyadicPoint n k) δ hδ

/-- Polynomial tail bound for increments along any approximation with `O(1/n)` index error. -/
theorem real_increment_polynomial_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {p q : ℝ} {M : ℝ≥0}
    (hX : IsKolmogorovProcess X P p q M) (s t : ℝ≥0) (n : ℕ)
    (hindex : edist s t ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)))
    (δ : ℝ≥0) (hδ : 0 < δ) :
    P {ω | (δ : ℝ) ≤ dist (X s ω) (X t ω)} ≤
      ENNReal.ofReal ((M : ℝ) * (1 / (n + 1 : ℝ)) ^ q / (δ : ℝ) ^ p) := by
  have hε : 0 ≤ 1 / (n + 1 : ℝ) := by positivity
  have hδr : 0 < (δ : ℝ) := by exact_mod_cast hδ
  calc
    P {ω | (δ : ℝ) ≤ dist (X s ω) (X t ω)} ≤
        (M * edist s t ^ q) / (ENNReal.ofReal δ) ^ p :=
      real_increment_tail_bound hX s t δ hδ
    _ ≤ (M * (ENNReal.ofReal (1 / (n + 1 : ℝ))) ^ q) /
        (ENNReal.ofReal δ) ^ p := by
      gcongr
      exact hX.q_pos.le
    _ = ENNReal.ofReal ((M : ℝ) * (1 / (n + 1 : ℝ)) ^ q / (δ : ℝ) ^ p) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hε hX.q_pos.le,
        ENNReal.ofReal_rpow_of_nonneg hδr.le hX.p_pos.le]
      rw [← ENNReal.ofReal_coe_nnreal (p := M)]
      rw [← ENNReal.ofReal_mul (show 0 ≤ (M : ℝ) by positivity)]
      rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hδr p)]

end LISPowerLaw.Proofs.Brownian

end
