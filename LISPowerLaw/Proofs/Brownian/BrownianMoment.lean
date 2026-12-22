module

public import Mathlib
public import Mathlib.Probability.BrownianMotion.Basic
public import LISPowerLaw.Proofs.Brownian.Moment4

/-! Provider of `LISPowerLaw.Gates.gate_isKolmogorovProcess_of_isPreBrownianReal` (frozen in `LISPowerLaw/Frozen/T196_gate_isKolmogorovProcess_of_isPreBrownianReal.lean`). Proof work goes here; this module must
never import the frozen anchor.

Plan: `X s - X t ~ N(0, v)` with `v = nnDist s t` (`IsPreBrownianReal.hasLaw_sub`); push the
lintegral of `edist ^ 4` to the Gaussian, evaluate `∫ x^4 = 3 v^2`
(`LISPowerLaw.Proofs.Brownian.integral_pow_four_gaussianReal`) and compare with `3 * edist s t ^ 2`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval NNReal

namespace LISPowerLaw.Brownian

theorem gate_isKolmogorovProcess_of_isPreBrownianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P)
    (hm : ∀ t, Measurable (X t)) : IsKolmogorovProcess X P 4 2 3 := by
  refine IsKolmogorovProcess.mk_of_secondCountableTopology hm (fun s t => ?_) (by norm_num)
    (by norm_num)
  have hl := hX.hasLaw_sub s t
  set v : ℝ≥0 := nnDist s.val t.val with hv
  have h1 : ∀ ω, edist (X s ω) (X t ω) ^ (4 : ℝ) = ENNReal.ofReal ((X s - X t) ω ^ 4) := by
    intro ω
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    rw [show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp [Even.pow_abs (by decide : Even 4)]
  simp_rw [h1]
  have hmeas : Measurable fun x : ℝ => ENNReal.ofReal (x ^ 4) := by fun_prop
  have hint : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := v) 4).integrable_norm_pow (by norm_num)
    simpa [Even.pow_abs (by decide : Even 4)] using this
  have h2 : ∫⁻ ω, ENNReal.ofReal ((X s - X t) ω ^ 4) ∂P =
      ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂gaussianReal 0 v := by
    conv_rhs => rw [← hl.map_eq]
    rw [lintegral_map' hmeas.aemeasurable hl.aemeasurable]
  have h3 : ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂gaussianReal 0 v = ENNReal.ofReal (3 * (v : ℝ) ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x => by positivity),
      LISPowerLaw.Proofs.Brownian.integral_pow_four_gaussianReal]
  rw [h2, h3]
  have h4 : edist s t = ENNReal.ofReal (v : ℝ) := by
    rw [eDist_nnDist, ENNReal.ofReal_coe_nnreal]
    rfl
  rw [h4, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [ENNReal.ofReal_mul (by norm_num)]
  simp

end LISPowerLaw.Brownian

end
