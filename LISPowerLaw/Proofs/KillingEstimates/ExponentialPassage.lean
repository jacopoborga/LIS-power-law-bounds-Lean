module

public import Mathlib

/-! The probability of crossing an independent exponential killing time. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace LISPowerLaw.Proofs.KillingEstimates

/-- Convert the exponential passage scale at `-log ε` to a power of `ε`. -/
theorem exp_neg_mul_neg_log_eq_rpow {ε a : ℝ} (hε : 0 < ε) :
    Real.exp (-a * (-Real.log ε)) = ε ^ a := by
  rw [Real.rpow_def_of_pos hε]
  congr 1
  ring
/-- The same identity for an extended nonnegative first-passage time. -/
theorem probability_lt_independent_exponential_ennreal
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X T : Ω → ℝ≥0∞) (rate : ℝ)
    (hX : AEMeasurable X P) (hT : AEMeasurable T P)
    (hXfinite : ∀ᵐ ω ∂P, X ω ≠ ⊤)
    (hInd : IndepFun X T P)
    (hTail : ∀ t : ℝ≥0,
      P {ω | (t : ℝ≥0∞) < T ω} = ENNReal.ofReal (Real.exp (-rate * (t : ℝ)))) :
    P {ω | X ω < T ω} =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-rate * x.toReal)) ∂(P.map X) := by
  let μX : Measure ℝ≥0∞ := P.map X
  let μT : Measure ℝ≥0∞ := P.map T
  let S : Set (ℝ≥0∞ × ℝ≥0∞) := {z | z.1 < z.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_fst measurable_snd
  have htailMap (t : ℝ≥0) : μT (Set.Ioi (t : ℝ≥0∞)) =
      ENNReal.ofReal (Real.exp (-rate * (t : ℝ))) := by
    change (P.map T) (Set.Ioi (t : ℝ≥0∞)) = _
    rw [Measure.map_apply_of_aemeasurable hT measurableSet_Ioi]
    change P {ω | T ω ∈ Set.Ioi (t : ℝ≥0∞)} = _
    simpa only [Set.mem_Ioi] using hTail t
  calc
    P {ω | X ω < T ω} = P.map (fun ω => (X ω, T ω)) S := by
      rw [Measure.map_apply_of_aemeasurable (hX.prodMk hT) hS]
      rfl
    _ = (μX.prod μT) S := by
      rw [hInd.map_prod_eq_prod_map_map hX hT]
    _ = ∫⁻ x, μT {y | x < y} ∂μX := Measure.prod_apply hS
    _ = ∫⁻ x, ENNReal.ofReal (Real.exp (-rate * x.toReal)) ∂μX := by
      apply lintegral_congr_ae
      have hfiniteMap : ∀ᵐ x ∂μX, x ≠ ⊤ :=
        (ae_map_iff hX (measurableSet_singleton ⊤).compl).2 hXfinite
      filter_upwards [hfiniteMap] with x hx
      have hcoe : ((x.toNNReal : ℝ≥0) : ℝ≥0∞) = x := ENNReal.coe_toNNReal hx
      have htailX : μT {y | x < y} = ENNReal.ofReal (Real.exp (-rate * x.toReal)) := by
        change μT (Set.Ioi x) = _
        rw [← hcoe]
        simpa using htailMap x.toNNReal
      exact htailX

end LISPowerLaw.Proofs.KillingEstimates

end
