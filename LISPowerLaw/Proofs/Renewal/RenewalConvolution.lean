module

public import LISPowerLaw.Proofs.Renewal.Basic
public import Mathlib.Probability.Independence.CharacteristicFunction

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace LISPowerLaw.Proofs.Renewal

/-- Appending one increment convolves the law of the renewal sum with the common
increment law. This is the measure renewal equation at the level of one step. -/
theorem renewalSum_succ_map_eq_conv {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (n : ℕ) :
    P.map (renewalSum X (n + 1)) =
      (P.map (renewalSum X n)).conv (P.map (X 0)) := by
  have hsumIndep : (renewalSum X n) ⟂ᵢ[P] X n := by
    have h := hindep.indepFun_finsetSum_of_notMem₀
      (fun i => (hX i).aemeasurable) (by simp : n ∉ Finset.range n)
    have hsum : (∑ i ∈ Finset.range n, X i) = renewalSum X n := by
      funext ω
      simp [renewalSum]
    exact h.congr (Filter.Eventually.of_forall fun ω => congrFun hsum ω)
      Filter.EventuallyEq.rfl
  have hsumEq : renewalSum X (n + 1) = fun ω => renewalSum X n ω + X n ω := by
    funext ω
    simp [renewalSum, Finset.sum_range_succ]
  calc
    P.map (renewalSum X (n + 1)) =
        (P.map (renewalSum X n)).conv (P.map (X n)) := by
      rw [hsumEq]
      exact hsumIndep.map_add_eq_map_conv_map₀
        (measurable_renewalSum X hX n).aemeasurable (hX n).aemeasurable
    _ = (P.map (renewalSum X n)).conv (P.map (X 0)) := by rw [(hident n).map_eq]

end LISPowerLaw.Proofs.Renewal

end
