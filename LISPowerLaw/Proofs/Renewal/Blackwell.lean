module

public import LISPowerLaw.Proofs.Renewal.Cumulative
public import LISPowerLaw.Proofs.Renewal.SlidingIntegral

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace LISPowerLaw.Proofs.Renewal
/-- Blackwell's renewal theorem for non-arithmetic nonnegative iid increments. -/
theorem blackwell_renewal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hnonneg : ∀ i, 0 ≤ᵐ[P] X i) (hint : Integrable (X 0) P)
    (hnonlattice : ∀ r : ℝ, 0 < r →
      P {ω | ∀ n : ℤ, X 0 ω ≠ n * r} ≠ 0)
    (h : ℝ) (hh : 0 < h) :
    Tendsto (fun x : ℝ =>
      ∑' n : ℕ, P {ω | renewalSum X n ω ∈ Set.Ioc x (x + h)}) atTop
      (𝓝 (ENNReal.ofReal (h / ∫ ω, X 0 ω ∂P))) := by
  let μ := P.map (X 0)
  let U := renewalMeasure P X
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).mpr inferInstance
  have : SFinite U := by unfold U renewalMeasure; infer_instance
  have hn : ∀ᵐ y ∂μ, 0 ≤ y :=
    (ae_map_iff (hX 0).aemeasurable measurableSet_Ici).mpr (hnonneg 0)
  have hi : Integrable (fun y => y) μ :=
    (integrable_map_measure (by fun_prop) (hX 0).aemeasurable).mpr hint
  have heq : (∫ y, y ∂μ) = ∫ ω, X 0 ω ∂P :=
    integral_map (hX 0).aemeasurable (by fun_prop)
  have hm : 0 < ∫ y, y ∂μ := by
    rw [heq]
    exact integral_pos_of_nonlattice P (X 0) (hX 0) (hnonneg 0) hint hnonlattice
  have hl : ∀ r : ℝ, 0 < r → μ {y | ∀ k : ℤ, y ≠ k * r} ≠ 0 := by
    intro r hr
    have hs : MeasurableSet {y : ℝ | ∀ k : ℤ, y ≠ k * r} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun k => (measurableSet_singleton ((k : ℝ) * r)).compl
    rw [show μ = P.map (X 0) from rfl, Measure.map_apply (hX 0) hs]
    exact hnonlattice r hr
  have hfin : ∀ x, U (Set.Iic x) < ⊤ :=
    renewalMeasure_Iic_lt_top P X hX hindep hident hnonneg hnonlattice
  have hrenew : U = Measure.dirac 0 + U.conv μ :=
    renewalMeasure_eq_dirac_add_conv P X hX hindep hident
  have ht := tendsto_difference_of_renewal_drift (cumulative_mono hfin)
    (fun _ => measureReal_nonneg)
    (cumulative_increment_bound P X hX hindep hident hnonneg hnonlattice)
    hn hi hm hl (cumulative_drift hfin hn hrenew) h
  rw [heq] at ht
  apply (ENNReal.tendsto_ofReal ht).congr'
  filter_upwards with x
  rw [cumulative_difference hfin x h hh.le, Measure.real,
    ENNReal.ofReal_toReal (ne_of_lt ((measure_mono Set.Ioc_subset_Iic_self).trans_lt
      (hfin (x + h))))]
  exact renewalMeasure_apply P X hX _ measurableSet_Ioc

end LISPowerLaw.Proofs.Renewal

end
