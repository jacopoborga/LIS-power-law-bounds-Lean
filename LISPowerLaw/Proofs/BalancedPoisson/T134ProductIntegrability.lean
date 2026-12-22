module

public import LISPowerLaw.Proofs.BalancedPoisson.T134DyadicIndependence

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- A finite product of independent, strictly positive integrable variables
is integrable. Independence factors its integral into positive finite
integrals, so the product integral is nonzero and `Integrable.of_integral_ne_zero`
applies. -/
theorem integrable_finset_prod_of_iIndepFun_of_pos
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : ι → Ω → ℝ)
    (hRint : ∀ i, Integrable (R i) P)
    (hRpos : ∀ i ω, 0 < R i ω)
    (hRindep : iIndepFun R P) :
    Integrable (fun ω => ∏ i, R i ω) P := by
  have hRmean_pos : ∀ i, 0 < ∫ ω, R i ω ∂P := by
    intro i
    have hnonneg : ∀ ω, 0 ≤ R i ω := fun ω => (hRpos i ω).le
    have hsupport : P (Function.support (R i)) > 0 := by
      have hsupp : Function.support (R i) = Set.univ := by
        ext ω
        simp only [Function.mem_support, Set.mem_univ, iff_true]
        exact (hRpos i ω).ne'
      rw [hsupp, measure_univ]
      exact one_pos
    exact (integral_pos_iff_support_of_nonneg hnonneg (hRint i)).2 hsupport
  have hprod := hRindep.integral_fun_prod_eq_prod_integral
    (fun i => (hRint i).aestronglyMeasurable)
  apply Integrable.of_integral_ne_zero
  rw [hprod]
  exact (Finset.prod_pos fun i _ => hRmean_pos i).ne'
end LISPowerLaw.Proofs.BalancedPoisson

end
