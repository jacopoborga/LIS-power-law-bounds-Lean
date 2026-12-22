module

public import LISPowerLaw.Proofs.P2Mirror.Defs

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- A finite measure concentrated on `[0,1]` is unchanged by restricting to that interval. -/
theorem restrict_Icc_eq_of_compl_null {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) : μ.restrict (Set.Icc 0 1) = μ := by
  apply Measure.restrict_eq_self_of_ae_mem
  exact (mem_ae_iff).2 hμ

end LISPowerLaw.Proofs.PoissonRM

end
