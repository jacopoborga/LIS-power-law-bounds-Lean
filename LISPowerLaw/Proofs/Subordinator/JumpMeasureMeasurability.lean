module

public import LISPowerLaw.Proofs.Subordinator.JumpMeasureCore

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Laplace integrability of a subordinator makes each real-valued coordinate measurable. -/
theorem IsSubordinatorLM.aemeasurable_eval {X : ℝ≥0 → Ω → ℝ}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    (hX : IsSubordinatorLM X P ν) (t : ℝ≥0) : AEMeasurable (X t) P := by
  have hLap := hX.2.2.2.2 t 1 (by norm_num)
  have hExp : AEMeasurable (fun ω => Real.exp (-X t ω)) P := by
    simpa using hLap.1.aemeasurable
  have hLog : AEMeasurable (fun ω => -Real.log (Real.exp (-X t ω))) P :=
    (Real.measurable_log.neg).comp_aemeasurable hExp
  have hEq : (X t) =ᵐ[P] fun ω => -Real.log (Real.exp (-X t ω)) := by
    filter_upwards [] with ω
    simp
  exact hLog.congr hEq.symm

end LISPowerLaw.Proofs.Subordinator

end
