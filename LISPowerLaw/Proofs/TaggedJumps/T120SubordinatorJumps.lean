module

public import LISPowerLaw.Proofs.Subordinator.JumpMeasure

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedJumps

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- The jump measure PRM theorem, reconstructed from the reference process and path uniqueness. -/
theorem taggedPathJumpMeasure_isLaplacePRM
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    (hX : IsSubordinatorLM X P ν) :
    IsLaplacePRM (fun ω => Subordinator.pathJumpMeasure (fun u => X u ω)) P
      (lebesgueNNRealM.prod ν) ∧
      AEMeasurable (fun ω => Subordinator.pathJumpMeasure (fun u => X u ω)) P := by
  have hν : Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ))) ν := by
    simpa using (hX.2.2.2.2 1 1 zero_le_one).2.1
  obtain ⟨P', Y, hY, hN, hNY⟩ := Subordinator.exists_poisson_jump_reference hν
  exact Subordinator.pathJumpMeasure_isLaplacePRM_of_reference hX hY hN
    PoissonRM.measurable_countablePoissonBlockN.aemeasurable hNY

/-- A finite variation subordinator with zero drift is the cumulative sum of its jumps. -/
theorem taggedPath_eq_jumpSum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    (hX : IsSubordinatorLM X P ν) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ENNReal.ofReal (X t ω) =
      ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ t}, ENNReal.ofReal (z.2 : ℝ)
        ∂Subordinator.pathJumpMeasure (fun u => X u ω) := by
  have hν : Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ))) ν := by
    simpa using (hX.2.2.2.2 1 1 zero_le_one).2.1
  obtain ⟨hN, hNm⟩ := taggedPathJumpMeasure_isLaplacePRM hX
  obtain ⟨hfinite, hY⟩ :=
    PoissonTime.isSubordinatorLM_of_isLaplacePRM hN hNm hν
  have heq := Subordinator.IsSubordinatorLM.ae_eq_of_le hX hY (by
    filter_upwards [Subordinator.IsSubordinatorLM.ae_jumpSum_le hX, hX.2.1]
      with ω hle hpath t
    have hpos : 0 ≤ X t ω := by
      have hnonneg := hpath.2.1 (show (0 : ℝ≥0) ≤ t from bot_le)
      change X 0 ω ≤ X t ω at hnonneg
      rw [hpath.1] at hnonneg
      exact hnonneg
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle t)).trans_eq
      (ENNReal.toReal_ofReal hpos))
  filter_upwards [heq, hfinite] with ω hω hf t
  rw [show X t ω = _ from congrFun hω t, ENNReal.ofReal_toReal (hf t)]

end LISPowerLaw.Proofs.TaggedJumps

end
