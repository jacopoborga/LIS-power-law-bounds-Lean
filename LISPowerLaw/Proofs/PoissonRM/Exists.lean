module

public import LISPowerLaw.Proofs.PoissonRM.ConstructionBlocks

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
/-- A sigma-finite intensity admits a Poisson random measure with that intensity. -/
theorem exists_isLaplacePRM {α : Type} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (N : Ω → Measure α),
      IsLaplacePRM N P μ ∧ Measurable N := by
  classical
  by_cases hα : Nonempty α
  · letI := hα
    obtain ⟨B, hB, hdisj, hcover, hfinite⟩ := exists_disjoint_finiteMeasure_partition μ
    let m : ℕ → FiniteMeasure α := fun i => finiteMeasure_restrictBlock μ (B i) (hfinite i)
    let r : ℕ → ℝ≥0 := fun i => (m i).mass
    let ν : ℕ → Measure α := fun i => (m i).normalize
    let P : Measure (ℕ → (ℕ → α) × ℕ) := countablePoissonBlockProbability r ν
    let N : (ℕ → (ℕ → α) × ℕ) → Measure α := countablePoissonBlockN
    have hprob (i : ℕ) : IsProbabilityMeasure (ν i) := by
      dsimp [ν]
      infer_instance
    haveI : ∀ i, IsProbabilityMeasure (ν i) := hprob
    refine ⟨ℕ → (ℕ → α) × ℕ, inferInstance, P, N, ?_, ?_⟩
    · change IsProbabilityMeasure P ∧ _
      refine ⟨isProbabilityMeasure_countablePoissonBlockProbability r ν, ?_⟩
      intro f hf hf0 hfi
      have hdef0 : ∀ x, 0 ≤ 1 - Real.exp (-f x) := by
        intro x
        have harg : -f x ≤ 0 := by linarith [hf0 x]
        have he := Real.exp_le_one_iff.mpr harg
        linarith
      have hdefmeas : Measurable (fun x => 1 - Real.exp (-f x)) := by
        fun_prop
      have hdefbound : ∀ x, ‖1 - Real.exp (-f x)‖ ≤ f x := by
        intro x
        rw [Real.norm_eq_abs, abs_of_nonneg (hdef0 x)]
        have he := Real.add_one_le_exp (-f x)
        linarith
      have hdef : Integrable (fun x => 1 - Real.exp (-f x)) μ :=
        hfi.mono' hdefmeas.aestronglyMeasurable
          (Filter.Eventually.of_forall hdefbound)
      have hae := ae_integrable_countablePoissonBlockN_of_partition μ B hB hdisj
        hcover hfinite f hfi hf hf0
      have hseries := hasSum_poissonBlock_laplace_defect_of_partition μ B hB hdisj
        hcover hfinite f hf hf0 hdef
      have hmeasN := measurable_countablePoissonBlockN (α := α)
      have hLapMeas := measurable_laplace_of_randomMeasure N hmeasN f hf hf0
      have hEqLap : ∀ᵐ ω ∂P,
          Real.exp (-((∫⁻ x, ENNReal.ofReal (f x) ∂N ω).toReal)) =
            Real.exp (-∫ x, f x ∂N ω) := by
        filter_upwards [hae] with ω hω
        have heq := integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall hf0) hω.aestronglyMeasurable
        exact congrArg (fun z : ℝ => Real.exp (-z)) heq.symm
      refine ⟨hae, hLapMeas.aemeasurable.congr hEqLap, ?_⟩
      have hFormula := countablePoissonBlocks_laplace_of_ae_integrable r ν f
        hf.stronglyMeasurable hf0 hae hseries.summable
      rw [hseries.tsum_eq] at hFormula
      simpa only [P, N, sub_eq_add_neg, neg_sub] using hFormula
    · dsimp [N]
      exact measurable_countablePoissonBlockN (α := α)
  · haveI : IsEmpty α := ⟨fun x => hα ⟨x⟩⟩
    have hμ : μ = 0 := by
      apply Measure.ext
      intro s hs
      have hs0 : s = ∅ := Set.eq_empty_of_isEmpty s
      simp [hs0]
    refine ⟨Unit, inferInstance, Measure.dirac (), fun _ => 0, ?_, measurable_const⟩
    have hzero : IsLaplacePRM (fun _ : Unit => (0 : Measure α))
        (Measure.dirac ()) (0 : Measure α) := by
      refine ⟨inferInstance, ?_⟩
      intro f hf hf0 hfi
      simp
    simpa [hμ] using hzero

end LISPowerLaw.Proofs.PoissonRM

end
