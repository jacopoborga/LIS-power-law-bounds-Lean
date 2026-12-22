module

public import LISPowerLaw.Proofs.BalancedPoisson.T134Passage

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- Bounded optional stopping for a nonnegative supermartingale in ENNReal
integral form. -/
theorem lintegral_stoppedValue_le_of_supermartingale
    {Ω : Type*} [m : MeasurableSpace Ω]
    (F : Filtration ℕ m) (P : Measure Ω) [SigmaFiniteFiltration P F]
    (M : ℕ → Ω → ℝ) (hM : Supermartingale M F P)
    (hMnn : ∀ n ω, 0 ≤ M n ω)
    (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime F τ)
    (N : ℕ) (hbdd : ∀ ω, τ ω ≤ (N : WithTop ℕ)) :
    ∫⁻ ω, ENNReal.ofReal (M (τ ω).untopA ω) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (M 0 ω) ∂P := by
  exact lintegral_stoppedValue_le_of_neg_submartingale F P M hM.neg hMnn
    τ hτ N hbdd
/-- Uniform bounds for bounded truncations pass to the stopped value on the
finite-time event. The target is defined to be zero when the stopping time is
infinite, so no convergence claim is needed on that event. -/
theorem lintegral_stoppedValue_finite_le_of_uniform_bound
    {Ω : Type*} [m : MeasurableSpace Ω]
    (F : Filtration ℕ m) (P : Measure Ω) (M : ℕ → Ω → ℝ)
    (hM : Supermartingale M F P)
    (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime F τ)
    (C : ℝ≥0∞)
    (hbound : ∀ N : ℕ,
      ∫⁻ ω, ENNReal.ofReal
        (M ((min (τ ω) (N : WithTop ℕ)).untopA) ω) ∂P ≤ C) :
    ∫⁻ ω, (if τ ω = ⊤ then 0 else
      ENNReal.ofReal (M (τ ω).untopA ω)) ∂P ≤ C := by
  let f : ℕ → Ω → ℝ≥0∞ := fun N ω => ENNReal.ofReal
    (M ((min (τ ω) (N : WithTop ℕ)).untopA) ω)
  let g : Ω → ℝ≥0∞ := fun ω => if τ ω = ⊤ then 0 else
    ENNReal.ofReal (M (τ ω).untopA ω)
  have hprog : IsStronglyProgressive F M :=
    hM.stronglyAdapted.isStronglyProgressive_of_discrete
  have hτmeas : Measurable τ := hτ.measurable.mono hτ.measurableSpace_le le_rfl
  have hstopmeas : Measurable (stoppedValue M τ) :=
    (measurable_stoppedValue hprog hτ).mono hτ.measurableSpace_le le_rfl
  have hg : Measurable g := by
    apply Measurable.ite
      (measurableSet_eq_fun hτmeas measurable_const)
    · exact measurable_const
    · exact ENNReal.measurable_ofReal.comp hstopmeas
  have hf : ∀ N, Measurable (f N) := by
    intro N
    have hτN := hτ.min_const N
    have hstopN : Measurable (stoppedValue M (fun ω => min (τ ω) (N : WithTop ℕ))) :=
      (measurable_stoppedValue hprog hτN).mono hτN.measurableSpace_le le_rfl
    exact ENNReal.measurable_ofReal.comp hstopN
  have hliminf : ∀ᵐ ω ∂P, g ω ≤ Filter.liminf (fun N => f N ω) Filter.atTop := by
    filter_upwards with ω
    by_cases htop : τ ω = ⊤
    · simp [g, htop]
    · cases hτω : τ ω with
      | top => exact False.elim (htop hτω)
      | coe k =>
          have heventually : ∀ᶠ N : ℕ in Filter.atTop, k ≤ N :=
            Filter.eventually_atTop.2 ⟨k, fun N hN => hN⟩
          have heq : ∀ᶠ N : ℕ in Filter.atTop, f N ω = g ω := by
            filter_upwards [heventually] with N hN
            have hle : (k : WithTop ℕ) ≤ (N : WithTop ℕ) := by exact_mod_cast hN
            simp [f, g, hτω, min_eq_left hle]
          have heq' : (fun _ : ℕ => g ω) =ᶠ[Filter.atTop]
              (fun N => f N ω) := heq.mono fun _ h => h.symm
          have hTend : Tendsto (fun N => f N ω) Filter.atTop (𝓝 (g ω)) :=
            tendsto_const_nhds.congr' heq'
          exact (hTend.liminf_eq.symm).le
  exact lintegral_le_of_le_liminf_uniform_bound P f hf g C hbound hliminf
end LISPowerLaw.Proofs.BalancedPoisson

end
