module

public import LISPowerLaw.Proofs.BalancedPoisson.T134Passage

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- A moment bound under the law of an increment transfers to the increment
random variable itself. -/
theorem integral_comp_le_one_of_HasLaw
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (P : Measure Ω) (μ : Measure β) (X : Ω → β) (f : β → ℝ)
    (hX : HasLaw X μ P) (hf : AEStronglyMeasurable f μ)
    (hbound : ∫ x, f x ∂μ ≤ 1) : ∫ ω, f (X ω) ∂P ≤ 1 := by
  calc
    ∫ ω, f (X ω) ∂P = ∫ x, f x ∂μ := by
      simpa only [Function.comp_apply] using hX.integral_comp hf
    _ ≤ 1 := hbound

/-- A bound for the exponential transform of the law of a paired increment
transfers to its random realization. -/
theorem expLinear_pair_integral_le_one_of_HasLaw
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (μ : Measure (ℝ × ℝ)) (D : Ω → ℝ × ℝ)
    (κ γ : ℝ)
    (hD : HasLaw D μ P)
    (hMoment : ∫ z, Real.exp (κ * z.1 + γ * z.2) ∂μ ≤ 1) :
    ∫ ω, Real.exp (κ * (D ω).1 + γ * (D ω).2) ∂P ≤ 1 := by
  apply integral_comp_le_one_of_HasLaw P μ D
    (fun z => Real.exp (κ * z.1 + γ * z.2)) hD ?_ hMoment
  exact (by fun_prop : Measurable (fun z : ℝ × ℝ => Real.exp (κ * z.1 + γ * z.2)))
    |>.aestronglyMeasurable

/-- A product process with independent successive factors of mean at most one
is a supermartingale for the natural filtration of those factors. -/
theorem supermartingale_of_iIndep_multiplicative_steps
    {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (R M : ℕ → Ω → ℝ)
    (hRstrong : ∀ n, StronglyMeasurable (R n))
    (hRint : ∀ n, Integrable (R n) P)
    (hRmean : ∀ n, ∫ ω, R n ω ∂P ≤ 1)
    (hRindep : iIndepFun R P)
    (hAdapt : StronglyAdapted (Filtration.natural R hRstrong) M)
    (hMint : ∀ n, Integrable (M n) P)
    (hMnn : ∀ n, 0 ≤ᵐ[P] M n)
    (hFactor : ∀ n, M (n + 1) =ᵐ[P] fun ω => M n ω * R (n + 1) ω) :
    Supermartingale M (Filtration.natural R hRstrong) P := by
  apply supermartingale_nat hAdapt hMint
  intro n
  have hRce := hRindep.condExp_natural_ae_eq_of_lt hRstrong (Nat.lt_succ_self n)
  have hprodint : Integrable (fun ω => M n ω * R (n + 1) ω) P :=
    (hMint (n + 1)).congr (hFactor n)
  have hce : P[M (n + 1) | Filtration.natural R hRstrong n] =ᵐ[P]
      fun ω => M n ω * P[R (n + 1) | Filtration.natural R hRstrong n] ω := by
    exact (condExp_congr_ae (hFactor n)).trans
      (condExp_mul_of_stronglyMeasurable_left (hAdapt n)
        hprodint (hRint (n + 1)))
  filter_upwards [hce, hRce, hMnn n] with ω hω hRω hMω
  rw [hω, hRω]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (hRmean (n + 1)) hMω

/-- The finite products of independent nonnegative factors of mean at most one
form a supermartingale in the factors' natural filtration. -/
theorem factorProduct_supermartingale
    {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsFiniteMeasure P] (R : ℕ → Ω → ℝ)
    (hRstrong : ∀ n, StronglyMeasurable (R n))
    (hRint : ∀ n, Integrable (R n) P)
    (hRmean : ∀ n, ∫ ω, R n ω ∂P ≤ 1)
    (hRindep : iIndepFun R P)
    (hRnn : ∀ n ω, 0 ≤ R n ω)
    (hMInt : ∀ n, Integrable
      (fun ω => ∏ k ∈ Finset.range (n + 1), R k ω) P) :
    Supermartingale
      (fun n ω => ∏ k ∈ Finset.range (n + 1), R k ω)
      (Filtration.natural R hRstrong) P := by
  have hRadapt : StronglyAdapted (Filtration.natural R hRstrong) R :=
    Filtration.stronglyAdapted_natural hRstrong
  have hAdapt : StronglyAdapted (Filtration.natural R hRstrong)
      (fun n ω => ∏ k ∈ Finset.range (n + 1), R k ω) := by
    intro n
    apply Finset.stronglyMeasurable_fun_prod
    intro k hk
    exact (hRadapt k).mono ((Filtration.natural R hRstrong).mono
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  have hMnn : ∀ n, 0 ≤ᵐ[P] fun ω => ∏ k ∈ Finset.range (n + 1), R k ω := by
    intro n
    filter_upwards with ω
    exact Finset.prod_nonneg fun k hk => hRnn k ω
  have hFactor : ∀ n,
      (fun ω => ∏ k ∈ Finset.range (n + 1 + 1), R k ω) =ᵐ[P]
        fun ω => (∏ k ∈ Finset.range (n + 1), R k ω) * R (n + 1) ω := by
    intro n
    filter_upwards with ω
    simp [Finset.prod_range_succ]
  exact supermartingale_of_iIndep_multiplicative_steps P R
    (fun n ω => ∏ k ∈ Finset.range (n + 1), R k ω)
    hRstrong hRint hRmean hRindep hAdapt hMInt hMnn hFactor
end LISPowerLaw.Proofs.BalancedPoisson

end
