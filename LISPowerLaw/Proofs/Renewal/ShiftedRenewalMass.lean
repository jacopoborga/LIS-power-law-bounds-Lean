module

public import LISPowerLaw.Proofs.Renewal.LocalFiniteness

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace LISPowerLaw.Proofs.Renewal

/-- A shifted renewal term has the same Chernoff bound as an ordinary renewal
term, since every shifted increment has the original law. -/
theorem shifted_renewal_term_le_laplace_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hnonneg : ∀ i, 0 ≤ᵐ[P] X i) (j k : ℕ) (x : ℝ) :
    P {ω | (∑ i ∈ Finset.range k, X (j + i) ω) ≤ x} ≤
      ENNReal.ofReal (Real.exp x * (∫ ω, Real.exp (-X 0 ω) ∂P) ^ k) := by
  let Y : ℕ → Ω → ℝ := fun i ω => X (j + i) ω
  have hY (i : ℕ) : Measurable (Y i) := hX (j + i)
  have hindepY : iIndepFun Y P := by
    apply hindep.precomp
    intro i₁ i₂ hij
    omega
  have hidentY (i : ℕ) : IdentDistrib (Y i) (Y 0) P P := by
    have h₁ := hident (j + i)
    have h₀ := hident j
    exact h₁.trans h₀.symm
  have hnonnegY (i : ℕ) : 0 ≤ᵐ[P] Y i := hnonneg (j + i)
  have hq : ∫ ω, Real.exp (-Y 0 ω) ∂P =
      ∫ ω, Real.exp (-X 0 ω) ∂P := by
    have hdist := (hident j).comp (show Measurable (fun y : ℝ => Real.exp (-y)) by fun_prop)
    simpa only [Function.comp_apply, Y, Nat.add_zero] using hdist.integral_eq
  have hbound := renewal_term_le_laplace_bound P Y hY hindepY hidentY hnonnegY k x
  rw [hq] at hbound
  simpa only [renewalSum_apply, Y] using hbound
end LISPowerLaw.Proofs.Renewal

end
