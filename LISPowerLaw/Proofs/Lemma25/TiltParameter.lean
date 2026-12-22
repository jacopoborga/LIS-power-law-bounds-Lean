module

public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.Lemma25

/-- The exponential-root equation forces a strictly positive killing parameter
when the Lévy measure is nonzero. -/
theorem tilt_parameter_pos
    {ν : Measure (Set.Ioi (0 : ℝ))} (hν : ν ≠ 0)
    {a aStar : ℝ} (haStar : 0 < aStar)
    (hext : Integrable
      (fun x : Set.Ioi (0 : ℝ) => Real.exp (aStar * x) - 1) ν)
    (hval : ∫ x, (1 - Real.exp (aStar * (x : ℝ))) ∂ν = -a) :
    0 < a := by
  let g : Set.Ioi (0 : ℝ) → ℝ := fun x => Real.exp (aStar * (x : ℝ)) - 1
  have hgpos : ∀ x, 0 < g x := by
    intro x
    dsimp [g]
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos haStar x.2))
  have hgnonneg : 0 ≤ᵐ[ν] g := Filter.Eventually.of_forall fun x => (hgpos x).le
  have hsupp : 0 < ν (Function.support g) := by
    have hsupport : Function.support g = Set.univ := by
      ext x
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (hgpos x).ne'
    rw [hsupport]
    exact MeasureTheory.Measure.measure_univ_pos.mpr hν
  have hgintegral : 0 < ∫ x, g x ∂ν :=
    (integral_pos_iff_support_of_nonneg_ae hgnonneg (by simpa [g] using hext)).2 hsupp
  have hval' : (∫ x, g x ∂ν) = a := by
    rw [show (fun x : Set.Ioi (0 : ℝ) => g x) =
      fun x : Set.Ioi (0 : ℝ) => -(1 - Real.exp (aStar * (x : ℝ))) by
        funext x
        dsimp [g]
        ring, integral_neg, hval]
    ring
  rw [← hval']
  exact hgintegral

/-- The exponential tilt's Lévy exponent is exactly the parameter `a`. -/
theorem tilt_exponent_eq_a
    {ν : Measure (Set.Ioi (0 : ℝ))} {a aStar : ℝ}
    (hext : Integrable
      (fun x : Set.Ioi (0 : ℝ) => Real.exp (aStar * x) - 1) ν)
    (hval : ∫ x, (1 - Real.exp (aStar * (x : ℝ))) ∂ν = -a) :
    Integrable (fun x : Set.Ioi (0 : ℝ) => Real.exp (aStar * x) - 1) ν ∧
      ∫ x, Real.exp (aStar * (x : ℝ)) - 1 ∂ν = a := by
  refine ⟨hext, ?_⟩
  have hfun : (fun x : Set.Ioi (0 : ℝ) => Real.exp (aStar * x) - 1) =
      fun x : Set.Ioi (0 : ℝ) => -(1 - Real.exp (aStar * (x : ℝ))) := by
    funext x
    ring
  rw [hfun, integral_neg, hval]
  ring

end LISPowerLaw.Proofs.Lemma25

end
