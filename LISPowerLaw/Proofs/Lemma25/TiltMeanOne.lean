module

public import LISPowerLaw.Proofs.Lemma25.TiltMoment

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.Lemma25

/-- The finite-time Esscher density is integrable and has mean one. -/
theorem tilt_density_integrable_mean_one
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν)
    {a aStar : ℝ} (haStar : 0 < aStar)
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
    (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a)
    (t : ℝ≥0) :
    Integrable (fun ω => Real.exp (aStar * η t ω - (t : ℝ) * a)) P ∧
      ∫ ω, Real.exp (aStar * η t ω - (t : ℝ) * a) ∂P = 1 := by
  obtain ⟨hExp, hExpInt⟩ := exponential_moment_subordinator P η ν hη haStar hext hval t
  have hfun : (fun ω => Real.exp (aStar * η t ω - (t : ℝ) * a)) =
      fun ω => Real.exp (-(t : ℝ) * a) * Real.exp (aStar * η t ω) := by
    funext ω
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hExp.const_mul _
  · rw [hfun, integral_const_mul, hExpInt]
    rw [← Real.exp_add]
    simp

end LISPowerLaw.Proofs.Lemma25

end
