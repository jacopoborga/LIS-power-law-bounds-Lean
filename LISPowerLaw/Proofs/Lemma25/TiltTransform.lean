module

public import LISPowerLaw.Proofs.Lemma25.TiltTransition

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.Lemma25

/-- Every smaller positive exponential tilt is integrable and has the usual
exponential moment, using the original tilted moment as a majorant. -/
theorem exponential_moment_subordinator_below_tilt
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν)
    {aStar c : ℝ} (hc : 0 < c) (hc_le : c ≤ aStar)
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
    (t : ℝ≥0) :
    Integrable (fun z : Set.Ioi (0 : ℝ) => Real.exp (c * z) - 1) ν ∧
      Integrable (fun ω => Real.exp (c * η t ω)) P ∧
      ∫ ω, Real.exp (c * η t ω) ∂P =
        Real.exp ((t : ℝ) * ∫ z, Real.exp (c * (z : ℝ)) - 1 ∂ν) := by
  let f : Set.Ioi (0 : ℝ) → ℝ := fun z => Real.exp (c * z) - 1
  let g : Set.Ioi (0 : ℝ) → ℝ := fun z => Real.exp (aStar * z) - 1
  have hfmeas : AEStronglyMeasurable f ν := by
    have hm : Measurable f := by
      dsimp [f]
      fun_prop
    exact hm.aestronglyMeasurable
  have hbound : ∀ᵐ z ∂ν, ‖f z‖ ≤ g z := by
    filter_upwards with z
    have hz : 0 < (z : ℝ) := z.2
    have hcz : c * (z : ℝ) ≤ aStar * (z : ℝ) :=
      mul_le_mul_of_nonneg_right hc_le hz.le
    have hf_nonneg : 0 ≤ f z := by
      dsimp [f]
      have h := Real.add_one_le_exp (c * (z : ℝ))
      nlinarith [mul_nonneg hc.le hz.le]
    have hg_nonneg : 0 ≤ g z := by
      dsimp [g]
      have h := Real.add_one_le_exp (aStar * (z : ℝ))
      nlinarith [mul_nonneg (le_trans hc.le hc_le) hz.le]
    rw [Real.norm_eq_abs, abs_of_nonneg hf_nonneg]
    dsimp [f, g]
    linarith [Real.exp_le_exp.mpr hcz]
  have hextC : Integrable f ν := hext.mono' hfmeas hbound
  let ac : ℝ := ∫ z, f z ∂ν
  have hvalC : ∫ z, (1 - Real.exp (c * (z : ℝ))) ∂ν = -ac := by
    have hfun : (fun z : Set.Ioi (0 : ℝ) => 1 - Real.exp (c * (z : ℝ))) = -f := by
      funext z
      dsimp [f]
      ring
    calc
      _ = ∫ z, -f z ∂ν := by
        simpa using congrArg (fun h : Set.Ioi (0 : ℝ) → ℝ => ∫ z, h z ∂ν) hfun
      _ = -(∫ z, f z ∂ν) := integral_neg f
      _ = -ac := by rfl
  have hmoment := exponential_moment_subordinator P η ν hη hc hextC hvalC t
  refine ⟨hextC, hmoment.1, ?_⟩
  simpa [ac, f] using hmoment.2

/-- Laplace transform under the finite-time Esscher density, expressed through
the exponentially tilted Lévy measure. -/
theorem tilted_laplace_integral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν)
    {a aStar : ℝ}
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
    (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a)
    (t : ℝ≥0) (q : ℝ) (hq : 0 ≤ q) :
    Integrable (fun ω => Real.exp (aStar * η t ω - (t : ℝ) * a) *
      Real.exp (-q * η t ω)) P ∧
    Integrable (fun z : Set.Ioi (0 : ℝ) =>
      Real.exp (aStar * (z : ℝ)) * (1 - Real.exp (-q * (z : ℝ)))) ν ∧
    ∫ ω, Real.exp (aStar * η t ω - (t : ℝ) * a) *
      Real.exp (-q * η t ω) ∂P =
      Real.exp (-(t : ℝ) * ∫ z,
        Real.exp (aStar * (z : ℝ)) * (1 - Real.exp (-q * (z : ℝ))) ∂ν) := by
  let L : Set.Ioi (0 : ℝ) → ℝ := fun z =>
    Real.exp (aStar * (z : ℝ)) * (1 - Real.exp (-q * (z : ℝ)))
  let W : Ω → ℝ := fun ω =>
    Real.exp (aStar * η t ω - (t : ℝ) * a) * Real.exp (-q * η t ω)
  by_cases hqstar : aStar ≤ q
  · let r : ℝ := q - aStar
    have hr : 0 ≤ r := by dsimp [r]; linarith
    have hqR : (q : ℝ) = aStar + r := by
      dsimp [r]
      ring
    have hνLap := hη.2.2.2.2 t r hr
    have hLfun : L = fun z : Set.Ioi (0 : ℝ) =>
        (Real.exp (aStar * (z : ℝ)) - 1) +
          (1 - Real.exp (-r * (z : ℝ))) := by
      funext z
      dsimp [L]
      calc
        _ = Real.exp (aStar * (z : ℝ)) -
            Real.exp (aStar * (z : ℝ)) * Real.exp (-q * (z : ℝ)) := by ring
        _ = Real.exp (aStar * (z : ℝ)) - Real.exp (-r * (z : ℝ)) := by
          congr 1
          rw [← Real.exp_add]
          congr 1
          rw [hqR]
          ring
        _ = (Real.exp (aStar * (z : ℝ)) - 1) +
            (1 - Real.exp (-r * (z : ℝ))) := by ring
    have hLInt : Integrable L ν := by
      rw [hLfun]
      change Integrable
        ((fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) +
          (fun z : Set.Ioi (0 : ℝ) => 1 - Real.exp (-r * (z : ℝ)))) ν
      exact hext.add hνLap.2.1
    have hLval : ∫ z, L z ∂ν = a +
        ∫ z, 1 - Real.exp (-r * (z : ℝ)) ∂ν := by
      rw [hLfun, integral_add hext hνLap.2.1,
        (tilt_exponent_eq_a hext hval).2]
    have hWfun : W = fun ω =>
        Real.exp (-(t : ℝ) * a) * Real.exp (-r * η t ω) := by
      funext ω
      dsimp [W]
      calc
        _ = Real.exp ((aStar * η t ω - (t : ℝ) * a) + (-q * η t ω)) := by
          rw [← Real.exp_add]
        _ = Real.exp (-(t : ℝ) * a + (-r * η t ω)) := by
          congr 1
          rw [hqR]
          ring_nf
        _ = _ := by rw [Real.exp_add]
    have hWint : Integrable W P := by
      rw [hWfun]
      exact hνLap.1.const_mul _
    have hWval : ∫ ω, W ω ∂P =
        Real.exp (-(t : ℝ) * a) *
          Real.exp (-(t : ℝ) * ∫ z, 1 - Real.exp (-r * (z : ℝ)) ∂ν) := by
      rw [hWfun, integral_const_mul, hνLap.2.2]
    refine ⟨hWint, hLInt, ?_⟩
    calc
      _ = Real.exp (-(t : ℝ) * a) *
          Real.exp (-(t : ℝ) * ∫ z, 1 - Real.exp (-r * (z : ℝ)) ∂ν) := hWval
      _ = Real.exp (-(t : ℝ) * ∫ z, L z ∂ν) := by
        rw [hLval, ← Real.exp_add]
        congr 1
        ring

  · have hqstar' : q < aStar := lt_of_not_ge hqstar
    let c : ℝ := aStar - q
    have hc : 0 < c := by dsimp [c]; linarith
    have hcle : c ≤ aStar := by dsimp [c]; linarith
    have hsmall := exponential_moment_subordinator_below_tilt
      P η ν hη hc hcle hext t
    have hLfun : L = fun z : Set.Ioi (0 : ℝ) =>
        (Real.exp (aStar * (z : ℝ)) - 1) -
          (Real.exp (c * (z : ℝ)) - 1) := by
      funext z
      dsimp [L, c]
      calc
        _ = Real.exp (aStar * (z : ℝ)) -
            Real.exp (aStar * (z : ℝ)) * Real.exp (-q * (z : ℝ)) := by ring
        _ = Real.exp (aStar * (z : ℝ)) - Real.exp (c * (z : ℝ)) := by
          congr 1
          rw [← Real.exp_add]
          congr 1
          ring
        _ = (Real.exp (aStar * (z : ℝ)) - 1) -
            (Real.exp (c * (z : ℝ)) - 1) := by ring
    have hLInt : Integrable L ν := by
      rw [hLfun]
      change Integrable
        ((fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) -
          (fun z : Set.Ioi (0 : ℝ) => Real.exp (c * (z : ℝ)) - 1)) ν
      exact hext.sub hsmall.1
    have hLval : ∫ z, L z ∂ν = a -
        ∫ z, Real.exp (c * (z : ℝ)) - 1 ∂ν := by
      rw [hLfun, integral_sub hext hsmall.1,
        (tilt_exponent_eq_a hext hval).2]
    have hWfun : W = fun ω =>
        Real.exp (-(t : ℝ) * a) * Real.exp (c * η t ω) := by
      funext ω
      dsimp [W, c]
      calc
        _ = Real.exp ((aStar * η t ω - (t : ℝ) * a) + (-q * η t ω)) := by
          rw [← Real.exp_add]
        _ = Real.exp (-(t : ℝ) * a + (aStar - q) * η t ω) := by
          congr 1
          ring_nf
        _ = _ := by rw [Real.exp_add]
    have hWint : Integrable W P := by
      rw [hWfun]
      exact hsmall.2.1.const_mul _
    have hWval : ∫ ω, W ω ∂P =
        Real.exp (-(t : ℝ) * a) *
          Real.exp ((t : ℝ) * ∫ z, Real.exp (c * (z : ℝ)) - 1 ∂ν) := by
      rw [hWfun, integral_const_mul, hsmall.2.2]
    refine ⟨hWint, hLInt, ?_⟩
    calc
      _ = Real.exp (-(t : ℝ) * a) *
          Real.exp ((t : ℝ) * ∫ z, Real.exp (c * (z : ℝ)) - 1 ∂ν) := hWval
      _ = Real.exp (-(t : ℝ) * ∫ z, L z ∂ν) := by
        rw [hLval, ← Real.exp_add]
        congr 1
        ring

/-- Under a finite-horizon tilt, each earlier state has the Laplace transform
of the zero-drift subordinator with Lévy measure `exp(aStar * z) * ν`. -/
theorem finite_tilt_laplace_transform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν)
    {a aStar : ℝ} (haStar : 0 < aStar)
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
    (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a)
    (t n : ℝ≥0) (htn : t ≤ n) (q : ℝ) (hq : 0 ≤ q) :
    ∫ ω, Real.exp (-q * η t ω) ∂(finiteTiltMeasure P η a aStar n) =
      Real.exp (-(t : ℝ) * ∫ z,
        Real.exp (aStar * (z : ℝ)) * (1 - Real.exp (-q * (z : ℝ))) ∂ν) := by
  let φ : ℝ → ℝ := fun x => Real.exp (-q * x)
  have hφ : Measurable φ := by
    dsimp [φ]
    fun_prop
  have hCons := finite_tilt_marginal_consistent
    P η ν hη haStar hext hval t n htn φ hφ
  have hT := finite_tilt_integral_eq_weighted_integral
    P η ν hη haStar hext hval t (fun ω => φ (η t ω))
  have hLap := tilted_laplace_integral P η ν hη hext hval t q hq
  calc
    _ = ∫ ω, φ (η t ω) ∂(finiteTiltMeasure P η a aStar t) := by
      simpa [φ] using hCons
    _ = ∫ ω, Real.exp (aStar * η t ω - (t : ℝ) * a) *
        Real.exp (-q * η t ω) ∂P := by
      simpa [φ, Function.comp_def] using hT
    _ = _ := hLap.2.2
end LISPowerLaw.Proofs.Lemma25

end
