module

public import LISPowerLaw.Proofs.Lemma25.PassageChange
public import LISPowerLaw.Proofs.Lemma25.TiltPotential
public import LISPowerLaw.Proofs.Lemma25.CrossingCompensation
public import LISPowerLaw.Proofs.Lemma25.OvershootTail

/-!
# First-passage bounds

* Identify the one-time and two-time tilted laws with a common subordinator.
* Pass the grid change of measure to first passage by right continuity.
* Bound occupation of closed unit bands and compensate the crossing jump.
* Choose a uniform overshoot cutoff and apply the two exponential comparisons.
-/

@[expose] public section

namespace LISPowerLaw.Proofs.Lemma25
open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- A uniform bound on the convolution gives a uniform lower bound on
the residual exponential weight. -/
private theorem residual_lower {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {μ : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite μ]
    (hX : IsSubordinatorLM X Q μ) (hμ : μ ≠ 0)
    {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 ≤ y)
    (C : ℝ≥0∞)
    (hband : ∀ r, (∫⁻ t, Q {ω | X t ω ∈ Set.Icc r (r+1)} ∂lebesgueNNRealM) ≤ C)
    (htail : C * (∫⁻ v in Set.Ioi (y - 1), μ {z | v < (z : ℝ)} ∂volume) ≤
      ENNReal.ofReal (1 / 2 : ℝ)) :
    Real.exp (-c * y) / 2 * Real.exp (-c * x) ≤ ∫ ω, passageWeight X 0 c x ω ∂Q := by
  have := hX.1
  let d := Real.exp (-c * (x+y))
  let A := {ω | passageWeight X 0 c x ω < d}
  have hm := passageWeight_meas hX hμ 0 c hx
  have hA : NullMeasurableSet A Q := hm.nullMeasurableSet_preimage measurableSet_Iio
  have hfin : ∀ᵐ ω ∂Q, LISPowerLaw.firstPassageTime (fun s => X s ω) x ≠ ⊤ := by
    rw [ae_iff]
    simpa using firstPassage_finite_ae Q X μ hX hμ x
  obtain ⟨U, hU, hover⟩ := exists_overshoot_potential hX
  have hbad : Q A ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
    refine (hover x y hx hy A hA ?_).trans
      ((overshoot_convolution_le U μ C (fun r => (hU r).trans_le (hband r)) x y).trans htail)
    filter_upwards [hfin] with ω hf hω
    refine ⟨hf, ?_⟩
    change passageWeight X 0 c x ω < d at hω
    simp only [passageWeight, d, neg_zero, zero_mul, zero_sub, ← neg_mul,
      Real.exp_lt_exp] at hω
    by_contra! h
    exact hω.not_ge (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hc.le))
  have hgood : 1 / 2 ≤ Q.real Aᶜ := by
    rw [probReal_compl_eq_one_sub₀ hA, measureReal_def]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
    rw [ENNReal.toReal_ofReal (by norm_num)] at h
    linarith
  have hi : Integrable (passageWeight X 0 c x) Q := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards [firstPassage_state_ge_level_ae Q X μ hX hμ x] with ω hl
    simp only [passageWeight, neg_zero, zero_mul, zero_sub, Real.norm_of_nonneg
      (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hc.le (hx.le.trans hl))
  calc
    _ = 1 / 2 * d := by
      unfold d
      rw [mul_add, Real.exp_add]
      ring
    _ ≤ Q.real Aᶜ * d := mul_le_mul_of_nonneg_right hgood (Real.exp_nonneg _)
    _ = ∫ ω, Aᶜ.indicator (fun _ => d) ω ∂Q := by
      rw [integral_indicator₀ hA.compl, setIntegral_const, smul_eq_mul]
    _ ≤ _ := by
      apply integral_mono_ae ((integrable_const d).indicator₀ hA.compl) hi
      filter_upwards with ω
      by_cases hw : ω ∈ Aᶜ
      · rw [Set.indicator_of_mem hw]
        exact le_of_not_gt hw
      · rw [Set.indicator_of_notMem hw]
        exact Real.exp_nonneg _

theorem lem2_5_unfolded
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν)
    (hν : ν ≠ 0)
    (a aStar : ℝ) (ha : 0 ≤ a) (haStar : 0 < aStar)
    (hext : Integrable (fun x : Set.Ioi (0 : ℝ) => Real.exp (aStar * x) - 1) ν)
    (hval : ∫ x, (1 - Real.exp (aStar * (x : ℝ))) ∂ν = -a)
    (hderiv : Integrable (fun x : Set.Ioi (0 : ℝ) => (x : ℝ) * Real.exp (aStar * x)) ν) :
    (∀ b : ℝ, 0 ≤ b → ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 < x →
      c * Real.exp (-(aStar + b) * x) ≤
        ∫ ω, Real.exp (-a * (⨅ s ∈ {s : ℝ≥0 | 0 < s ∧ x < η s ω}, (s : ℝ≥0∞)).toReal -
          b * η (⨅ s ∈ {s : ℝ≥0 | 0 < s ∧ x < η s ω}, (s : ℝ≥0∞)).toNNReal ω) ∂P) ∧
    ∀ b : ℝ, -aStar < b → ∀ x : ℝ, 0 < x →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-a * (⨅ s ∈ {s : ℝ≥0 | 0 < s ∧ x < η s ω}, (s : ℝ≥0∞)).toReal -
          b * η (⨅ s ∈ {s : ℝ≥0 | 0 < s ∧ x < η s ω}, (s : ℝ≥0∞)).toNNReal ω)) ∂P ≤
        ENNReal.ofReal (Real.exp (-(aStar + b) * x)) := by
  constructor
  · intro b hb
    have ha' := tilt_parameter_pos hν haStar hext hval
    have := sigmaFinite_levyMeasure P η ν hη
    have : SigmaFinite (tiltedLevy ν aStar) := by unfold tiltedLevy; infer_instance
    obtain ⟨Ω', mΩ', Q, X, _, hX⟩ :=
      LISPowerLaw.Proofs.PoissonTime.exists_isSubordinatorLM
        (tiltedLevy_integrable_defect hη hext hval)
    obtain ⟨y, hy, htail⟩ :=
      exists_uniform_overshoot_cutoff aStar (Real.exp aStar / a) hderiv
    refine ⟨Real.exp (-(aStar+b) * y) / 2, by positivity, ?_⟩
    intro x hx
    change _ ≤ ∫ ω, passageWeight η a b x ω ∂P
    rw [passageWeight_change hη haStar hext hval hX hν ha hb hx]
    exact residual_lower hX (tiltedLevy_ne_zero hν aStar) (add_pos_of_pos_of_nonneg haStar hb)
      hx (zero_le_one.trans hy) _ (tilted_band_potential_le hη haStar hext hval hX ha') htail
  · intro b hb x hx
    exact passageWeight_upper hη hν ha haStar hext hval hb hx

end LISPowerLaw.Proofs.Lemma25

end
