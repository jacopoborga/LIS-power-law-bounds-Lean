module

public import LISPowerLaw.Frozen.D194_IsNonArithmeticLevyPair
public import LISPowerLaw.Proofs.Lemma25.PassageChange

/-!
First compare fixed-time laws with a translated driftless process by Laplace uniqueness.
Transfer the endpoint density and all exponentially discounted tests through this comparison.
The remaining arguments will need only these one-time identities and independent increments.
-/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Lemma25Exact

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
  LISPowerLaw.Proofs.Lemma25
open scoped unitInterval ENNReal NNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {η : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))} {d : ℝ≥0}
  {a b x k : ℝ}

def translated (X : ℝ≥0 → Ω → ℝ) (d t : ℝ≥0) (ω : Ω) :=
  (d : ℝ) * t + X t ω

def exponent (d : ℝ≥0) (ν : Measure (Set.Ioi (0 : ℝ))) (k : ℝ) :=
  (d : ℝ) * k + ∫ z, 1 - Real.exp (-k * (z : ℝ)) ∂ν

theorem eval_meas (h : IsSubordinatorWithDriftAndLevyMeasure η P d ν) (t : ℝ≥0) :
    AEMeasurable (η t) P := by
  refine (h.2.2.1.1 0 t).aemeasurable.congr ?_
  filter_upwards [h.2.1] with ω hw
  simp [hw.1]

theorem eval_nonneg (h : IsSubordinatorWithDriftAndLevyMeasure η P d ν) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, 0 ≤ η t ω := by
  filter_upwards [h.2.1] with ω hw
  rw [← hw.1]
  exact hw.2.1 bot_le

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {X : ℝ≥0 → Ω' → ℝ}

theorem translated_nonneg (hX : IsSubordinatorLM X Q ν) (d t : ℝ≥0) :
    ∀ᵐ ω ∂Q, 0 ≤ translated X d t ω := by
  filter_upwards [hX.2.1] with ω hw
  refine add_nonneg (by positivity) ?_
  rw [← hw.1]
  exact hw.2.1 bot_le

theorem translated_laplace (hX : IsSubordinatorLM X Q ν) (d t : ℝ≥0) (hk : 0 ≤ k) :
    Integrable (fun ω => Real.exp (-k * translated X d t ω)) Q ∧
    (∫ ω, Real.exp (-k * translated X d t ω) ∂Q) =
      Real.exp (-exponent d ν k * (t : ℝ)) := by
  have H := hX.2.2.2.2 t k hk
  simp only [translated, mul_add, Real.exp_add, integral_const_mul, H.2.2]
  refine ⟨H.1.const_mul _, ?_⟩
  rw [← Real.exp_add]
  unfold exponent
  congr 1
  ring

theorem translated_law (h : IsSubordinatorWithDriftAndLevyMeasure η P d ν)
    (hX : IsSubordinatorLM X Q ν) (t : ℝ≥0) :
    IdentDistrib (η t) (translated X d t) P Q := by
  have hp := eval_meas h t
  have hq : AEMeasurable (translated X d t) Q :=
    aemeasurable_const.add (subordinator_time_aemeasurable Q X ν hX t)
  have := h.1
  have := hX.1
  have : IsProbabilityMeasure (P.map (η t)) :=
    (Measure.isProbabilityMeasure_map_iff hp).mpr inferInstance
  have : IsProbabilityMeasure (Q.map (translated X d t)) :=
    (Measure.isProbabilityMeasure_map_iff hq).mpr inferInstance
  refine ⟨hp, hq, measure_eq_of_laplace_eq ?_ ?_ ?_⟩
  · rw [Measure.map_apply_of_aemeasurable hp (show MeasurableSet {x : ℝ | x < 0} from measurableSet_Iio)]
    exact measure_eq_zero_iff_ae_notMem.mpr ((eval_nonneg h t).mono fun _ hw => not_lt.mpr hw)
  · rw [Measure.map_apply_of_aemeasurable hq (show MeasurableSet {x : ℝ | x < 0} from measurableSet_Iio)]
    exact measure_eq_zero_iff_ae_notMem.mpr
      ((translated_nonneg hX d t).mono fun _ hw => not_lt.mpr hw)
  · intro q hq'
    have hm : Measurable (fun x : ℝ => Real.exp (-q * x)) := by fun_prop
    rw [integral_map hp hm.aestronglyMeasurable, integral_map hq hm.aestronglyMeasurable,
      (h.2.2.2 t q hq').2.2, (translated_laplace hX d t hq').2]
    unfold exponent
    congr 1
    ring

def discount (a b : ℝ) (t : ℝ≥0) (z : ℝ) := Real.exp (-a * (t : ℝ) - b * z)

theorem measurable_discount (a b : ℝ) (t : ℝ≥0) : Measurable (discount a b t) := by
  unfold discount
  fun_prop

variable {Ω'' : Type*} [MeasurableSpace Ω''] {R : Measure Ω''} {Y : ℝ≥0 → Ω'' → ℝ}
  {u : ℝ} (h : IsSubordinatorWithDriftAndLevyMeasure η P d ν)
  (hX : IsSubordinatorLM X Q ν) (hu : 0 < u)
  (he : Integrable (fun z : Set.Ioi (0 : ℝ) => Real.exp (u * z) - 1) ν)
  (hv : (d : ℝ) * (-u) + (∫ z, 1 - Real.exp (u * (z : ℝ)) ∂ν) = -a)
  (hY : IsSubordinatorLM Y R (tiltedLevy ν u))

include h hX hu he hv in
theorem density_moment (t : ℝ≥0) :
    Integrable (fun ω => discount a (-u) t (η t ω)) P ∧
    (∫ ω, discount a (-u) t (η t ω) ∂P) = 1 := by
  have hval : (∫ z, 1 - Real.exp (u * (z : ℝ)) ∂ν) = -(a - d * u) := by linarith
  have hd := (translated_law h hX t).comp (measurable_discount a (-u) t)
  have H := tilt_density_integrable_mean_one Q X ν hX hu he hval t
  have hf : discount a (-u) t ∘ translated X d t =
      fun ω => Real.exp (u * X t ω - (t : ℝ) * (a - d * u)) := by
    funext ω
    simp only [Function.comp_apply, discount, translated]
    congr 1
    ring
  rw [hf] at hd
  exact ⟨hd.integrable_iff.mpr H.1, hd.integral_eq.trans H.2⟩

include h hX hu he hv hY in
theorem tilt_test (t : ℝ≥0) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ ω, discount a (-u) t (η t ω) * f (η t ω) ∂P) =
      ∫ ω, f (translated Y d t ω) ∂R := by
  have hval : (∫ z, 1 - Real.exp (u * (z : ℝ)) ∂ν) = -(a - d * u) := by linarith
  have hd := (translated_law h hX t).comp ((measurable_discount a (-u) t).mul hf)
  let g (z : ℝ) := f (d * (t : ℝ) + z)
  have hg : Measurable g := hf.comp (measurable_const.add measurable_id)
  have hl := tilted_state_law hX hu he hval hY t t le_rfl
  have hac : finiteTiltMeasure Q X (a - d * u) u t ≪ Q := withDensity_absolutelyContinuous _ _
  have heq := congrArg (fun m : Measure ℝ => ∫ z, g z ∂m) hl
  rw [integral_map ((subordinator_time_aemeasurable Q X ν hX t).mono_ac hac)
      hg.aestronglyMeasurable,
    integral_map (subordinator_time_aemeasurable R Y _ hY t) hg.aestronglyMeasurable,
    finite_tilt_integral_eq_weighted_integral Q X ν hX hu he hval] at heq
  refine hd.integral_eq.trans (Eq.trans ?_ heq)
  apply integral_congr_ae
  filter_upwards with ω
  simp only [Function.comp_apply, Pi.mul_apply, discount, translated, g]
  congr 2
  ring

end

end LISPowerLaw.Proofs.Paper.Lemma25Exact

end

