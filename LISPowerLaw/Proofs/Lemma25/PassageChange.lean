module

public import LISPowerLaw.Proofs.Lemma25.GridLimit
public import LISPowerLaw.Proofs.Lemma25.TiltModel

@[expose] public section

namespace LISPowerLaw.Proofs.Lemma25
open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {η : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))}
  {Q : Measure Ω'} {X : ℝ≥0 → Ω' → ℝ} {a aStar : ℝ}
  (hη : IsSubordinatorLM η P ν) (haStar : 0 < aStar)
  (hext : Integrable (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
  (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a)
  (hX : IsSubordinatorLM X Q (tiltedLevy ν aStar))

include hη haStar hext hval hX in
theorem tilted_crossing_integral (s t : ℝ≥0) (hst : s ≤ t) (x b : ℝ) :
    (∫ ω, (if η s ω ≤ x ∧ x < η t ω then Real.exp (-a * (t : ℝ) - b * η t ω)
      else 0) ∂P) =
    ∫ ω, (if X s ω ≤ x ∧ x < X t ω then Real.exp (-(aStar+b) * X t ω)
      else 0) ∂Q := by
  let f (p : ℝ × ℝ) := if p.1 ≤ x ∧ x < p.1 + p.2 then
    Real.exp (-(aStar+b) * (p.1 + p.2)) else 0
  have hm : Measurable f := by
    apply Measurable.ite ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))) <;> fun_prop
  have hl := tilted_increment_pair_law hη haStar hext hval hX s (t-s)
  rw [add_tsub_cancel_of_le hst] at hl
  have hac : finiteTiltMeasure P η a aStar t ≪ P := withDensity_absolutelyContinuous _ _
  have hP : AEMeasurable (fun ω => (η s ω, η t ω - η s ω)) (finiteTiltMeasure P η a aStar t) := ((subordinator_time_aemeasurable P η ν hη s).prodMk
    ((subordinator_time_aemeasurable P η ν hη t).sub
      (subordinator_time_aemeasurable P η ν hη s))).mono_ac hac
  have hQ : AEMeasurable (fun ω => (X s ω, X t ω - X s ω)) Q := (subordinator_time_aemeasurable Q X _ hX s).prodMk
    ((subordinator_time_aemeasurable Q X _ hX t).sub
      (subordinator_time_aemeasurable Q X _ hX s))
  have h := congrArg (fun μ : Measure (ℝ × ℝ) => ∫ p, f p ∂μ) hl
  rw [integral_map hP hm.aestronglyMeasurable, integral_map hQ hm.aestronglyMeasurable] at h
  rw [← (finite_tilt_two_time_firstPassage_change_measure P η ν hη haStar hext hval
    s t t hst le_rfl x b).2]
  simpa only [f, add_sub_cancel] using h

include hη haStar hext hval hX in
/-- Change of measure at first passage, by summing over a grid of increasing
horizon and then taking bounded limits under both probabilities. -/
theorem passageWeight_change (hν : ν ≠ 0) (ha : 0 ≤ a) {b x : ℝ}
    (hb : 0 ≤ b) (hx : 0 < x) :
    (∫ ω, passageWeight η a b x ω ∂P) = ∫ ω, passageWeight X 0 (aStar+b) x ω ∂Q := by
  have hc := add_nonneg haStar.le hb
  have hp := crossingSum_integral_tendsto hη hν ha hb hx
  have hq := crossingSum_integral_tendsto hX (tiltedLevy_ne_zero hν aStar) le_rfl hc hx
  refine tendsto_nhds_unique hp (hq.congr' (Eventually.of_forall fun n => ?_))
  simp only [crossingSum]
  rw [integral_finsetSum _ (fun i _ => crossingTerm_integrable hX le_rfl hc x n i),
    integral_finsetSum _ (fun i _ => crossingTerm_integrable hη ha hb x n i)]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [crossingTerm, neg_zero, zero_mul, zero_sub, neg_mul] using
    (tilted_crossing_integral hη haStar hext hval hX _ _
      (passageGrid_mono n (Nat.le_succ i)) x b).symm

end LISPowerLaw.Proofs.Lemma25

end
