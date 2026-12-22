module

public import Mathlib

@[expose] public section

open MeasureTheory TopologicalSpace Topology
open scoped unitInterval NNReal ENNReal

namespace LISPowerLaw.Setup

private lemma measurable_integral_pm {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] (f : C(X, ℝ)) :
    Measurable fun μ : ProbabilityMeasure X => ∫ x, f x ∂(μ : Measure X) := by
  have hf : Measurable f := f.continuous.measurable
  have h1 : Measurable fun μ : ProbabilityMeasure X =>
      ∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X) :=
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf)).comp measurable_subtypeVal
  have h2 : Measurable fun μ : ProbabilityMeasure X =>
      ∫⁻ x, ENNReal.ofReal (-f x) ∂(μ : Measure X) :=
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf.neg)).comp
      measurable_subtypeVal
  have : (fun μ : ProbabilityMeasure X => ∫ x, f x ∂(μ : Measure X)) = fun μ : ProbabilityMeasure X =>
      (∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X)).toReal -
        (∫⁻ x, ENNReal.ofReal (-f x) ∂(μ : Measure X)).toReal := by
    funext μ
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
  rw [this]
  exact h1.ennreal_toReal.sub h2.ennreal_toReal

private noncomputable def Phi (f : ℕ → C(I × I, ℝ)) (μ : ProbabilityMeasure (I × I)) : ℕ → ℝ :=
  fun n => ∫ x, f n x ∂(μ : Measure (I × I))

private lemma Phi_continuous (f : ℕ → C(I × I, ℝ)) : Continuous (Phi f) := by
  refine continuous_pi fun n => ?_
  exact ProbabilityMeasure.continuous_integral_of_compactSpace (f n)

private lemma dist_integral_le (μ : ProbabilityMeasure (I × I)) (h k : C(I × I, ℝ)) :
    |∫ x, h x ∂(μ : Measure (I × I)) - ∫ x, k x ∂(μ : Measure (I × I))| ≤ ‖h - k‖ := by
  have hi : ∀ q : C(I × I, ℝ), Integrable (fun x => q x) (μ : Measure (I × I)) := fun q =>
    q.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace q)
  rw [← integral_sub (hi h) (hi k)]
  have := norm_integral_le_of_norm_le_const (μ := (μ : Measure (I × I)))
    (f := fun x => h x - k x) (C := ‖h - k‖) (Filter.Eventually.of_forall fun x => by
      simpa using (h - k).norm_coe_le_norm x)
  simpa using this

private lemma Phi_injective {f : ℕ → C(I × I, ℝ)} (hd : DenseRange f) :
    Function.Injective (Phi f) := by
  intro μ ν hμν
  have hn : ∀ n, ∫ x, f n x ∂(μ : Measure (I × I)) = ∫ x, f n x ∂(ν : Measure (I × I)) :=
    fun n => congrFun hμν n
  have hh : ∀ h : C(I × I, ℝ),
      ∫ x, h x ∂(μ : Measure (I × I)) = ∫ x, h x ∂(ν : Measure (I × I)) := by
    intro h
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨n, hn'⟩ : ∃ n, dist h (f n) < ε / 2 := by
      have := hd.exists_dist_lt h (half_pos hε)
      exact this
    have h1 := dist_integral_le μ h (f n)
    have h2 := dist_integral_le ν h (f n)
    rw [dist_eq_norm] at hn'
    rw [Real.dist_eq]
    have : ∫ x, h x ∂(μ : Measure (I × I)) - ∫ x, h x ∂(ν : Measure (I × I)) =
        (∫ x, h x ∂(μ : Measure (I × I)) - ∫ x, f n x ∂(μ : Measure (I × I))) -
          (∫ x, h x ∂(ν : Measure (I × I)) - ∫ x, f n x ∂(ν : Measure (I × I))) := by
      rw [hn n]; ring
    rw [this]
    calc _ ≤ |∫ x, h x ∂(μ : Measure (I × I)) - ∫ x, f n x ∂(μ : Measure (I × I))| +
          |∫ x, h x ∂(ν : Measure (I × I)) - ∫ x, f n x ∂(ν : Measure (I × I))| := abs_sub _ _
      _ ≤ ε := by linarith
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro q
  have := hh ⟨q, q.continuous⟩
  simpa using this

theorem gate_measurable_borel_probabilityMeasure {Z : Type*} [MeasurableSpace Z]
    {g : Z → ProbabilityMeasure (I × I)} (hg : Measurable g) :
    Measurable[_, borel (ProbabilityMeasure (I × I))] g := by
  let f : ℕ → C(I × I, ℝ) := denseSeq _
  have hΦ : IsClosedEmbedding (Phi f) :=
    (Phi_continuous f).isClosedEmbedding (Phi_injective (denseRange_denseSeq _))
  have hb : borel (ProbabilityMeasure (I × I)) = (borel (ℕ → ℝ)).comap (Phi f) := by
    rw [← borel_comap, ← hΦ.isInducing.eq_induced]
  rw [hb]
  refine Measurable.of_comap_le ?_
  rw [MeasurableSpace.comap_comp]
  have hm : Measurable (Phi f ∘ g) := by
    refine measurable_pi_iff.mpr fun n => ?_
    exact (measurable_integral_pm (f n)).comp hg
  have := hm.comap_le
  rwa [BorelSpace.measurable_eq (α := ℕ → ℝ)] at this


end LISPowerLaw.Setup

end
