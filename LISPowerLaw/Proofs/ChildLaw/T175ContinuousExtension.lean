module

public import Mathlib

@[expose] public section

namespace LISPowerLaw.Proofs.ChildLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

set_option linter.style.haveILetI false

noncomputable def denseUnitInterval : Set I :=
  Classical.choose (TopologicalSpace.exists_countable_dense I)

theorem denseUnitInterval_countable : denseUnitInterval.Countable :=
  (Classical.choose_spec (TopologicalSpace.exists_countable_dense I)).1

theorem denseUnitInterval_dense : Dense denseUnitInterval :=
  (Classical.choose_spec (TopologicalSpace.exists_countable_dense I)).2

def IsUniformlyContinuousOnDenseUnitInterval (f : I → ℝ) : Prop :=
  UniformContinuous fun x : denseUnitInterval => f x

theorem measurableSet_uniformlyContinuousOnDenseUnitInterval {Ω : Type*}
    [MeasurableSpace Ω] (f : Ω → I → ℝ) (hf : ∀ x : I, Measurable fun ω => f ω x) :
    MeasurableSet {ω | IsUniformlyContinuousOnDenseUnitInterval (f ω)} := by
  classical
  let Qpos := Set.Ioi (0 : ℚ)
  letI : Countable denseUnitInterval := denseUnitInterval_countable.to_subtype
  letI : Countable Qpos := inferInstance
  let good (ε δ : Qpos) : Set Ω :=
    {ω | ∀ x y : denseUnitInterval,
      dist (x : I) (y : I) < ((δ : ℚ) : ℝ) →
        dist (f ω x) (f ω y) < ((ε : ℚ) : ℝ)}
  have hgood (ε δ : Qpos) : MeasurableSet (good ε δ) := by
    have hxy (x y : denseUnitInterval) : MeasurableSet
        {ω | dist (f ω x) (f ω y) < ((ε : ℚ) : ℝ) ∨
          ((δ : ℚ) : ℝ) ≤ dist (x : I) (y : I)} := by
      have hdist : Measurable fun ω => dist (f ω x) (f ω y) :=
        (continuous_dist.measurable.comp ((hf x).prodMk (hf y)))
      have hfirst : MeasurableSet {ω | dist (f ω x) (f ω y) < ((ε : ℚ) : ℝ)} :=
        measurableSet_lt hdist measurable_const
      by_cases hδ : ((δ : ℚ) : ℝ) ≤ dist (x : I) (y : I)
      · simp [hδ]
      · simpa [hδ] using hfirst
    have hset : good ε δ =
        ⋂ x : denseUnitInterval, ⋂ y : denseUnitInterval,
          {ω | dist (f ω x) (f ω y) < (ε : ℚ) ∨
            (δ : ℚ) ≤ dist (x : I) (y : I)} := by
      ext ω
      simp only [good, Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h x y
        by_cases hxy : dist (x : I) (y : I) < (δ : ℚ)
        · exact Or.inl (h x y hxy)
        · exact Or.inr (le_of_not_gt hxy)
      · intro h x y hxy
        rcases h x y with he | hδ
        · exact he
        · exact (not_lt_of_ge hδ hxy).elim
    rw [hset]
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y => hxy x y
  have hcrit (g : I → ℝ) :
      UniformContinuous (fun x : denseUnitInterval => g x) ↔
        ∀ ε : Qpos, ∃ δ : Qpos, ∀ x y : denseUnitInterval,
          dist (x : I) (y : I) < (δ : ℚ) → dist (g x) (g y) < (ε : ℚ) := by
    rw [Metric.uniformContinuous_iff]
    constructor
    · intro h ε
      obtain ⟨δ, hδ, hcontrol⟩ := h ((ε : ℚ) : ℝ) (by exact_mod_cast ε.property)
      obtain ⟨q, hq0, hqδ⟩ := exists_rat_btwn hδ
      have hq0Q : (0 : ℚ) < q := by exact_mod_cast hq0
      refine ⟨⟨q, hq0Q⟩, ?_⟩
      intro x y hxy
      exact hcontrol (lt_trans (by exact_mod_cast hxy) (by exact_mod_cast hqδ))
    · intro h ε hε
      obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
      have hq0Q : (0 : ℚ) < q := by exact_mod_cast hq0
      obtain ⟨δ, hδ⟩ := h ⟨q, hq0Q⟩
      refine ⟨((δ : ℚ) : ℝ), by exact_mod_cast δ.property, ?_⟩
      intro x y hxy
      exact lt_trans (hδ x y (by exact_mod_cast hxy)) (by exact_mod_cast hqε)
  have hset : {ω | IsUniformlyContinuousOnDenseUnitInterval (f ω)} =
      ⋂ ε : Qpos, ⋃ δ : Qpos, good ε δ := by
    ext ω
    simp only [IsUniformlyContinuousOnDenseUnitInterval, good, Set.mem_ofPred_eq,
      Set.mem_iInter, Set.mem_iUnion]
    exact hcrit (f ω)
  rw [hset]
  exact MeasurableSet.iInter fun ε => MeasurableSet.iUnion (hgood ε)

/-- Extend a raw path continuously from a fixed countable dense set when its restriction is
uniformly continuous, and use the zero path otherwise. -/
noncomputable def measurableContinuousPathExtension (f : I → ℝ) : C(I, ℝ) := by
  classical
  let D := denseUnitInterval
  if h : UniformContinuous (fun x : D => f x) then
    exact ⟨Dense.extend denseUnitInterval_dense (fun x : D => f x),
      (denseUnitInterval_dense.uniformContinuous_extend h).continuous⟩
  else
    exact 0

theorem measurable_measurableContinuousPathExtension {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → I → ℝ) (hf : ∀ x : I, Measurable fun ω => f ω x) :
    Measurable fun ω => measurableContinuousPathExtension (f ω) := by
  classical
  have hset := measurableSet_uniformlyContinuousOnDenseUnitInterval f hf
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  let l : Filter denseUnitInterval := comap (Subtype.val : denseUnitInterval → I) (𝓝 t)
  letI : Countable denseUnitInterval := denseUnitInterval_countable.to_subtype
  have hlim : StronglyMeasurable fun ω => limUnder l (fun x : denseUnitInterval => f ω x) := by
    apply StronglyMeasurable.limUnder
    intro x
    exact (hf x).stronglyMeasurable
  have hext : (fun ω => (measurableContinuousPathExtension (f ω)) t) =
      fun ω => if h : UniformContinuous (fun x : denseUnitInterval => f ω x) then
        limUnder l (fun x : denseUnitInterval => f ω x) else 0 := by
    funext ω
    by_cases h : IsUniformlyContinuousOnDenseUnitInterval (f ω)
    · have h' : UniformContinuous fun x : denseUnitInterval => f ω x := h
      simp only [measurableContinuousPathExtension, h']
      change Dense.extend denseUnitInterval_dense (fun x : denseUnitInterval => f ω x) t =
        limUnder l (fun x : denseUnitInterval => f ω x)
      rfl
    · have h' : ¬ UniformContinuous (fun x : denseUnitInterval => f ω x) := h
      simp only [measurableContinuousPathExtension, h']
      rfl
  rw [hext]
  exact Measurable.ite hset hlim.measurable stronglyMeasurable_const.measurable

theorem measurableContinuousPathExtension_eq {f : I → ℝ} (hf : Continuous f) :
    (measurableContinuousPathExtension f : I → ℝ) = f := by
  classical
  have huc : UniformContinuous fun x : denseUnitInterval => f x :=
    (CompactSpace.uniformContinuous_of_continuous hf).comp uniformContinuous_subtypeVal
  have hext : Dense.extend denseUnitInterval_dense (fun x : denseUnitInterval => f x) = f :=
    Dense.extend_unique denseUnitInterval_dense (fun _ => rfl) hf
  simp [measurableContinuousPathExtension, huc, hext]
end LISPowerLaw.Proofs.ChildLaw

end
