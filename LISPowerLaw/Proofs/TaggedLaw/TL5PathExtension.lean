module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-! TL5 proof plan: first extend raw paths measurably by sampling their values on the compact
continuous-map subspace; then prove the inverse-clock transform measurable by reducing its
height infimum to rational levels and applying measurability of the clock integral. -/

/-- The countable modulus criterion for uniform continuity on a countable dense set. -/
private def hasCountableModulus {D : Type*} [PseudoMetricSpace D] (g : D → ℝ) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ a b : D,
    dist a b < (1 : ℝ) / (m + 1) → dist (g a) (g b) < (1 : ℝ) / (n + 1)

/-- Uniform continuity of a function on a countable space is a measurable condition in the
product σ-algebra, by the countable modulus criterion. -/
private theorem measurableSet_hasCountableModulus {D : Type*} [PseudoMetricSpace D]
    [Countable D] : MeasurableSet {g : D → ℝ | hasCountableModulus g} := by
  classical
  change MeasurableSet {g : D → ℝ | ∀ n : ℕ, ∃ m : ℕ, ∀ a b : D,
    dist a b < (1 : ℝ) / (m + 1) → dist (g a) (g b) < (1 : ℝ) / (n + 1)}
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro n
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro m
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro a
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro b
  by_cases hab : dist a b < (1 : ℝ) / (m + 1)
  · simp only [hab, true_imp_iff]
    exact measurableSet_lt
      ((measurable_pi_apply a).dist (measurable_pi_apply b)) measurable_const
  · have heq : {g : D → ℝ | dist a b < (1 : ℝ) / (m + 1) →
        dist (g a) (g b) < (1 : ℝ) / (n + 1)} = Set.univ := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact fun h => (hab h).elim
    rw [heq]
    exact MeasurableSet.univ

/-- A continuous extension of raw values on a countable dense subset, obtained by limits along
the dense inclusion. The countable modulus test makes the choice of the zero fallback measurable. -/
theorem exists_measurable_continuous_path_extension :
    ∃ G : (I → ℝ) → C(I, ℝ), Measurable G ∧
      ∀ f : C(I, ℝ), G (⇑f) = f := by
  classical
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense I
  have hDsubcount : Countable D := hDcount.to_subtype
  let i : D → I := Subtype.val
  let di : IsDenseInducing i := hDdense.isDenseInducing_val
  let restriction : (I → ℝ) → D → ℝ := fun f d => f (i d)
  have hrestriction : Measurable restriction := by
    apply Measurable.of_eval
    intro d
    exact measurable_pi_apply (i d)
  let good : Set (I → ℝ) := {f | hasCountableModulus (restriction f)}
  have hgood : MeasurableSet good := by
    change MeasurableSet (restriction ⁻¹' {g : D → ℝ | hasCountableModulus g})
    exact (@measurableSet_hasCountableModulus D _ hDsubcount).preimage hrestriction
  let rawExtension : (I → ℝ) → I → ℝ := fun f => di.extend (restriction f)
  have hrawExtensionEval (x : I) : Measurable fun f : I → ℝ => rawExtension f x := by
    dsimp [rawExtension]
    have hsm : ∀ d : D, StronglyMeasurable (fun f : I → ℝ => f (i d)) := by
      intro d
      exact (measurable_pi_apply (i d)).stronglyMeasurable
    exact (StronglyMeasurable.limUnder (l := Filter.comap i (𝓝 x)) hsm).measurable
  have hgood_iff (f : I → ℝ) : f ∈ good ↔ UniformContinuous (restriction f) := by
    constructor
    · intro h
      rw [Metric.uniformContinuous_iff]
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨m, hm⟩ := h n
      refine ⟨(1 : ℝ) / (m + 1), by positivity, ?_⟩
      intro a b hab
      exact lt_trans (hm a b hab) hn
    · intro h
      rw [Metric.uniformContinuous_iff] at h
      intro n
      obtain ⟨δ, hδ, hδmap⟩ := h ((1 : ℝ) / (n + 1)) (by positivity)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      refine ⟨m, fun a b hab => ?_⟩
      exact hδmap (lt_trans hab hm)
  have hcontExtension (f : I → ℝ) (hf : f ∈ good) : Continuous (rawExtension f) := by
    apply di.continuous_extend
    intro x
    have hbase : Cauchy (Filter.comap i (𝓝 x)) := by
      apply Metric.cauchy_iff.mpr
      refine ⟨di.comap_nhds_neBot x, ?_⟩
      intro ε hε
      refine ⟨i ⁻¹' Metric.ball x (ε / 3), ?_, ?_⟩
      · exact ⟨Metric.ball x (ε / 3), Metric.ball_mem_nhds x (by linarith), subset_rfl⟩
      · intro a ha b hb
        have ha' : dist (i a) x < ε / 3 := Metric.mem_ball.mp ha
        have hb' : dist x (i b) < ε / 3 := by
          change i b ∈ Metric.ball x (ε / 3) at hb
          simpa only [dist_comm] using Metric.mem_ball.mp hb
        have htri := dist_triangle (i a) x (i b)
        have hsubtype : dist a b = dist (i a) (i b) := rfl
        rw [hsubtype]
        linarith
    have hmap : Cauchy (Filter.map (restriction f) (Filter.comap i (𝓝 x))) :=
      hbase.map (hgood_iff f |>.mp hf)
    obtain ⟨c, hc⟩ := CompleteSpace.complete hmap
    exact ⟨c, tendsto_map'_iff.mp hc⟩
  let G : (I → ℝ) → C(I, ℝ) := fun f =>
    ⟨if hf : f ∈ good then rawExtension f else 0,
      by
        split_ifs with hf
        · exact hcontExtension f hf
        · exact continuous_const⟩
  have hG : Measurable G := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    dsimp [G]
    have hm : Measurable (fun a : I → ℝ => if a ∈ good then rawExtension a x else 0) :=
      Measurable.ite hgood (hrawExtensionEval x)
        (measurable_const : Measurable fun _ : I → ℝ => (0 : ℝ))
    convert hm using 1
    funext a
    by_cases ha : a ∈ good <;> simp [ha]
  refine ⟨G, hG, ?_⟩
  intro f
  have hfu : UniformContinuous (restriction (⇑f)) :=
    (CompactSpace.uniformContinuous_of_continuous f.continuous).comp uniformContinuous_subtypeVal
  have hfGood : (⇑f) ∈ good := hgood_iff (⇑f) |>.mpr hfu
  have hext : rawExtension (⇑f) = ⇑f := by
    dsimp [rawExtension]
    apply di.extend_unique
    · intro d
      rfl
    · exact f.continuous
  apply ContinuousMap.ext
  intro x
  change (if hf : (⇑f) ∈ good then rawExtension (⇑f) else 0) x = f x
  rw [dite_eq_left hfGood]
  exact congrFun hext x

end LISPowerLaw.Proofs.TaggedLaw

end
