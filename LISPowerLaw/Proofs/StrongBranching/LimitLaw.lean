module

public import LISPowerLaw.Proofs.StrongBranching.MeasurableExtension

/-! Passing a common law on exhausting events to a limit, and stabilizing countably
many events whose limiting witnesses persist. -/

@[expose] public section

namespace LISPowerLaw.Proofs.StrongBranching

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped unitInterval ENNReal NNReal BoundedContinuousFunction

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Convergence of integrals restricted to events which eventually hold almost surely. -/
theorem tendsto_restricted_tests {B : ℕ → Set Ω}
    (hB : ∀ n, NullMeasurableSet (B n) μ)
    (hcover : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ B n)
    {F : ℕ → Ω → ℝ≥0∞} {f : Ω → ℝ≥0∞} {c : ℝ≥0}
    (hm : ∀ n, AEMeasurable (F n) μ) (hb : ∀ n x, F n x ≤ c)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫⁻ x in B n, F n x ∂μ) atTop (𝓝 (∫⁻ x, f x ∂μ)) := by
  let G := fun n => (B n).indicator (F n)
  have hG (n) : AEMeasurable (G n) μ := (hm n).indicator₀ (hB n)
  have hbound (n) : ∀ᵐ x ∂μ, G n x ≤ (c : ℝ≥0∞) :=
    .of_forall fun x => by
      by_cases hx : x ∈ B n
      · simpa only [G, indicator_of_mem hx] using hb n x
      · simp [G, hx]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (f x)) := by
    filter_upwards [hcover, hl] with x hx hfx
    exact hfx.congr' (hx.mono fun n hn => (indicator_of_mem hn _).symm)
  have h := tendsto_lintegral_of_dominated_convergence' (fun _ => (c : ℝ≥0∞)) hG hbound
    (by rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) hlim
  exact h.congr fun n => lintegral_indicator₀ (hB n) _

theorem tendsto_exhausting_mass {B : ℕ → Set Ω}
    (hB : ∀ n, NullMeasurableSet (B n) μ)
    (hcover : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ B n) :
    Tendsto (fun n => μ (B n)) atTop (𝓝 (μ univ)) := by
  simpa using tendsto_restricted_tests hB hcover (F := fun _ _ => 1) (f := fun _ => 1)
    (c := 1) (fun _ => aemeasurable_const) (by simp) (.of_forall fun _ => tendsto_const_nhds)

/-- A common law on the approximating events determines the law of any almost surely
convergent observable, first by continuous tests and then by measure uniqueness. -/
theorem lintegral_limit_law {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hμ : μ univ ≠ 0) {B : ℕ → Set Ω}
    (hB : ∀ n, NullMeasurableSet (B n) μ)
    (hcover : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ B n)
    {Y : ℕ → Ω → E} {y : Ω → E} (hm : ∀ n, AEMeasurable (Y n) μ)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => Y n x) atTop (𝓝 (y x)))
    (ν : Measure E)
    (hlaw : ∀ n (g : E → ℝ≥0∞), Measurable g →
      ∫⁻ x in B n, g (Y n x) ∂μ = μ (B n) * ∫⁻ z, g z ∂ν)
    (g : E → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g (y x) ∂μ = μ univ * ∫⁻ z, g z ∂ν := by
  have hy := aemeasurable_of_tendsto_metrizable_ae' hm hl
  rw [← lintegral_map' hg.aemeasurable hy, ← smul_eq_mul, ← lintegral_smul_measure]
  apply lintegral_eq_of_boundedContinuous_tests
  intro f
  let F := fun z => (f z : ℝ≥0∞)
  have hc : Continuous F := ENNReal.continuous_coe.comp f.continuous
  have hb (z) : F z ≤ (nnDist f 0 : ℝ≥0∞) := by
    exact ENNReal.coe_le_coe.mpr (by
      rw [← NNReal.coe_le_coe, coe_nnDist]
      simpa [NNReal.dist_eq] using
        (BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := 0) z))
  have ht := tendsto_restricted_tests hB hcover (F := fun n x => F (Y n x))
    (f := fun x => F (y x)) (fun n => hc.measurable.comp_aemeasurable (hm n))
    (fun _ _ => hb _) (hl.mono fun _ hx => (hc.tendsto _).comp hx)
  rw [lintegral_map' hc.measurable.aemeasurable hy, lintegral_smul_measure]
  exact tendsto_nhds_unique (ht.congr fun n => hlaw n F hc.measurable)
    (ENNReal.Tendsto.mul_const (tendsto_exhausting_mass hB hcover) (Or.inl hμ))

/-- If membership persists and the masses converge, spurious memberships vanish in measure. -/
theorem tendsto_spurious_mass {D : ℕ → Set Ω} {S : Set Ω}
    (hD : ∀ n, NullMeasurableSet (D n) μ) (hS : NullMeasurableSet S μ)
    (hp : ∀ᵐ x ∂μ, x ∈ S → ∀ᶠ n in atTop, x ∈ D n)
    (hm : Tendsto (fun n => μ (D n)) atTop (𝓝 (μ S))) :
    Tendsto (fun n => μ (D n \ S)) atTop (𝓝 0) := by
  have hi (n) := (hD n).inter hS
  have hc : ∀ᵐ x ∂μ.restrict S, ∀ᶠ n in atTop, x ∈ D n := by
    filter_upwards [ae_restrict_of_ae hp, ae_restrict_mem₀ hS] with x hx hs
    exact hx hs
  have ht : Tendsto (fun n => μ (D n ∩ S)) atTop (𝓝 (μ S)) := by
    simpa only [Measure.restrict_apply₀' hS, univ_inter] using
      tendsto_exhausting_mass (fun n => (hD n).mono Measure.restrict_le_self) hc
  have hsub := ENNReal.Tendsto.sub hm ht (Or.inl (measure_ne_top _ _))
  rw [tsub_self] at hsub
  refine hsub.congr fun n => ?_
  rw [← measure_sdiff inter_subset_left (hi n) (measure_ne_top _ _)]
  congr 1
  exact Set.sdiff_self_inter

/-- In the common-law limit, a measurable property which persists when true can only
hold spuriously on a set of vanishing mass. No continuity of the property is required. -/
theorem tendsto_spurious_preimage {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hμ : μ univ ≠ 0) {B : ℕ → Set Ω}
    (hB : ∀ n, NullMeasurableSet (B n) μ)
    (hcover : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ B n)
    {Y : ℕ → Ω → E} {y : Ω → E} (hm : ∀ n, AEMeasurable (Y n) μ)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => Y n x) atTop (𝓝 (y x)))
    (ν : Measure E)
    (hlaw : ∀ n (g : E → ℝ≥0∞), Measurable g →
      ∫⁻ x in B n, g (Y n x) ∂μ = μ (B n) * ∫⁻ z, g z ∂ν)
    {S : Set E} (hS : MeasurableSet S)
    (hp : ∀ᵐ x ∂μ, y x ∈ S → ∀ᶠ n in atTop, Y n x ∈ S) :
    Tendsto (fun n => μ ((B n ∩ Y n ⁻¹' S) \ y ⁻¹' S)) atTop (𝓝 0) := by
  have hy := aemeasurable_of_tendsto_metrizable_ae' hm hl
  refine tendsto_spurious_mass (fun n => (hB n).inter ((hm n).nullMeasurableSet_preimage hS))
    (hy.nullMeasurableSet_preimage hS) ?_ ?_
  · filter_upwards [hp, hcover] with x hx hc hs
    exact hc.and (hx hs)
  let g := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hS
  have hval (f : Ω → E) (hf : AEMeasurable f μ) (T : Set Ω) (hT : NullMeasurableSet T μ) :
      ∫⁻ x in T, g (f x) ∂μ = μ (T ∩ f ⁻¹' S) := by
    rw [show (fun x => g (f x)) = (f ⁻¹' S).indicator (1 : Ω → ℝ≥0∞) from
      funext fun _ => (Set.indicator_comp_right f (g := fun _ => (1 : ℝ≥0∞))).symm, lintegral_indicator_one₀
        ((hf.restrict).nullMeasurableSet_preimage hS), Measure.restrict_apply₀' hT, inter_comm]
  have hgoal := lintegral_limit_law hμ hB hcover hm hl ν hlaw g hg
  have htot := hval y hy univ nullMeasurableSet_univ
  rw [Measure.restrict_univ, univ_inter] at htot
  rw [← htot, hgoal]
  exact (ENNReal.Tendsto.mul_const (tendsto_exhausting_mass hB hcover)
    (b := ∫⁻ z, g z ∂ν) (Or.inl hμ)).congr fun n =>
      (hlaw n g hg).symm.trans (hval _ (hm n) _ (hB n))

omit [IsFiniteMeasure μ] in
/-- Choose a single subsequence along which all countably many error events eventually
disappear. -/
theorem exists_subseq_ae_avoid {ι : Type*} [Countable ι] (D : ι → ℕ → Set Ω)
    (hD : ∀ i, Tendsto (fun n => μ (D i n)) atTop (𝓝 0)) :
    ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧
      ∀ᵐ x ∂μ, ∀ i, ∀ᶠ n in atTop, x ∉ D i (u n) := by
  classical
  let := Encodable.ofCountable ι
  let r : ℝ≥0∞ := 2⁻¹
  have hr : 0 < r := by norm_num [r]
  have hex (n : ℕ) : ∃ m : ℕ, n ≤ m ∧ ∀ i : ι, Encodable.encode i ≤ n →
      μ (D i m) ≤ r ^ n := by
    have hf : {i : ι | Encodable.encode i ≤ n}.Finite :=
      (finite_Iic n).preimage (Encodable.encode_injective.injOn)
    have hev : ∀ᶠ m in atTop, ∀ i : ι, Encodable.encode i ≤ n → μ (D i m) ≤ r ^ n :=
      hf.eventually_all.mpr
        fun i _ => (hD i).eventually (ge_mem_nhds (pos_iff_ne_zero.mpr (pow_ne_zero n hr.ne')))
    exact ((eventually_ge_atTop n).and hev).exists
  choose u hu hb using hex
  refine ⟨u, tendsto_atTop_mono hu tendsto_id, ae_all_iff.mpr fun i => ?_⟩
  let E := fun n => if Encodable.encode i ≤ n then D i (u n) else ∅
  have he (n) : μ (E n) ≤ r ^ n := by
    unfold E
    split
    next h => exact hb n i h
    next => simp
  have hfin : (∑' n, μ (E n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum he)
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (by norm_num [r] : r < 1)).ne'
  filter_upwards [ae_eventually_notMem hfin] with x hx
  filter_upwards [hx, eventually_ge_atTop (Encodable.encode i)] with n hn hi
  simpa only [E, ite_eq_left hi] using hn

end LISPowerLaw.Proofs.StrongBranching

end
