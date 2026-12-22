module

public import LISPowerLaw.Proofs.TagBranching.RightSlices

/-! The positive sets of continuous measurable real functions form a determining class.
Use coordinate half-lines to generate the raw product σ-algebras, and truncated ramps to
recover probabilities. This does not require a second-countable topology on raw paths. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

noncomputable section


variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α]

def cuts (α : Type*) [MeasurableSpace α] [TopologicalSpace α] : Set (Set α) :=
  {s | ∃ f : α → ℝ, Measurable f ∧ Continuous f ∧ s = {x | 0 < f x}}

theorem cuts_meas {s : Set α} (hs : s ∈ cuts α) : MeasurableSet s := by
  obtain ⟨f,hf,_,rfl⟩ := hs
  exact measurableSet_lt measurable_const hf

theorem cuts_univ : Set.univ ∈ cuts α :=
  ⟨fun _ => 1, measurable_const, continuous_const, by simp⟩

theorem cuts_pi : IsPiSystem (cuts α) := by
  rintro _ ⟨f,hf,cf,rfl⟩ _ ⟨g,hg,cg,rfl⟩ _
  exact ⟨fun x => min (f x) (g x), hf.min hg, cf.min cg, by ext; simp⟩

theorem cuts_eval {f : α → ℝ} (hm : Measurable f) (hc : Continuous f) :
    Measurable[MeasurableSpace.generateFrom (cuts α)] f := by
  apply measurable_of_Ioi
  intro a
  apply MeasurableSpace.measurableSet_generateFrom
  exact ⟨fun x => f x - a, hm.sub measurable_const, hc.sub continuous_const,
    by ext; simp [sub_pos]⟩

private theorem cuts_path {f : α → I → ℝ} (hm : Measurable f) (hc : Continuous f) :
    Measurable[MeasurableSpace.generateFrom (cuts α)] f := by
  rw [@measurable_pi_iff _ _ _ (MeasurableSpace.generateFrom (cuts α)) _]
  intro t
  exact cuts_eval ((measurable_pi_apply t).comp hm) ((continuous_apply t).comp hc)

theorem cuts_child : MeasurableSpace.generateFrom (cuts ChildSpace) =
    (inferInstance : MeasurableSpace ChildSpace) := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun _ hs => cuts_meas hs) ?_
  have hm : Measurable[MeasurableSpace.generateFrom (cuts ChildSpace)] (id : ChildSpace → ChildSpace) := by
    have h1 : Measurable[MeasurableSpace.generateFrom (cuts ChildSpace)]
        (fun z : ChildSpace => z.1) :=
      cuts_path measurable_fst continuous_fst
    have h2 := cuts_eval (f := fun z : ChildSpace => (z.2 : ℝ))
      measurable_snd.subtypeVal (continuous_subtypeVal.comp continuous_snd)
    exact h1.prodMk (h2.subtype_mk (p := fun x => x ∈ Set.Icc (0 : ℝ) 1) (h := fun z => z.2.property))
  exact fun s hs => hm hs

theorem cuts_outside : MeasurableSpace.generateFrom (cuts OutsideSpace) =
    (inferInstance : MeasurableSpace OutsideSpace) := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun _ hs => cuts_meas hs) ?_
  have hm : Measurable[MeasurableSpace.generateFrom (cuts OutsideSpace)]
      (id : OutsideSpace → OutsideSpace) := by
    have h1 := cuts_eval (f := fun z : OutsideSpace => z.1) measurable_fst continuous_fst
    have h2 := cuts_eval (f := fun z : OutsideSpace => z.2.1) measurable_snd.fst continuous_snd.fst
    have h3 : Measurable[MeasurableSpace.generateFrom (cuts OutsideSpace)]
        (fun z : OutsideSpace => z.2.2) :=
      cuts_path measurable_snd.snd continuous_snd.snd
    exact h1.prodMk (h2.prodMk h3)
  exact fun s hs => hm hs

theorem cuts_approx {s : Set α} (hs : s ∈ cuts α) :
    ∃ F : ℕ → α → ℝ≥0∞, (∀ n, UnitTest (F n)) ∧
      ∀ x, ∀ᶠ n in atTop, F n x = s.indicator (fun _ => 1) x := by
  obtain ⟨f,hf,cf,rfl⟩ := hs
  refine ⟨fun n x => min 1 (ENNReal.ofReal ((n : ℝ) * f x)), fun n =>
    ⟨by fun_prop, continuous_const.min (ENNReal.continuous_ofReal.comp (continuous_const.mul cf)), fun x => min_le_left _ _⟩, ?_⟩
  intro x
  by_cases hx : 0 < f x
  · obtain ⟨N,hN⟩ := exists_nat_gt (1 / f x)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' := (div_lt_iff₀ hx).mp (hN.trans_le (Nat.cast_le.mpr hn))
    rw [Set.indicator_of_mem (show x ∈ {x | 0 < f x} from hx), min_eq_left]
    exact ENNReal.one_le_ofReal.mpr hn'.le
  · filter_upwards with n
    simp [Set.indicator, hx, ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (not_lt.mp hx))]

theorem cuts_limit (μ : Measure α) [IsFiniteMeasure μ] {s : Set α}
    (hs : s ∈ cuts α) {F : ℕ → α → ℝ≥0∞} (hF : ∀ n, UnitTest (F n))
    (he : ∀ x, ∀ᶠ n in atTop, F n x = s.indicator (fun _ => 1) x) :
    Tendsto (fun n => ∫⁻ x, F n x ∂μ) atTop (𝓝 (μ s)) := by
  rw [← lintegral_indicator_one (cuts_meas hs)]
  exact tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => (hF n).meas)
    (fun n => Eventually.of_forall (hF n).bound) (by simp)
    (Eventually.of_forall fun x => tendsto_const_nhds.congr' ((he x).mono fun _ h => h.symm))

theorem child_law_ext {μ ν : Measure ChildSpace} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : ∀ {f : ChildSpace → ℝ≥0∞}, UnitTest f →
      (∫⁻ x, f x ∂μ) = ∫⁻ x, f x ∂ν) : μ = ν := by
  have hs : ∀ s ∈ cuts ChildSpace, μ s = ν s := by
    intro s h
    obtain ⟨F,hF,hlim⟩ := cuts_approx h
    exact tendsto_nhds_unique (cuts_limit μ h hF hlim)
      ((cuts_limit ν h hF hlim).congr (fun n => (he (hF n)).symm))
  exact ext_of_generate_finite _ cuts_child.symm cuts_pi hs (hs _ cuts_univ)

def cuts_span (μ : Measure α) [IsFiniteMeasure μ] : μ.FiniteSpanningSetsIn (cuts α) :=
  ⟨fun _ => (Set.univ : Set α), fun _ => cuts_univ, fun _ => measure_lt_top μ _, Set.iUnion_const _⟩

theorem child_outside_law_ext {μ : Measure ChildSpace} {ν : Measure OutsideSpace}
    {ρ : Measure (ChildSpace × OutsideSpace)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (he : ∀ {φ : ChildSpace → ℝ≥0∞} {ψ : OutsideSpace → ℝ≥0∞}, UnitTest φ → UnitTest ψ →
      (∫⁻ z, φ z.1 * ψ z.2 ∂ρ) = (∫⁻ x, φ x ∂μ) * ∫⁻ y, ψ y ∂ν) :
    ρ = μ.prod ν := by
  symm
  apply Measure.prod_eq_generateFrom cuts_child cuts_outside cuts_pi cuts_pi
    (cuts_span μ) (cuts_span ν)
  intro s hs t ht
  obtain ⟨F,hF,hf⟩ := cuts_approx hs
  obtain ⟨G,hG,hg⟩ := cuts_approx ht
  have hL : Tendsto (fun n => ∫⁻ z, F n z.1 * G n z.2 ∂ρ) atTop (𝓝 (ρ (s ×ˢ t))) := by
    rw [← lintegral_indicator_one ((cuts_meas hs).prod (cuts_meas ht))]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun n => ((hF n).meas.comp measurable_fst).mul ((hG n).meas.comp measurable_snd))
      (fun n => Eventually.of_forall fun z => mul_le_one ((hF n).bound _) ((hG n).bound _))
      (by simp) (Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_)
    filter_upwards [hf z.1, hg z.2] with n hn kn
    rw [hn, kn]
    by_cases a : z.1 ∈ s <;> by_cases b : z.2 ∈ t <;> simp [Set.indicator,a,b]
  have hR := ENNReal.Tendsto.mul (cuts_limit μ hs hF hf) (.inr (measure_ne_top ν t))
    (cuts_limit ν ht hG hg) (.inr (measure_ne_top μ s))
  exact tendsto_nhds_unique (hL.congr fun n => he (hF n) (hG n)) hR

end

end LISPowerLaw.Proofs.TagBranching

end
