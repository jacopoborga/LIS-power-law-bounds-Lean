module

public import LISPowerLaw.Proofs.Setup.W3Perm.Defs

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace LISPowerLaw.Setup.W3Perm

/-- an abstract "a.e. strict total order" relation on a measure space -/
structure GoodRel {X : Type*} [MeasurableSpace X] (μ : Measure X) (rel W : X → X → Prop) :
    Prop where
  meas : MeasurableSet {q : X × X | rel q.1 q.2}
  ae : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, W x y
  symm : ∀ x y, W x y → W y x
  anti : ∀ x y, W x y → (rel x y ↔ ¬ rel y x)
  trans : ∀ x y z, W x y → W y z → W x z → rel x y → rel y z → rel x z

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {rel W : X → X → Prop}

/-- `lv t = μ {x | x ◁ t}` -/
noncomputable def lv (μ : Measure X) (rel : X → X → Prop) (t : X) : ℝ≥0∞ := μ {x | rel x t}

namespace GoodRel

variable (h : GoodRel μ rel W)

include h

theorem measurableSet_left (t : X) : MeasurableSet {x | rel x t} :=
  measurable_prodMk_right h.meas

theorem measurableSet_right (x : X) : MeasurableSet {t | rel x t} :=
  measurable_prodMk_left h.meas

theorem measurable_lv : Measurable (lv μ rel) :=
  measurable_measure_prodMk_right h.meas

theorem lv_le_one (t : X) : lv μ rel t ≤ 1 := prob_le_one

/-- all three pairs of a generic triple are good -/
theorem ae3 : ∀ᵐ x ∂μ, ∀ᵐ t ∂μ, ∀ᵐ z ∂μ, W x t ∧ W x z ∧ W t z := by
  filter_upwards [h.ae] with x hx
  filter_upwards [hx, h.ae] with t hxt ht
  filter_upwards [ht, hx] with z htz hxz
  exact ⟨hxt, hxz, htz⟩

/-- monotonicity of `lv` along `◁`, with the quantitative gap -/
theorem mono_step : ∀ᵐ x ∂μ, ∀ᵐ t ∂μ, rel x t →
    lv μ rel x + μ {z | rel x z ∧ rel z t} ≤ lv μ rel t := by
  filter_upwards [h.ae3] with x hx
  filter_upwards [hx] with t ht hxt
  have hB : MeasurableSet {z | rel x z ∧ rel z t} :=
    (h.measurableSet_right x).inter (h.measurableSet_left t)
  have hdisj : AEDisjoint μ {z | rel z x} {z | rel x z ∧ rel z t} := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_ 
    filter_upwards [ht] with z ⟨_, hxz, _⟩ hz
    exact ((h.anti x z hxz).1 hz.2.1) hz.1
  have hsub : {z | rel z x} ∪ {z | rel x z ∧ rel z t} ≤ᵐ[μ] {z | rel z t} := by
    filter_upwards [ht] with z ⟨hxt', hxz, htz⟩ hz
    rcases hz with hz | hz
    · exact h.trans z x t (h.symm _ _ hxz) hxt' (h.symm _ _ htz) hz hxt
    · exact hz.2
  calc lv μ rel x + μ {z | rel x z ∧ rel z t}
      = μ ({z | rel z x} ∪ {z | rel x z ∧ rel z t}) := (measure_union₀ hB.nullMeasurableSet hdisj).symm
    _ ≤ μ {z | rel z t} := measure_mono_ae hsub

theorem ae_pair_anti : ∀ᵐ q ∂μ.prod μ, (rel q.1 q.2 ↔ ¬ rel q.2 q.1) := by
  have hmeas : MeasurableSet {q : X × X | (rel q.1 q.2 ↔ ¬ rel q.2 q.1)} := by
    have h1 := h.meas
    have h2 : MeasurableSet {q : X × X | rel q.2 q.1} := measurable_swap h1
    have : {q : X × X | (rel q.1 q.2 ↔ ¬ rel q.2 q.1)} =
        ({q : X × X | rel q.1 q.2} ∩ {q | rel q.2 q.1}ᶜ) ∪ ({q | rel q.1 q.2}ᶜ ∩ {q | rel q.2 q.1}) := by
      ext q; simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]; tauto
    rw [this]
    exact (h1.inter h2.compl).union (h1.compl.inter h2)
  rw [Measure.ae_prod_iff_ae_ae hmeas]
  filter_upwards [h.ae] with x hx
  filter_upwards [hx] with y hxy
  exact h.anti x y hxy

/-- the pair lemma: on a measurable set `S`, `◁` splits `S × S` into two halves. -/
theorem pair_half (S : Set X) (hS : MeasurableSet S) :
    2 * (μ.prod μ) {q : X × X | q.1 ∈ S ∧ q.2 ∈ S ∧ rel q.1 q.2} = μ S * μ S := by
  set E1 := {q : X × X | q.1 ∈ S ∧ q.2 ∈ S ∧ rel q.1 q.2} with hE1
  set E2 := Prod.swap ⁻¹' E1 with hE2
  have hm1 : MeasurableSet E1 :=
    (measurable_fst hS).inter ((measurable_snd hS).inter h.meas)
  have hm2 : MeasurableSet E2 := measurable_swap hm1
  have hswap : (μ.prod μ) E2 = (μ.prod μ) E1 := by
    exact (Measure.measurePreserving_swap (μ := μ) (ν := μ)).measure_preimage hm1.nullMeasurableSet
  have hdisj : AEDisjoint (μ.prod μ) E1 E2 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h.ae_pair_anti] with q hq ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩
    exact (hq.1 h1) h2
  have hun : E1 ∪ E2 =ᵐ[μ.prod μ] S ×ˢ S := by
    filter_upwards [h.ae_pair_anti] with q hq
    constructor
    · rintro (⟨a, b, _⟩ | ⟨a, b, _⟩)
      · exact ⟨a, b⟩
      · exact ⟨b, a⟩
    · rintro ⟨a, b⟩
      by_cases hr : rel q.1 q.2
      · exact Or.inl ⟨a, b, hr⟩
      · exact Or.inr ⟨b, a, by_contra fun hh => hr (hq.2 hh)⟩
  calc 2 * (μ.prod μ) E1 = (μ.prod μ) E1 + (μ.prod μ) E2 := by rw [hswap, two_mul]
    _ = (μ.prod μ) (E1 ∪ E2) := (measure_union₀ hm2.nullMeasurableSet hdisj).symm
    _ = (μ.prod μ) (S ×ˢ S) := measure_congr hun
    _ = μ S * μ S := Measure.prod_prod _ _

theorem measurableSet_lv_eq (a : ℝ≥0∞) : MeasurableSet {t | lv μ rel t = a} :=
  h.measurable_lv (measurableSet_singleton a)

/-- for generic `x ∈ C = {lv = a}` and generic `t ∈ C` above `x`, everything above `x` is above `t`. -/
theorem nested_ae (a : ℝ≥0∞) (ha : a ≠ ⊤) : ∀ᵐ x ∂μ, lv μ rel x = a → ∀ᵐ t ∂μ, lv μ rel t = a → rel x t →
    ∀ᵐ z ∂μ, rel x z → rel t z := by
  filter_upwards [h.ae3, h.mono_step] with x hx hm hxa
  filter_upwards [hx, hm] with t ht hmt hta hxt
  have h1 := hmt hxt
  rw [hxa, hta] at h1
  have h2 : μ {z | rel x z ∧ rel z t} = 0 := by
    have := (ENNReal.add_le_add_iff_left ha).1 (by simpa using h1 : a + _ ≤ a + 0)
    exact le_antisymm this bot_le
  have h3 := measure_eq_zero_iff_ae_notMem.1 h2
  filter_upwards [h3, ht] with z hz ⟨_, _, htz⟩ hxz
  by_contra hcon
  refine hz ⟨hxz, ?_⟩
  by_contra hzt
  exact hcon ((h.anti t z htz).2 hzt)

/-- `lv_* μ` has no atoms. -/
theorem atomless (a : ℝ≥0∞) : μ {t | lv μ rel t = a} = 0 := by
  by_cases ha : a = ⊤
  · have : {t | lv μ rel t = a} = ∅ := by
      ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rw [ha]; exact (ne_of_lt (lt_of_le_of_lt (h.lv_le_one t) ENNReal.one_lt_top))
    rw [this]; simp
  by_contra hm
  set C := {t | lv μ rel t = a} with hC
  have hCm : MeasurableSet C := h.measurableSet_lv_eq a
  -- positive measure of the pairs above the diagonal in `C`
  have hpair := h.pair_half C hCm
  have hE1pos : (μ.prod μ) {q : X × X | q.1 ∈ C ∧ q.2 ∈ C ∧ rel q.1 q.2} ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hpair
    exact hm (mul_eq_zero.1 hpair.symm |>.elim id id)
  have hm1 : MeasurableSet {q : X × X | q.1 ∈ C ∧ q.2 ∈ C ∧ rel q.1 q.2} :=
    (measurable_fst hCm).inter ((measurable_snd hCm).inter h.meas)
  have hne : ¬ ∀ᵐ x ∂μ, μ (Prod.mk x ⁻¹' {q : X × X | q.1 ∈ C ∧ q.2 ∈ C ∧ rel q.1 q.2}) = 0 := by
    intro hall
    exact hE1pos ((Measure.measure_prod_null hm1).2 hall)
  obtain ⟨x, hxG, hx0⟩ : ∃ x, (lv μ rel x = a → ∀ᵐ t ∂μ, lv μ rel t = a → rel x t →
      ∀ᵐ z ∂μ, rel x z → rel t z) ∧
      μ (Prod.mk x ⁻¹' {q : X × X | q.1 ∈ C ∧ q.2 ∈ C ∧ rel q.1 q.2}) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne ((h.nested_ae a ha).mono fun x hx => hcon x hx)
  set U := {t | t ∈ C ∧ rel x t} with hU
  have hUm : MeasurableSet U := hCm.inter (h.measurableSet_right x)
  have hxC : x ∈ C := by
    by_contra hxn
    apply hx0
    have : Prod.mk x ⁻¹' {q : X × X | q.1 ∈ C ∧ q.2 ∈ C ∧ rel q.1 q.2} = ∅ := by
      ext t; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun hh => hxn hh.1
    rw [this]; simp
  have hUeq : Prod.mk x ⁻¹' {q : X × X | q.1 ∈ C ∧ q.2 ∈ C ∧ rel q.1 q.2} = U := by
    ext t; simp only [mem_preimage, mem_ofPred_eq, hU]
    exact ⟨fun hh => ⟨hh.2.1, hh.2.2⟩, fun hh => ⟨hxC, hh.1, hh.2⟩⟩
  rw [hUeq] at hx0
  have hG := hxG hxC
  -- all pairs in `U × U` are above the diagonal
  have hpairU := h.pair_half U hUm
  have hm2 : MeasurableSet {q : X × X | q.1 ∈ U ∧ q.2 ∈ U ∧ rel q.1 q.2} :=
    (measurable_fst hUm).inter ((measurable_snd hUm).inter h.meas)
  have hN : MeasurableSet {q : X × X | q.1 ∈ U ∧ q.2 ∈ U ∧ ¬ rel q.1 q.2} :=
    (measurable_fst hUm).inter ((measurable_snd hUm).inter h.meas.compl)
  have hN0 : (μ.prod μ) {q : X × X | q.1 ∈ U ∧ q.2 ∈ U ∧ ¬ rel q.1 q.2} = 0 := by
    rw [Measure.measure_prod_null hN]
    filter_upwards [hG] with t ht
    by_cases htU : t ∈ U
    · have := ae_iff.1 (ht htU.1 htU.2)
      refine measure_mono_null ?_ this
      intro z hz
      simp only [mem_preimage, mem_ofPred_eq] at hz ⊢
      exact fun hh => hz.2.2 (hh hz.2.1.2)
    · have : Prod.mk t ⁻¹' {q : X × X | q.1 ∈ U ∧ q.2 ∈ U ∧ ¬ rel q.1 q.2} = ∅ := by
        ext z; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun hh => htU hh.1
      rw [this]; simp
  have hle : μ U * μ U ≤ (μ.prod μ) {q : X × X | q.1 ∈ U ∧ q.2 ∈ U ∧ rel q.1 q.2} := by
    rw [← Measure.prod_prod]
    calc (μ.prod μ) (U ×ˢ U)
        ≤ (μ.prod μ) ({q : X × X | q.1 ∈ U ∧ q.2 ∈ U ∧ rel q.1 q.2} ∪
            {q : X × X | q.1 ∈ U ∧ q.2 ∈ U ∧ ¬ rel q.1 q.2}) := by
          refine measure_mono fun q hq => ?_
          by_cases hr : rel q.1 q.2
          · exact Or.inl ⟨hq.1, hq.2, hr⟩
          · exact Or.inr ⟨hq.1, hq.2, hr⟩
      _ ≤ _ + _ := measure_union_le _ _
      _ = _ := by rw [hN0, add_zero]
  have hfin : μ U * μ U ≠ ⊤ := ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have hEq : (μ.prod μ) {q : X × X | q.1 ∈ U ∧ q.2 ∈ U ∧ rel q.1 q.2} = μ U * μ U := by
    refine le_antisymm ?_ hle
    calc (μ.prod μ) {q : X × X | q.1 ∈ U ∧ q.2 ∈ U ∧ rel q.1 q.2} ≤ (μ.prod μ) (U ×ˢ U) := by
          refine measure_mono ?_
          intro q hq
          exact ⟨hq.1, hq.2.1⟩
      _ = _ := Measure.prod_prod _ _
  rw [hEq, two_mul] at hpairU
  have : μ U * μ U = 0 := by
    have h3 : μ U * μ U + μ U * μ U ≤ μ U * μ U + 0 := by rw [add_zero]; exact hpairU.le
    simpa using (ENNReal.add_le_add_iff_left hfin).1 h3
  exact hx0 (mul_self_eq_zero.1 this)
