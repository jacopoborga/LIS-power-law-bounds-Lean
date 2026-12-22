module

public import LISPowerLaw.Proofs.Setup.W3Perm.Abs1

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace LISPowerLaw.Setup.W3Perm

theorem ae_ae_swap {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {P : X → X → Prop} (hP : MeasurableSet {q : X × X | P q.1 q.2})
    (h : ∀ᵐ x ∂μ, ∀ᵐ t ∂μ, P x t) : ∀ᵐ t ∂μ, ∀ᵐ x ∂μ, P x t := by
  have h1 : ∀ᵐ q ∂μ.prod μ, P q.1 q.2 := (Measure.ae_prod_iff_ae_ae hP).2 h
  have h2 : ∀ᵐ q ∂μ.prod μ, P q.2 q.1 :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae h1
  exact Measure.ae_ae_of_ae_prod h2

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {rel W : X → X → Prop}

namespace GoodRel

variable (h : GoodRel μ rel W)

include h

/-- monotonicity in the form `∀ᵐ t, ∀ᵐ x` -/
theorem mono_swap : ∀ᵐ t ∂μ, ∀ᵐ x ∂μ, rel x t → lv μ rel x ≤ lv μ rel t := by
  refine ae_ae_swap (P := fun x t => rel x t → lv μ rel x ≤ lv μ rel t) ?_ ?_
  · have h1 := h.meas
    exact h1.compl.union (measurableSet_le (h.measurable_lv.comp measurable_fst)
      (h.measurable_lv.comp measurable_snd)) |>.congr (by ext q; simp [imp_iff_not_or])
  · filter_upwards [h.mono_step] with x hx
    filter_upwards [hx] with t ht hr
    exact le_trans le_self_add (ht hr)

/-- the fixed-point identity `lv t = μ {x | lv x < lv t}` for a.e. `t` -/
theorem lv_fix : ∀ᵐ t ∂μ, lv μ rel t = μ {x | lv μ rel x < lv μ rel t} := by
  filter_upwards [h.mono_swap, h.ae, h.mono_step] with t h1 h2 h3
  have h4 := measure_eq_zero_iff_ae_notMem.1 (h.atomless (lv μ rel t))
  have : ∀ᵐ x ∂μ, (rel x t ↔ lv μ rel x < lv μ rel t) := by
    filter_upwards [h1, h2, h3, h4] with x a1 a2 a3 a4
    constructor
    · intro hr
      exact lt_of_le_of_ne (a1 hr) (fun he => a4 he)
    · intro hlt
      by_contra hn
      have hr : rel t x := by
        by_contra hn2
        exact hn ((h.anti x t (h.symm _ _ a2)).2 hn2)
      have := le_trans le_self_add (a3 hr)
      exact absurd hlt (not_lt.2 this)
  exact measure_congr (by filter_upwards [this] with x hx; exact hx)
