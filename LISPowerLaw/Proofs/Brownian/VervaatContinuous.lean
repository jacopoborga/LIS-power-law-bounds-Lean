module

public import Mathlib
public import LISPowerLaw.Frozen.D10_vervaat

/-! Provider of `LISPowerLaw.Gates.gate_continuous_vervaat` (frozen in `LISPowerLaw/Frozen/T198_gate_continuous_vervaat.lean`). Proof work goes here; this module must
never import the frozen anchor.

Plan: `G x = f (projIcc x)` is continuous on `ℝ` with `G 0 = G 1`; `AddCircle.liftIco_continuous`
gives a continuous map on the circle whose value at `↑x` is `G (fract x)`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval NNReal

namespace LISPowerLaw.Brownian

open LISPowerLaw

private lemma fract_cont (f : C(I, ℝ)) (h : f 0 = f 1) :
    Continuous fun x : ℝ => f (Set.projIcc 0 1 zero_le_one (Int.fract x)) := by
  set G : ℝ → ℝ := fun x => f (Set.projIcc 0 1 zero_le_one x) with hG
  have hGc : Continuous G := f.continuous.comp continuous_projIcc
  have h01 : G 0 = G (0 + 1) := by
    simp only [hG, zero_add]
    have e0 : Set.projIcc (0:ℝ) 1 zero_le_one 0 = 0 := by
      apply Subtype.ext; simp
    have e1 : Set.projIcc (0:ℝ) 1 zero_le_one 1 = 1 := by
      apply Subtype.ext; simp
    rw [e0, e1]; exact h
  have hc := AddCircle.liftIco_continuous (p := (1:ℝ)) (a := 0) (f := G) h01 hGc.continuousOn
  have : (fun x : ℝ => f (Set.projIcc 0 1 zero_le_one (Int.fract x))) =
      AddCircle.liftIco 1 0 G ∘ (QuotientAddGroup.mk : ℝ → AddCircle (1:ℝ)) := by
    funext x
    have hm : Int.fract x ∈ Set.Ico (0:ℝ) (0 + 1) := by
      rw [zero_add]; exact ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
    have : (QuotientAddGroup.mk x : AddCircle (1:ℝ)) = ((Int.fract x : ℝ) : AddCircle (1:ℝ)) := by
      rw [Int.fract, AddCircle.coe_sub]
      have : ((⌊x⌋ : ℝ) : AddCircle (1:ℝ)) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]
        exact ⟨⌊x⌋, by simp⟩
      rw [this, sub_zero]
    simp only [Function.comp, this]
    rw [AddCircle.liftIco_coe_apply hm]
  rw [this]
  exact hc.comp (continuous_quotient_mk')

theorem continuous_vervaat (f : C(I, ℝ)) (h : f 0 = f 1) : Continuous (vervaat f) := by
  unfold vervaat
  exact ((fract_cont f h).comp (continuous_const.add continuous_subtypeVal)).sub continuous_const

end LISPowerLaw.Brownian
