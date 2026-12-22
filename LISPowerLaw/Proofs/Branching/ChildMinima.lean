module

public import LISPowerLaw.Proofs.Branching.SignIndices
public import LISPowerLaw.Proofs.Regularity.Measurability

/-! Canonical rational-interval indices for minima of a child path. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Branching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open Classical
open scoped unitInterval ENNReal NNReal
/-- The sub-excursion path is continuous for every admissible cell. -/
theorem continuous_subExcursion_path (f : C(I, ℝ)) (a c : I) (hac : a < c) (h : ℝ) :
    Continuous (subExcursion f a c hac h) := by
  let affine : I → I := fun u => ⟨(1 - (u : ℝ)) * a + u * c, by
    have := a.2.1
    have := c.2.1
    have := u.2.1
    have := u.2.2
    have := a.2.2
    have := c.2.2
    constructor <;> nlinarith⟩
  have haff : Continuous affine := by
    apply Continuous.subtype_mk
    change Continuous fun u : I => (1 - (u : ℝ)) * a + u * c
    fun_prop
  have hcomp : Continuous fun u : I => f (affine u) := f.continuous.comp haff
  unfold subExcursion
  exact (hcomp.sub continuous_const).div_const (Real.sqrt ((c : ℝ) - a))

/-- The path-valued sub-excursion is measurable when its parent path, endpoints, and level are
measurable. This makes rational child-minimum selectors available on random cells. -/
theorem measurable_subExcursion_path {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → C(I, ℝ)) (a c : Ω → I) (h : Ω → ℝ)
    (hac : ∀ ω, a ω < c ω) (hf : Measurable f) (ha : Measurable a)
    (hc : Measurable c) (hh : Measurable h) :
    Measurable fun ω =>
      (⟨subExcursion (f ω) (a ω) (c ω) (hac ω) (h ω),
        continuous_subExcursion_path (f ω) (a ω) (c ω) (hac ω) (h ω)⟩ : C(I, ℝ)) := by
  let child : Ω → C(I, ℝ) := fun ω =>
    ⟨subExcursion (f ω) (a ω) (c ω) (hac ω) (h ω),
      continuous_subExcursion_path (f ω) (a ω) (c ω) (hac ω) (h ω)⟩
  have hae : Measurable fun ω => (a ω : ℝ) :=
    continuous_subtypeVal.measurable.comp ha
  have hce : Measurable fun ω => (c ω : ℝ) :=
    continuous_subtypeVal.measurable.comp hc
  have hcoord (u : I) : Measurable fun ω => child ω u := by
    let affineValue : Ω → ℝ := fun ω =>
      (1 - (u : ℝ)) * (a ω : ℝ) + u * (c ω : ℝ)
    have haffine : Measurable affineValue := by
      fun_prop
    have hbound (ω : Ω) : affineValue ω ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp [affineValue]
      have ha0 := (a ω).2.1
      have ha1 := (a ω).2.2
      have hc0 := (c ω).2.1
      have hc1 := (c ω).2.2
      have hu0 := u.2.1
      have hu1 := u.2.2
      have hcoef : 0 ≤ 1 - (u : ℝ) := by linarith
      constructor
      · nlinarith [mul_nonneg hcoef ha0, mul_nonneg hu0 hc0]
      · nlinarith [mul_nonneg hcoef (sub_nonneg.mpr ha1),
          mul_nonneg hu0 (sub_nonneg.mpr hc1)]
    let point : Ω → I := fun ω => ⟨affineValue ω, hbound ω⟩
    have hpoint : Measurable point := by
      exact haffine.subtype_mk
    change Measurable fun ω => (f ω (point ω) - h ω) /
      Real.sqrt ((c ω : ℝ) - a ω)
    have heval : Measurable fun ω => f ω (point ω) :=
      continuous_eval.measurable.comp (hf.prodMk hpoint)
    have hnum : Measurable fun ω => f ω (point ω) - h ω := heval.sub hh
    have hden : Measurable fun ω => Real.sqrt ((c ω : ℝ) - a ω) := by
      exact Real.continuous_sqrt.measurable.comp (hce.sub hae)
    exact hnum.div hden
  exact LISPowerLaw.Proofs.Regularity.measurable_continuous_sample hcoord
end LISPowerLaw.Proofs.Branching

end
