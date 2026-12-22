module

public import Mathlib
public import LISPowerLaw.Frozen.D89_taggedLampertiXi
public import LISPowerLaw.Proofs.TaggedLaw.TL5PathExtension
public import LISPowerLaw.Proofs.TaggedLaw.TL5Length
public import LISPowerLaw.Proofs.TaggedLaw.TL5Inverse

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- The Lamperti map is a measurable function of the (path, tag) pair (product σ-algebras). -/
theorem exists_measurable_xiMap :
    ∃ Ξ : (I → ℝ) × I → (ℝ≥0 → EReal), Measurable Ξ ∧
      ∀ (f : C(I, ℝ)) (t : I), Ξ (⇑f, t) = fun u => taggedLampertiXi f t u := by
  obtain ⟨G, hGmeas, hGid⟩ := exists_measurable_continuous_path_extension
  let scalar (z : C(I, ℝ) × I × ℝ≥0) : EReal :=
    let hstar := inverseClockHeight z
    if taggedFragmentLength z.1 z.2.1 hstar = 0 then ⊤ else
      ((-Real.log (taggedFragmentLength z.1 z.2.1 hstar) : ℝ) : EReal)
  have hlen : Measurable fun z : C(I, ℝ) × I × ℝ≥0 =>
      taggedFragmentLength z.1 z.2.1 (inverseClockHeight z) := by
    let hcoords : Measurable fun z : C(I, ℝ) × I × ℝ≥0 =>
        (z.1, (z.2.1, inverseClockHeight z)) := by
      exact measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).prodMk measurable_inverseClockHeight_tlaw)
    exact measurable_taggedFragmentLength_tlaw.comp hcoords
  have hzero : MeasurableSet {z : C(I, ℝ) × I × ℝ≥0 |
      taggedFragmentLength z.1 z.2.1 (inverseClockHeight z) = 0} :=
    measurableSet_eq_fun hlen measurable_const
  have hlog : Measurable fun z : C(I, ℝ) × I × ℝ≥0 =>
      ((-Real.log (taggedFragmentLength z.1 z.2.1 (inverseClockHeight z)) : ℝ) : EReal) := by
    exact measurable_coe_real_ereal.comp
      (measurable_neg.comp (Real.measurable_log.comp hlen))
  have hscalar : Measurable scalar := by
    dsimp [scalar]
    exact Measurable.ite hzero measurable_const hlog
  let Ξ : (I → ℝ) × I → ℝ≥0 → EReal := fun p u => scalar (G p.1, p.2, u)
  refine ⟨Ξ, ?_, ?_⟩
  · apply Measurable.of_eval
    intro u
    exact hscalar.comp ((hGmeas.comp measurable_fst).prodMk
      (measurable_snd.prodMk measurable_const))
  · intro f t
    funext u
    simp [Ξ, scalar, hGid f, taggedLampertiXi, inverseClockHeight]

end LISPowerLaw.Proofs.TaggedLaw

end
