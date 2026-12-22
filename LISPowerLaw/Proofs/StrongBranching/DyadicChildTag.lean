module

public import Mathlib
public import LISPowerLaw.Proofs.StrongBranching.CellRationalLimit
public import LISPowerLaw.Proofs.TagBranching.CellIntervals

/-! Convergence of the rescaled tag coordinate in dyadic ceiling cells. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.StrongBranching

/-- The rescaled location of a live tag in its dyadic ceiling cell converges to its location
in the limiting cell; degenerate cells use the same zero default as `cellChild`. -/
theorem tendsto_dyadicCell_childTag
    (f : C(I, ℝ)) (t : I) (h : ℝ) (hh : 0 ≤ h)
    (hwidth : sInf (taggedCell f t h) < sSup (taggedCell f t h)) :
    Tendsto
      (fun n => if sInf (taggedCell f t (dyadicCeiling h n)) <
          sSup (taggedCell f t (dyadicCeiling h n)) then
        ((t : ℝ) - TagBranching.cellLo f t (dyadicCeiling h n)) /
          (TagBranching.cellHi f t (dyadicCeiling h n) -
            TagBranching.cellLo f t (dyadicCeiling h n))
        else 0)
      atTop
      (𝓝 (((t : ℝ) - TagBranching.cellLo f t h) /
        (TagBranching.cellHi f t h - TagBranching.cellLo f t h))) := by
  let aSeq : ℕ → ℝ := fun n => TagBranching.cellLo f t (dyadicCeiling h n)
  let cSeq : ℕ → ℝ := fun n => TagBranching.cellHi f t (dyadicCeiling h n)
  let a : ℝ := TagBranching.cellLo f t h
  let c : ℝ := TagBranching.cellHi f t h
  have haSub := tendsto_sInf_taggedCell_dyadicCeiling f t h hh
  have hcSub := tendsto_sSup_taggedCell_dyadicCeiling f t h hh
  have haR : Tendsto aSeq atTop (𝓝 a) := by
    change Tendsto (fun n => ((sInf (taggedCell f t (dyadicCeiling h n)) : I) : ℝ))
      atTop (𝓝 ((sInf (taggedCell f t h) : I) : ℝ))
    exact continuous_subtypeVal.continuousAt.tendsto.comp haSub
  have hcR : Tendsto cSeq atTop (𝓝 c) := by
    change Tendsto (fun n => ((sSup (taggedCell f t (dyadicCeiling h n)) : I) : ℝ))
      atTop (𝓝 ((sSup (taggedCell f t h) : I) : ℝ))
    exact continuous_subtypeVal.continuousAt.tendsto.comp hcSub
  have hnum : Tendsto (fun n => (t : ℝ) - aSeq n) atTop
      (𝓝 ((t : ℝ) - a)) := tendsto_const_nhds.sub haR
  have hden : Tendsto (fun n => cSeq n - aSeq n) atTop (𝓝 (c - a)) := hcR.sub haR
  have hac : a < c := by
    dsimp [a, c, TagBranching.cellLo, TagBranching.cellHi,
      TagBranching.cellOf_eq_taggedCell]
    exact_mod_cast hwidth
  have hden0 : c - a ≠ 0 := ne_of_gt (sub_pos.mpr hac)
  have hratio : Tendsto
      (fun n => ((t : ℝ) - aSeq n) / (cSeq n - aSeq n))
      atTop (𝓝 (((t : ℝ) - a) / (c - a))) :=
    hnum.div hden hden0
  have hlive : ∀ᶠ n : ℕ in atTop,
      sInf (taggedCell f t (dyadicCeiling h n)) < sSup (taggedCell f t (dyadicCeiling h n)) :=
    eventually_taggedCell_dyadicCeiling_nontrivial f t h hh hwidth
  have heq : (fun n => if hlt : aSeq n < cSeq n then
        ((t : ℝ) - aSeq n) / (cSeq n - aSeq n) else 0) =ᶠ[atTop]
      (fun n => ((t : ℝ) - aSeq n) / (cSeq n - aSeq n)) := by
    filter_upwards [hlive] with n hn
    have hn' : aSeq n < cSeq n := by
      simpa [aSeq, cSeq, TagBranching.cellLo, TagBranching.cellHi,
        TagBranching.cellOf_eq_taggedCell] using hn
    simp [hn']
  have hresult := (tendsto_congr' heq).2 hratio
  simpa [aSeq, cSeq, a, c, TagBranching.cellLo, TagBranching.cellHi,
    TagBranching.cellOf_eq_taggedCell] using hresult

end LISPowerLaw.Proofs.StrongBranching

end
