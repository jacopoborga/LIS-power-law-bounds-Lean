module

public import Mathlib
public import LISPowerLaw.Proofs.StrongBranching.CellSignStability

/-! Uniform convergence of normalized child paths in converging cell endpoints. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.StrongBranching

noncomputable def childParamPath (f : C(I, ℝ)) (p : I × I × ℝ) (u : I) : ℝ :=
  (f (Set.projIcc 0 1 zero_le_one
      ((1 - (u : ℝ)) * (p.1 : ℝ) + (u : ℝ) * (p.2.1 : ℝ))) - p.2.2) /
    Real.sqrt |(p.2.1 : ℝ) - (p.1 : ℝ)|

def positiveWidthParams : Set (I × I × ℝ) :=
  {p | p.1 < p.2.1}

private theorem continuousOn_childParamPath (f : C(I, ℝ)) :
    ContinuousOn (Function.uncurry (childParamPath f))
      (positiveWidthParams ×ˢ (Set.univ : Set I)) := by
  have hnum : Continuous fun z : (I × I × ℝ) × I =>
      f (Set.projIcc 0 1 zero_le_one
        ((1 - (z.2 : ℝ)) * (z.1.1 : ℝ) + (z.2 : ℝ) * (z.1.2.1 : ℝ))) - z.1.2.2 := by
    fun_prop
  have hden : Continuous fun z : (I × I × ℝ) × I =>
      Real.sqrt |(z.1.2.1 : ℝ) - (z.1.1 : ℝ)| := by
    fun_prop
  apply hnum.continuousOn.div hden.continuousOn
  intro z hz
  have hpos : (z.1.1 : ℝ) < (z.1.2.1 : ℝ) := hz.1
  have hdiff : 0 < |(z.1.2.1 : ℝ) - (z.1.1 : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr hpos.ne.symm)
  exact ne_of_gt (Real.sqrt_pos.2 hdiff)

/-- If endpoints and height converge while the cell widths stay positive, the child paths converge
uniformly on the unit interval. -/
theorem tendstoUniformly_childParamPath
    (f : C(I, ℝ)) (p₀ : I × I × ℝ) (hp₀ : p₀.1 < p₀.2.1)
    (p : ℕ → I × I × ℝ)
    (hpt : Tendsto p atTop (𝓝 p₀)) :
    TendstoUniformly (fun n u => childParamPath f (p n) u)
      (childParamPath f p₀) atTop := by
  have hUopen : IsOpen positiveWidthParams := by
    change IsOpen {p : I × I × ℝ | p.1 < p.2.1}
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have hp₀U : p₀ ∈ positiveWidthParams := hp₀
  have hU : positiveWidthParams ∈ 𝓝 p₀ := hUopen.mem_nhds hp₀U
  have huniform := ContinuousOn.tendstoUniformly
    (f := fun q u => childParamPath f q u) hU
    (continuousOn_childParamPath f)
  rw [EMetric.tendstoUniformly_iff] at huniform ⊢
  intro ε hε
  have hev := hpt.eventually (huniform ε hε)
  filter_upwards [hev] with n hn u
  exact hn u

/-- On a positive-width interval, the parameterized path agrees with the frozen sub-excursion. -/
theorem childParamPath_eq_subExcursion
    (f : C(I, ℝ)) (a c : I) (hac : a < c) (h : ℝ) (u : I) :
    childParamPath f (a, c, h) u =
      LISPowerLaw.subExcursion f a c hac h u := by
  have harg : (1 - (u : ℝ)) * (a : ℝ) + (u : ℝ) * (c : ℝ) ∈ Set.Icc 0 1 := by
    constructor <;> nlinarith [a.property.1, a.property.2,
      c.property.1, c.property.2, u.property.1, u.property.2]
  have hacR : (a : ℝ) < (c : ℝ) := by exact_mod_cast hac
  simp only [childParamPath, LISPowerLaw.subExcursion]
  rw [Set.projIcc_of_mem (h := zero_le_one) harg,
    abs_of_pos (sub_pos.mpr hacR)]

/-- Sub-excursion child paths converge uniformly when their positive-width endpoints and heights
converge. -/
theorem tendstoUniformly_subExcursion_parameters
    (f : C(I, ℝ)) (a c : I) (hac : a < c) (h : ℝ)
    (aSeq cSeq : ℕ → I) (hSeq : ℕ → ℝ)
    (ha : Tendsto aSeq atTop (𝓝 a))
    (hc : Tendsto cSeq atTop (𝓝 c))
    (hh : Tendsto hSeq atTop (𝓝 h))
    (hacSeq : ∀ n, aSeq n < cSeq n) :
    TendstoUniformly
      (fun n u => LISPowerLaw.subExcursion f (aSeq n) (cSeq n) (hacSeq n) (hSeq n) u)
      (LISPowerLaw.subExcursion f a c hac h) atTop := by
  let pSeq : ℕ → I × I × ℝ := fun n => (aSeq n, cSeq n, hSeq n)
  let p₀ : I × I × ℝ := (a, c, h)
  have hp : Tendsto pSeq atTop (𝓝 p₀) := by
    simpa [pSeq, p₀, nhds_prod_eq] using ha.prodMk (hc.prodMk hh)
  have hparam := tendstoUniformly_childParamPath f p₀ hac pSeq hp
  have heq (n : ℕ) : (fun u => childParamPath f (pSeq n) u) =
      (fun u => LISPowerLaw.subExcursion f (aSeq n) (cSeq n) (hacSeq n) (hSeq n) u) := by
    funext u
    exact childParamPath_eq_subExcursion f (aSeq n) (cSeq n) (hacSeq n) (hSeq n) u
  have hlim : childParamPath f p₀ = LISPowerLaw.subExcursion f a c hac h := by
    funext u
    exact childParamPath_eq_subExcursion f a c hac h u
  simpa only [pSeq, p₀, heq, hlim] using hparam

/-- The child-path convention that uses the zero path for degenerate cells still converges
uniformly when the target cell has positive width. -/
theorem tendstoUniformly_subExcursion_if_nontrivial
    (f : C(I, ℝ)) (a c : I) (hac : a < c) (h : ℝ)
    (aSeq cSeq : ℕ → I) (hSeq : ℕ → ℝ)
    (ha : Tendsto aSeq atTop (𝓝 a))
    (hc : Tendsto cSeq atTop (𝓝 c))
    (hh : Tendsto hSeq atTop (𝓝 h))
    (hpos : ∀ᶠ n : ℕ in atTop, aSeq n < cSeq n) :
    TendstoUniformly
      (fun n u => if hwidth : aSeq n < cSeq n then
        LISPowerLaw.subExcursion f (aSeq n) (cSeq n) hwidth (hSeq n) u else 0)
      (LISPowerLaw.subExcursion f a c hac h) atTop := by
  let aSeq' : ℕ → I := fun n => if hposn : aSeq n < cSeq n then aSeq n else a
  let cSeq' : ℕ → I := fun n => if hposn : aSeq n < cSeq n then cSeq n else c
  let hSeq' : ℕ → ℝ := fun n => if hposn : aSeq n < cSeq n then hSeq n else h
  have hwidth' (n : ℕ) : aSeq' n < cSeq' n := by
    by_cases hn : aSeq n < cSeq n
    · simp [aSeq', cSeq', hn]
    · simp [aSeq', cSeq', hn, hac]
  have ha' : Tendsto aSeq' atTop (𝓝 a) := by
    apply ha.congr'
    filter_upwards [hpos] with n hn
    simp [aSeq', hn]
  have hc' : Tendsto cSeq' atTop (𝓝 c) := by
    apply hc.congr'
    filter_upwards [hpos] with n hn
    simp [cSeq', hn]
  have hh' : Tendsto hSeq' atTop (𝓝 h) := by
    apply hh.congr'
    filter_upwards [hpos] with n hn
    simp [hSeq', hn]
  have hregular := tendstoUniformly_subExcursion_parameters f a c hac h
    aSeq' cSeq' hSeq' ha' hc' hh' hwidth'
  have hfamily :
      (fun n u => if hwidth : aSeq n < cSeq n then
        LISPowerLaw.subExcursion f (aSeq n) (cSeq n) hwidth (hSeq n) u else 0) =ᶠ[atTop]
      (fun n u => LISPowerLaw.subExcursion f (aSeq' n) (cSeq' n)
        (hwidth' n) (hSeq' n) u) := by
    filter_upwards [hpos] with n hn
    funext u
    simp [aSeq', cSeq', hSeq', hn]
  exact (tendstoUniformly_congr hfamily).2 hregular

/-- The rescaled child paths of dyadic ceiling cells converge uniformly to the child at the
target height whenever the target cell is nondegenerate. -/
theorem tendstoUniformly_dyadicCellChild
    (f : C(I, ℝ)) (t : I) (h : ℝ) (hh : 0 ≤ h)
    (hwidth : sInf (taggedCell f t h) < sSup (taggedCell f t h)) :
    TendstoUniformly
      (fun n u => if hlt : sInf (taggedCell f t (dyadicCeiling h n)) <
          sSup (taggedCell f t (dyadicCeiling h n)) then
        LISPowerLaw.subExcursion f (sInf (taggedCell f t (dyadicCeiling h n)))
          (sSup (taggedCell f t (dyadicCeiling h n))) hlt (dyadicCeiling h n) u
        else 0)
      (LISPowerLaw.subExcursion f (sInf (taggedCell f t h))
        (sSup (taggedCell f t h)) hwidth h) atTop := by
  let aSeq : ℕ → I := fun n => sInf (taggedCell f t (dyadicCeiling h n))
  let cSeq : ℕ → I := fun n => sSup (taggedCell f t (dyadicCeiling h n))
  have ha : Tendsto aSeq atTop (𝓝 (sInf (taggedCell f t h))) :=
    tendsto_sInf_taggedCell_dyadicCeiling f t h hh
  have hc : Tendsto cSeq atTop (𝓝 (sSup (taggedCell f t h))) :=
    tendsto_sSup_taggedCell_dyadicCeiling f t h hh
  have hheight : Tendsto (dyadicCeiling h) atTop (𝓝 h) := tendsto_dyadicCeiling h hh
  have hpositive : ∀ᶠ n : ℕ in atTop, aSeq n < cSeq n :=
    eventually_taggedCell_dyadicCeiling_nontrivial f t h hh hwidth
  simpa only [aSeq, cSeq] using
    tendstoUniformly_subExcursion_if_nontrivial f
      (sInf (taggedCell f t h)) (sSup (taggedCell f t h)) hwidth h
      aSeq cSeq (dyadicCeiling h) ha hc hheight hpositive
end LISPowerLaw.Proofs.StrongBranching

end
