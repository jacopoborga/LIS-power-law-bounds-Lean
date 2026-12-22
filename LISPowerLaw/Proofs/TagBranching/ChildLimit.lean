module

public import LISPowerLaw.Proofs.TagBranching.CellContinuity
public import LISPowerLaw.Proofs.TagBranching.InteriorPositivity

/-! Pointwise convergence of the rescaled child to the original path as its level decreases. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- At an alive level, the child path at a nearby higher level converges pointwise to the child
path at the level itself. -/
theorem tendsto_childPath_from_above (e : C(I, ℝ)) (t u : I) (h : ℝ)
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    Tendsto (fun k : ℝ => childPath e t k u) (𝓝[>] h) (𝓝 (childPath e t h u)) := by
  have hLo := tendsto_cellLo_from_above e t h ht hh
  have hHi := tendsto_cellHi_from_above e t h ht hh
  have harg1 : Tendsto
      (fun k : ℝ => (1 - (u : ℝ)) * cellLo e t k) (𝓝[>] h)
      (𝓝 ((1 - (u : ℝ)) * cellLo e t h)) := by
    simpa using tendsto_const_nhds.mul hLo
  have harg2 : Tendsto
      (fun k : ℝ => (u : ℝ) * cellHi e t k) (𝓝[>] h)
      (𝓝 ((u : ℝ) * cellHi e t h)) := by
    simpa using tendsto_const_nhds.mul hHi
  have harg : Tendsto
      (fun k : ℝ => (1 - (u : ℝ)) * cellLo e t k + (u : ℝ) * cellHi e t k)
      (𝓝[>] h)
      (𝓝 ((1 - (u : ℝ)) * cellLo e t h + (u : ℝ) * cellHi e t h)) := by
    simpa using harg1.add harg2
  let proj : ℝ → I := Set.projIcc 0 1 zero_le_one
  have hprojLip : LipschitzWith 1 proj := LipschitzWith.projIcc zero_le_one
  have hprojT := hprojLip.continuous.continuousAt.tendsto.comp harg
  have hpath := e.continuous.continuousAt.tendsto.comp hprojT
  have hparam : Tendsto (fun k : ℝ => k) (𝓝[>] h) (𝓝 h) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto
      (fun k : ℝ => e (proj ((1 - (u : ℝ)) * cellLo e t k +
        u * cellHi e t k)) - k) (𝓝[>] h)
      (𝓝 (e (proj ((1 - (u : ℝ)) * cellLo e t h +
        u * cellHi e t h)) - h)) := by
    exact hpath.sub hparam
  have hgap : Tendsto (fun k : ℝ => cellHi e t k - cellLo e t k)
      (𝓝[>] h) (𝓝 (cellHi e t h - cellLo e t h)) := by
    exact hHi.sub hLo
  have hdenom : Tendsto (fun k : ℝ => Real.sqrt (cellHi e t k - cellLo e t k))
      (𝓝[>] h) (𝓝 (Real.sqrt (cellHi e t h - cellLo e t h))) := hgap.sqrt
  have hwidth : cellLo e t h < cellHi e t h :=
    cellLo_lt_cellHi_of_superlevel ht hh
  have hsqrt : Real.sqrt (cellHi e t h - cellLo e t h) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (sub_pos.mpr hwidth))
  have hquot := hnum.div hdenom hsqrt
  have hquot' : Tendsto (fun k : ℝ =>
      (e (proj ((1 - (u : ℝ)) * cellLo e t k +
        u * cellHi e t k)) - k) /
        Real.sqrt (cellHi e t k - cellLo e t k)) (𝓝[>] h)
      (𝓝 ((e (proj ((1 - (u : ℝ)) * cellLo e t h +
        u * cellHi e t h)) - h) /
        Real.sqrt (cellHi e t h - cellLo e t h))) := by
    exact hquot
  have heq : (fun k : ℝ => childPath e t k u) = fun k =>
      (e (proj ((1 - (u : ℝ)) * cellLo e t k + u * cellHi e t k)) - k) /
        Real.sqrt (cellHi e t k - cellLo e t k) := by
    funext k
    simp [childPath, proj]
  rw [heq]
  exact hquot'

/-- At an alive level, the rescaled tag at a nearby higher level converges to the tag at the
level itself. -/
theorem tendsto_childTag_from_above (e : C(I, ℝ)) (t : I) (h : ℝ)
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    Tendsto (fun k : ℝ => childTag e t k) (𝓝[>] h) (𝓝 (childTag e t h)) := by
  have hLo := tendsto_cellLo_from_above e t h ht hh
  have hHi := tendsto_cellHi_from_above e t h ht hh
  have hgap : Tendsto (fun k : ℝ => cellHi e t k - cellLo e t k)
      (𝓝[>] h) (𝓝 (cellHi e t h - cellLo e t h)) := hHi.sub hLo
  have hnum : Tendsto (fun k : ℝ => (t : ℝ) - cellLo e t k)
      (𝓝[>] h) (𝓝 ((t : ℝ) - cellLo e t h)) := by
    simpa using tendsto_const_nhds.sub hLo
  have hwidth : cellLo e t h < cellHi e t h :=
    cellLo_lt_cellHi_of_superlevel ht hh
  have hgap0 : cellHi e t h - cellLo e t h ≠ 0 :=
    ne_of_gt (sub_pos.mpr hwidth)
  have hratio := hnum.div hgap hgap0
  let proj : ℝ → I := Set.projIcc 0 1 zero_le_one
  have hprojLip : LipschitzWith 1 proj := LipschitzWith.projIcc zero_le_one
  have hprojT := hprojLip.continuous.continuousAt.tendsto.comp hratio
  have heq : (fun k : ℝ => childTag e t k) = fun k =>
      proj ((t - cellLo e t k) / (cellHi e t k - cellLo e t k)) := by
    funext k
    rfl
  rw [heq]
  have hprojlim : proj ((t - cellLo e t h) /
      (cellHi e t h - cellLo e t h)) = childTag e t h := rfl
  have hprojT' := by
    simpa only [Function.comp_def] using hprojT
  rw [hprojlim] at hprojT'
  exact hprojT'

/-- The child path and tag converge jointly when an alive level is approached from above. -/
theorem tendsto_childPair_from_above (e : C(I, ℝ)) (t : I) (h : ℝ)
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    Tendsto (fun k : ℝ => (childPath e t k, childTag e t k))
      (𝓝[>] h) (𝓝 (childPath e t h, childTag e t h)) := by
  have hpath : Tendsto (fun k : ℝ => childPath e t k) (𝓝[>] h)
      (𝓝 (childPath e t h)) := by
    apply tendsto_pi_nhds.2
    intro u
    exact tendsto_childPath_from_above e t u h ht hh
  exact hpath.prodMk_nhds (tendsto_childTag_from_above e t h ht hh)
end LISPowerLaw.Proofs.TagBranching

end
