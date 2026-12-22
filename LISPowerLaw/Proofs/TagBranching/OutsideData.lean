module

public import LISPowerLaw.Proofs.TagBranching.CellContinuity

/-! Deterministic recovery of the one-tag past observations from the outside data. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- The path clipped at a fixed level, as a continuous path. -/
noncomputable def clippedPath (e : C(I, ℝ)) (h : ℝ) : C(I, ℝ) where
  toFun u := min (e u) h
  continuous_toFun := continuous_min.comp (e.continuous.prodMk continuous_const)

/-- Flattening the tagged cell at height `h` and then clipping at `h` recovers the clipped
original path. -/
theorem clipped_outside_path_eq (e : C(I, ℝ)) (t : I) (h : ℝ) :
    (fun u : I => min ((outside e t h).2.2 u) h) = fun u => min (e u) h := by
  funext u
  by_cases hu : u ∈ cellOf e t h
  · have hlevel : h < e u := (cellOf_subset_superlevel e t h hu).2
    simp [outside, hu, min_eq_right (le_of_lt hlevel)]
  · simp [outside, hu]

/-- A level cell strictly below the clipping height is determined by the clipped path. -/
theorem cellOf_clippedPath_eq_of_lt (e : C(I, ℝ)) (t : I) {q h : ℝ} (hq : q < h) :
    cellOf (clippedPath e h) t q = cellOf e t q := by
  change connectedComponentIn
      {u : I | u ∈ Set.Ioo (0 : I) 1 ∧ q < min (e u) h} t =
    connectedComponentIn {u : I | u ∈ Set.Ioo (0 : I) 1 ∧ q < e u} t
  congr 1
  ext u
  simp [hq, lt_min_iff]

/-- A point selected from the outside interval without using the original tag. -/
noncomputable def outsideAnchor (x : ℝ × ℝ × (I → ℝ)) : I :=
  Set.projIcc 0 1 zero_le_one ((x.1 + x.2.1) / 2)

/-- The midpoint of an active cell's endpoints is in the cell. -/
theorem outsideAnchor_mem_cellOf (e : C(I, ℝ)) (t : I) (h : ℝ)
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    outsideAnchor (outside e t h) ∈ cellOf e t h := by
  let m := outsideAnchor (outside e t h)
  have hlo0 : 0 ≤ cellLo e t h := by
    change (0 : ℝ) ≤ ((sInf (cellOf e t h) : I) : ℝ)
    exact_mod_cast (bot_le : (0 : I) ≤ sInf (cellOf e t h))
  have hhi1 : cellHi e t h ≤ 1 := by
    change ((sSup (cellOf e t h) : I) : ℝ) ≤ 1
    exact_mod_cast (le_top : sSup (cellOf e t h) ≤ (1 : I))
  have hwidth : cellLo e t h < cellHi e t h :=
    cellLo_lt_cellHi_of_superlevel ht hh
  have hmarg : (m : ℝ) = (cellLo e t h + cellHi e t h) / 2 := by
    change (Set.projIcc 0 1 zero_le_one
      ((cellLo e t h + cellHi e t h) / 2) : ℝ) = _
    rw [Set.projIcc_of_mem zero_le_one]
    constructor <;> linarith
  have hmlo : cellLo e t h < (m : ℝ) := by rw [hmarg]; linarith
  have hmhi : (m : ℝ) < cellHi e t h := by rw [hmarg]; linarith
  exact mem_cellOf_between_endpoints ht hh hmlo hmhi

/-- Every lower-level cell containing the tag can be recovered from the clipped path and the
outside interval endpoints. -/
theorem cellOf_outsideAnchor_clipped_eq (e : C(I, ℝ)) (t : I) (h q : ℝ)
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) (hq : q < h) :
    cellOf (clippedPath e h) (outsideAnchor (outside e t h)) q = cellOf e t q := by
  let m := outsideAnchor (outside e t h)
  have hm : m ∈ cellOf e t h := outsideAnchor_mem_cellOf e t h ht hh
  have hmLower : m ∈ cellOf e t q :=
    cellOf_mono_level e t (le_of_lt hq) hm
  have hcomponents : cellOf e t q = cellOf e m q := by
    change connectedComponentIn
      {u : I | u ∈ Set.Ioo (0 : I) 1 ∧ q < e u} t =
      connectedComponentIn {u : I | u ∈ Set.Ioo (0 : I) 1 ∧ q < e u} m
    exact connectedComponentIn_eq hmLower
  rw [cellOf_clippedPath_eq_of_lt e m hq]
  exact hcomponents.symm
end LISPowerLaw.Proofs.TagBranching

end
