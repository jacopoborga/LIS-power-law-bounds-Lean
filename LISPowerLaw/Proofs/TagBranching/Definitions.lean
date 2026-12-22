module

public import Mathlib
public import LISPowerLaw.Frozen.D11_IsBrownianExcursion
public import LISPowerLaw.Frozen.D62_taggedCell
public import LISPowerLaw.Frozen.D81_subExcursion

/-! Definitions for the one-tag branching decomposition. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- Component of `{u ∈ (0,1) : h < e u}` containing `t` (package-2 `taggedCell`, unfolded). -/
noncomputable def cellOf (e : C(I, ℝ)) (t : I) (h : ℝ) : Set I :=
  connectedComponentIn {u : I | u ∈ Set.Ioo (0 : I) 1 ∧ h < e u} t

noncomputable def cellLo (e : C(I, ℝ)) (t : I) (h : ℝ) : ℝ :=
  ((sInf (cellOf e t h) : I) : ℝ)

noncomputable def cellHi (e : C(I, ℝ)) (t : I) (h : ℝ) : ℝ :=
  ((sSup (cellOf e t h) : I) : ℝ)

/-- Rescaled sub-excursion above `h` on the cell of `t`. -/
noncomputable def childPath (e : C(I, ℝ)) (t : I) (h : ℝ) : I → ℝ :=
  fun u => (e (Set.projIcc 0 1 zero_le_one
    ((1 - (u : ℝ)) * cellLo e t h + u * cellHi e t h)) - h) /
    Real.sqrt (cellHi e t h - cellLo e t h)

/-- Rescaled tag. -/
noncomputable def childTag (e : C(I, ℝ)) (t : I) (h : ℝ) : I :=
  Set.projIcc 0 1 zero_le_one
    (((t : ℝ) - cellLo e t h) / (cellHi e t h - cellLo e t h))

open Classical in
/-- Outside data: cell endpoints and the path with the cell flattened to `h`. -/
noncomputable def outside (e : C(I, ℝ)) (t : I) (h : ℝ) : ℝ × ℝ × (I → ℝ) :=
  (cellLo e t h, cellHi e t h, fun u => if u ∈ cellOf e t h then h else e u)

/-- The path-only one-tag past below `h ≥ 0`. -/
@[reducible] noncomputable def oneTagPast {Ω : Type*} (e : Ω → C(I, ℝ)) (U : Ω → I)
    (h : Set.Ici (0 : ℝ)) : MeasurableSpace Ω :=
  MeasurableSpace.comap
    (fun ω => ((fun t : I => min (e ω t) (h : ℝ)),
      (fun q : Set.Ici (0 : ℚ) =>
        (sInf (cellOf (e ω) (U ω) (min ((q : ℚ) : ℝ) (h : ℝ))),
          sSup (cellOf (e ω) (U ω) (min ((q : ℚ) : ℝ) (h : ℝ)))))))
    inferInstance

theorem cellOf_eq_taggedCell (e : C(I, ℝ)) (t : I) (h : ℝ) :
    cellOf e t h = LISPowerLaw.taggedCell e t h := by
  rfl

end LISPowerLaw.Proofs.TagBranching

end
