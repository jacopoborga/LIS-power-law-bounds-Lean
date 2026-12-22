module

public import LISPowerLaw.Proofs.Lamperti.Defs
public import LISPowerLaw.Frozen.D63_taggedFragmentLength
public import LISPowerLaw.Frozen.S76_taggedFragmentLength_antitone
public import LISPowerLaw.Proofs.TagBranching.CellIntervals

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- The tagged fragment length is a Lamperti path with `H = e t`. -/
theorem isLampertiPath_taggedFragmentLength (e : C(I, ℝ))
    (hpos : ∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < e u) (t : I)
    (ht : t ∈ Set.Ioo (0 : I) 1) :
    Lamperti.IsLampertiPath (taggedFragmentLength e t) (e t) := by
  let F := taggedFragmentLength e t
  have hlen (h : ℝ) (hh : h < e t) :
      F h = TagBranching.cellHi e t h - TagBranching.cellLo e t h := by
    have hwidth := TagBranching.cellLo_lt_cellHi_of_superlevel ht hh
    have hcell := TagBranching.cellOf_eq_Ioo_cellEndpoints ht hh
    change ((volume : Measure I) (taggedCell e t h)).toReal = _
    rw [← TagBranching.cellOf_eq_taggedCell, hcell, unitInterval.volume_Ioo]
    have hwidth' : sInf (TagBranching.cellOf e t h) < sSup (TagBranching.cellOf e t h) := by
      exact_mod_cast hwidth
    norm_num [ENNReal.toReal_ofReal, sub_nonneg.mpr hwidth.le]
  have hzero : F 0 = 1 := by
    have hc := TagBranching.cell_endpoints_zero_eq_unit e t ht hpos
    rw [hlen 0 (hpos t ht)]
    rw [hc.1, hc.2]
    norm_num
  refine ⟨?_, ?_, ?_, hzero, ?_, ?_⟩
  · exact hpos t ht
  · exact LISPowerLaw.taggedFragmentLength_antitone e t
  · intro h
    by_cases hh : h < e t
    · have htend := TagBranching.tendsto_cellLo_from_above e t h ht hh
      have htend' := TagBranching.tendsto_cellHi_from_above e t h ht hh
      have hlenlim : Tendsto F (𝓝[>] h) (𝓝 (F h)) := by
        have hsub := htend'.sub htend
        have heq : (fun x => F x) =ᶠ[𝓝[>] h]
            (fun x => TagBranching.cellHi e t x - TagBranching.cellLo e t x) := by
          filter_upwards [Ioo_mem_nhdsGT hh] with x hx
          exact hlen x hx.2
        have hsub' : Tendsto
            (fun x => TagBranching.cellHi e t x - TagBranching.cellLo e t x)
            (𝓝[>] h) (𝓝 (F h)) := by
          simpa only [← hlen h hh] using hsub
        exact Tendsto.congr' heq.symm hsub'
      exact (continuousWithinAt_Ioi_iff_Ici).mp hlenlim
    · have hzero' : F h = 0 := by
        have hempty : LISPowerLaw.taggedCell e t h = ∅ := by
          apply connectedComponentIn_eq_empty
          intro hx
          exact (not_lt_of_ge (le_of_not_gt hh)) hx.2
        change ((volume : Measure I) (taggedCell e t h)).toReal = 0
        rw [hempty]
        simp
      have hzero_on : ∀ x ∈ Set.Ici h, F x = 0 := by
        intro x hx
        have hempty : LISPowerLaw.taggedCell e t x = ∅ := by
          apply connectedComponentIn_eq_empty
          intro hy
          exact (not_lt_of_ge (le_trans (le_of_not_gt hh) hx)) hy.2
        change ((volume : Measure I) (taggedCell e t x)).toReal = 0
        rw [hempty]
        simp
      change Tendsto F (𝓝[≥] h) (𝓝 (F h))
      rw [hzero']
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hzero_on x hx).symm
  · intro h
    exact ENNReal.toReal_nonneg
  · intro h hh
    change 0 < F h ↔ h < e t
    constructor
    · intro hFpos
      by_contra hnot
      have hempty : LISPowerLaw.Proofs.TagBranching.cellOf e t h = ∅ :=
        LISPowerLaw.Proofs.TagBranching.cellOf_eq_empty_of_not_superlevel (Or.inr (le_of_not_gt hnot))
      have hFzero : F h = 0 := by
        change taggedFragmentLength e t h = 0
        unfold taggedFragmentLength
        rw [← TagBranching.cellOf_eq_taggedCell, hempty]
        simp
      rw [hFzero] at hFpos
      exact (lt_irrefl 0) hFpos
    · intro hlt
      have htag : h < e t := hlt
      have hwidth := TagBranching.cellLo_lt_cellHi_of_superlevel ht htag
      rw [hlen h htag]
      linarith

end LISPowerLaw.Proofs.TaggedLaw

end
