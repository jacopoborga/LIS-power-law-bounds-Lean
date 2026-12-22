module

public import LISPowerLaw.Proofs.TagBranching.CellIntervals

/-! Right-continuity of the flattened outside data as the level decreases to an alive level. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- At an alive level, each coordinate of the outside path is right-continuous in the level. -/
theorem tendsto_outsidePath_from_above (e : C(I, ℝ)) (t u : I) (h : ℝ)
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    Tendsto (fun k : ℝ => (outside e t k).2.2 u)
      (𝓝[>] h) (𝓝 ((outside e t h).2.2 u)) := by
  have hlo := tendsto_cellLo_from_above e t h ht hh
  have hhi := tendsto_cellHi_from_above e t h ht hh
  by_cases hu : u ∈ cellOf e t h
  · have hbetween := (mem_cellOf_iff_between_endpoints ht hh).1 hu
    have hid : Tendsto (fun k : ℝ => k) (𝓝[>] h) (𝓝 h) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hlo_eventually : ∀ᶠ k : ℝ in 𝓝[>] h, cellLo e t k < (u : ℝ) :=
      hlo.eventually (Iio_mem_nhds hbetween.1)
    have hhi_eventually : ∀ᶠ k : ℝ in 𝓝[>] h, (u : ℝ) < cellHi e t k :=
      hhi.eventually (Ioi_mem_nhds hbetween.2)
    have hlevel_eventually : ∀ᶠ k : ℝ in 𝓝[>] h, h < k := by
      have hmem : ∀ᶠ k : ℝ in 𝓝[>] h, k ∈ Set.Ioi h := self_mem_nhdsWithin
      simpa only [Set.mem_Ioi] using hmem
    have halive_eventually : ∀ᶠ k : ℝ in 𝓝[>] h, k < e t :=
      hid.eventually (Iio_mem_nhds hh)
    have hcell_eventually : ∀ᶠ k : ℝ in 𝓝[>] h, u ∈ cellOf e t k := by
      filter_upwards [hlo_eventually, hhi_eventually, hlevel_eventually,
        halive_eventually] with k hklo hkhi hhk hke
      exact (mem_cellOf_iff_between_endpoints ht hke).2 ⟨hklo, hkhi⟩
    have heq : ∀ᶠ k : ℝ in 𝓝[>] h, (outside e t k).2.2 u = k := by
      filter_upwards [hcell_eventually] with k hk
      simp [outside, hk]
    have hout_h : (outside e t h).2.2 u = h := by simp [outside, hu]
    rw [hout_h]
    exact hid.congr' (heq.mono fun _ hk => hk.symm)
  · have hlevel_eventually : ∀ᶠ k : ℝ in 𝓝[>] h, h ≤ k :=
      (show ∀ᶠ k : ℝ in 𝓝[>] h, h < k from by
        have hmem : ∀ᶠ k : ℝ in 𝓝[>] h, k ∈ Set.Ioi h := self_mem_nhdsWithin
        simpa only [Set.mem_Ioi] using hmem).mono fun k hk => hk.le
    have heq : ∀ᶠ k : ℝ in 𝓝[>] h, (outside e t k).2.2 u = (outside e t h).2.2 u := by
      filter_upwards [hlevel_eventually] with k hhk
      have hsubset : cellOf e t k ⊆ cellOf e t h := cellOf_mono_level e t hhk
      have huk : u ∉ cellOf e t k := fun hmem => hu (hsubset hmem)
      simp [outside, hu, huk]
    have hconst : Tendsto (fun _ : ℝ => (outside e t h).2.2 u)
        (𝓝[>] h) (𝓝 ((outside e t h).2.2 u)) := tendsto_const_nhds
    exact hconst.congr' (heq.mono fun _ hk => hk.symm)

/-- The entire outside datum is right-continuous in the level, using the pointwise topology on
its path coordinate. -/
theorem tendsto_outside_from_above (e : C(I, ℝ)) (t : I) (h : ℝ)
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    Tendsto (fun k : ℝ => outside e t k) (𝓝[>] h) (𝓝 (outside e t h)) := by
  have hlo := tendsto_cellLo_from_above e t h ht hh
  have hhi := tendsto_cellHi_from_above e t h ht hh
  have hout : Tendsto (fun k : ℝ => (outside e t k).2.2)
      (𝓝[>] h) (𝓝 (outside e t h).2.2) := by
    apply tendsto_pi_nhds.2
    intro u
    exact tendsto_outsidePath_from_above e t u h ht hh
  exact hlo.prodMk_nhds (hhi.prodMk_nhds hout)

end LISPowerLaw.Proofs.TagBranching

end
