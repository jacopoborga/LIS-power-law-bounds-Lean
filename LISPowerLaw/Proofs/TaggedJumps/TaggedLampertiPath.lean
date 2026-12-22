module

public import LISPowerLaw.Proofs.TaggedJumps.JumpGeometry
public import LISPowerLaw.Proofs.Lamperti.Defs
public import LISPowerLaw.Frozen.S76_taggedFragmentLength_antitone

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.TaggedJumps

open LISPowerLaw.Proofs.Lamperti

/-- Tagged cells are order connected because they are connected components of an open subset of
the interval. -/
theorem taggedCell_ordConnected (e : C(I, ℝ)) (t : I) (h : ℝ) :
    (taggedCell e t h).OrdConnected := by
  apply isPreconnected_iff_ordConnected.mp
  change IsPreconnected (connectedComponentIn (excursionFragment e h) t)
  exact isPreconnected_connectedComponentIn

/-- The tagged cell at level `h` is the increasing union of the tagged cells at levels
`h + 1/(n+1)`. -/
theorem taggedCell_eq_iUnion_rationalApproach (e : C(I, ℝ)) (t : I) (h : ℝ) :
    taggedCell e t h = ⋃ n : ℕ, taggedCell e t (h + 1 / ((n : ℝ) + 1)) := by
  apply Set.Subset.antisymm
  · intro x hx
    have htCell : t ∈ taggedCell e t h := by
      have hcellNonempty : (taggedCell e t h).Nonempty := ⟨x, hx⟩
      change (connectedComponentIn (excursionFragment e h) t).Nonempty at hcellNonempty
      have htFrag := connectedComponentIn_nonempty_iff.mp hcellNonempty
      change t ∈ connectedComponentIn (excursionFragment e h) t
      exact mem_connectedComponentIn htFrag
    have hseg : Set.uIcc t x ⊆ excursionFragment e h := by
      intro y hy
      have hycell : y ∈ taggedCell e t h :=
        (taggedCell_ordConnected e t h).uIcc_subset htCell hx hy
      exact connectedComponentIn_subset _ _ hycell
    obtain ⟨y, hy, hmin⟩ := isCompact_uIcc.exists_isMinOn
      Set.nonempty_uIcc e.continuous.continuousOn
    have hyF := hseg hy
    let h' := (h + e y) / 2
    have hh' : h < h' := by dsimp [h']; linarith [hyF.2]
    have h'y : h' < e y := by dsimp [h']; linarith [hyF.2]
    have hseg' : Set.uIcc t x ⊆ excursionFragment e h' := by
      intro z hz
      have hzF := hseg hz
      exact ⟨hzF.1, lt_of_lt_of_le h'y (hmin hz)⟩
    have hx' : x ∈ taggedCell e t h' := by
      change x ∈ connectedComponentIn (excursionFragment e h') t
      exact isPreconnected_uIcc.subset_connectedComponentIn
        (x := t) (F := excursionFragment e h') Set.left_mem_uIcc hseg' Set.right_mem_uIcc
    have hseq : Tendsto (fun n : ℕ => h + 1 / ((n : ℝ) + 1)) atTop (𝓝 h) := by
      have hdiv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero] using (tendsto_const_nhds (x := h)).add hdiv
    obtain ⟨n, hn⟩ := (hseq.eventually (gt_mem_nhds hh')).exists
    have hlevel : h + 1 / ((n : ℝ) + 1) < h' := by simpa using hn
    have hsub : taggedCell e t h' ⊆ taggedCell e t (h + 1 / ((n : ℝ) + 1)) :=
      taggedCell_antitone e t hlevel.le
    exact Set.mem_iUnion.2 ⟨n, hsub hx'⟩
  · intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact taggedCell_antitone e t (le_add_of_nonneg_right (by positivity)) hn

/-- Tagged fragment length is right continuous in the height parameter. -/
theorem taggedFragmentLength_rightCont (e : C(I, ℝ)) (t : I) (h : ℝ) :
    ContinuousWithinAt (taggedFragmentLength e t) (Set.Ici h) h := by
  let cells : ℕ → Set I := fun n => taggedCell e t (h + 1 / ((n : ℝ) + 1))
  have hmono : Monotone cells := by
    intro m n hmn
    apply taggedCell_antitone e t
    have hden : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      exact_mod_cast (Nat.add_le_add_right hmn 1)
    have hfrac : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity) hden
    linarith
  have hmeasure := tendsto_measure_iUnion_atTop (μ := (volume : Measure I)) hmono
  have hunion : (⋃ n, cells n) = taggedCell e t h := by
    rw [← taggedCell_eq_iUnion_rationalApproach e t h]
  rw [hunion] at hmeasure
  have hreal : Tendsto (fun n => (volume (cells n)).toReal) atTop
      (𝓝 ((volume (taggedCell e t h)).toReal)) :=
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hmeasure
  have hreal' : Tendsto (fun n : ℕ => taggedFragmentLength e t (h + 1 / ((n : ℝ) + 1)))
      atTop (𝓝 (taggedFragmentLength e t h)) := by
    simpa [taggedFragmentLength, cells] using hreal
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hev := hreal'.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨n, hn⟩ := hev.exists
  let δ := 1 / ((n : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro y hy0 hdist
  have hyh : y < h + δ := by
    have hsub : y - h < δ := by
      simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy0)] using hdist
    linarith
  have hFle : taggedFragmentLength e t y ≤ taggedFragmentLength e t h :=
    taggedFragmentLength_antitone e t hy0
  have hFge : taggedFragmentLength e t (h + δ) ≤ taggedFragmentLength e t y :=
    taggedFragmentLength_antitone e t (le_of_lt hyh)
  have hclose : dist (taggedFragmentLength e t (h + δ)) (taggedFragmentLength e t h) < ε := by
    simpa [δ] using hn
  have hupper : taggedFragmentLength e t (h + δ) ≤ taggedFragmentLength e t h :=
    hFge.trans hFle
  have hlow : taggedFragmentLength e t h - ε < taggedFragmentLength e t y := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hupper)] at hclose
    linarith
  have hup : taggedFragmentLength e t y - taggedFragmentLength e t h ≤ 0 := sub_nonpos.mpr hFle
  exact (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- The tagged fragment lengths form a Lamperti path whenever the path is positive in the
interior and the tag is interior. -/
theorem taggedFragmentLength_isLampertiPath
    (e : C(I, ℝ)) (t : I)
    (hpos : ∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < e u)
    (ht : t ∈ Set.Ioo (0 : I) 1) :
    IsLampertiPath (fun r => taggedFragmentLength e t r) (e t) := by
  refine ⟨hpos t ht, taggedFragmentLength_antitone e t,
    taggedFragmentLength_rightCont e t, ?_, ?_, ?_⟩
  · have hcell : taggedCell e t 0 = Set.Ioo (0 : I) 1 := by
      apply Set.Subset.antisymm
      · intro x hx
        exact (connectedComponentIn_subset _ _ hx).1
      · intro x hx
        have hseg : Set.uIcc t x ⊆ excursionFragment e 0 := by
          intro y hy
          have hyI : y ∈ Set.Ioo (0 : I) 1 := by
            rcases le_total t x with htx | hxt
            · rw [Set.uIcc_of_le htx] at hy
              exact ⟨lt_of_lt_of_le ht.1 hy.1, lt_of_le_of_lt hy.2 hx.2⟩
            · have hy' : y ∈ Set.Icc x t := by
                have hycomm : y ∈ Set.uIcc x t := by
                  simpa only [Set.uIcc_comm] using hy
                simpa only [Set.uIcc_of_le hxt] using hycomm
              exact ⟨lt_of_lt_of_le hx.1 hy'.1, lt_of_le_of_lt hy'.2 ht.2⟩
          exact ⟨hyI, hpos y hyI⟩
        change x ∈ connectedComponentIn (excursionFragment e 0) t
        exact isPreconnected_uIcc.subset_connectedComponentIn
          (x := t) (F := excursionFragment e 0) Set.left_mem_uIcc hseg Set.right_mem_uIcc
    simp [taggedFragmentLength, hcell, unitInterval.volume_Ioo]
  · intro h
    exact ENNReal.toReal_nonneg
  · intro h hh
    constructor
    · intro hlen
      have htcell := mem_taggedCell_of_taggedFragmentLength_pos e t h hlen
      exact (connectedComponentIn_subset _ _ htcell).2
    · intro hhe
      have htFrag : t ∈ excursionFragment e h := ⟨ht, hhe⟩
      have htcell : t ∈ taggedCell e t h := by
        change t ∈ connectedComponentIn (excursionFragment e h) t
        exact mem_connectedComponentIn htFrag
      have hopen := isOpen_taggedCell e t h
      have hn := hopen.mem_nhds htcell
      obtain ⟨a, b, htI, hI⟩ :=
        (mem_nhds_iff_exists_Ioo_subset' ⟨0, ht.1⟩ ⟨1, ht.2⟩).mp hn
      have hvolI : 0 < volume (Set.Ioo a b) := by
        rw [unitInterval.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_trans htI.1 htI.2))
      have hvol : 0 < volume (taggedCell e t h) := lt_of_lt_of_le hvolI (measure_mono hI)
      exact ENNReal.toReal_pos hvol.ne' (measure_ne_top _ _)

end LISPowerLaw.Proofs.TaggedJumps

end
