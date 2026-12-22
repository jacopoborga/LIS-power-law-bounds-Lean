module

public import Mathlib
public import LISPowerLaw.Frozen.D101_branchingPast
public import LISPowerLaw.Proofs.StrongBranching.DyadicApprox

/-! A cell at a real level is recovered as the union of its rational probes immediately above. -/

@[expose] public section

namespace LISPowerLaw.Proofs.StrongBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- Membership in a tagged cell is equivalent to the interval between the tag and point staying
strictly above the level and inside the excursion interval. -/
theorem mem_taggedCell_iff_segment (f : C(I, ℝ)) (t x : I) (h : ℝ) :
    x ∈ taggedCell f t h ↔ Set.uIcc t x ⊆ excursionFragment f h := by
  constructor
  · intro hx
    have hpre : IsPreconnected (taggedCell f t h) := isPreconnected_connectedComponentIn
    have hord : (taggedCell f t h).OrdConnected := isPreconnected_iff_ordConnected.mp hpre
    have htF : t ∈ excursionFragment f h := by
      have hne : (taggedCell f t h).Nonempty := ⟨x, hx⟩
      exact connectedComponentIn_nonempty_iff.mp hne
    have ht : t ∈ taggedCell f t h := mem_connectedComponentIn htF
    exact (hord.uIcc_subset ht hx).trans (connectedComponentIn_subset _ _)
  · intro hsub
    exact isPreconnected_uIcc.subset_connectedComponentIn
      (x := t) (F := excursionFragment f h) Set.left_mem_uIcc hsub Set.right_mem_uIcc

/-- Tagged cells shrink as the level rises. -/
theorem taggedCell_antitone (f : C(I, ℝ)) (t : I) :
    Antitone (taggedCell f t) := by
  intro h₁ h₂ h12 x hx
  apply mem_taggedCell_iff_segment f t x h₁ |>.2
  intro y hy
  have hy' := (mem_taggedCell_iff_segment f t x h₂).1 hx hy
  exact ⟨hy'.1, lt_of_le_of_lt h12 hy'.2⟩

/-- A tagged cell is the union of all its rational-level cells strictly above the current level. -/
theorem taggedCell_eq_iUnion_ratAbove (f : C(I, ℝ)) (t : I) (h : ℝ) :
    taggedCell f t h = ⋃ q : ℚ,
      if h < (q : ℝ) then taggedCell f t (q : ℝ) else ∅ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ite_empty_right]
  constructor
  · intro hx
    have hsegment := (mem_taggedCell_iff_segment f t x h).1 hx
    have hcompact : IsCompact (Set.uIcc t x) := isCompact_uIcc
    have hnonempty : (Set.uIcc t x).Nonempty := ⟨t, Set.left_mem_uIcc⟩
    obtain ⟨m, hm, hmin⟩ :=
      hcompact.exists_isMinOn hnonempty f.continuous.continuousOn
    have hhm : h < f m := (hsegment hm).2
    obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hhm
    have hqsegment : Set.uIcc t x ⊆ excursionFragment f (q : ℝ) := by
      intro y hy
      have hyh := hsegment hy
      have hminy := hmin hy
      exact ⟨hyh.1, lt_of_lt_of_le hqhi hminy⟩
    have hxq : x ∈ taggedCell f t (q : ℝ) :=
      (mem_taggedCell_iff_segment f t x (q : ℝ)).2 hqsegment
    exact ⟨q, hqlo, hxq⟩
  · rintro ⟨q, hq, hxq⟩
    exact (taggedCell_antitone f t) hq.le hxq

/-- The cells at the dyadic ceilings of a height increase to the cell at that height. -/
theorem taggedCell_eq_iUnion_dyadicCeiling (f : C(I, ℝ)) (t : I) (h : ℝ)
    (hh : 0 ≤ h) :
    taggedCell f t h = ⋃ n : ℕ, taggedCell f t (dyadicCeiling h n) := by
  ext x
  constructor
  · intro hx
    rw [taggedCell_eq_iUnion_ratAbove] at hx
    simp only [Set.mem_iUnion, Set.mem_ite_empty_right] at hx
    obtain ⟨q, hq, hxq⟩ := hx
    have hconv := tendsto_dyadicCeiling h hh
    have hev : ∀ᶠ n : ℕ in atTop, dyadicCeiling h n < (q : ℝ) :=
      hconv.eventually (Iio_mem_nhds hq)
    obtain ⟨n, hn⟩ := hev.exists
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    exact (taggedCell_antitone f t hn.le) hxq
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨n, hx⟩
    have hle := (dyadicCeiling_bounds h hh n).1
    exact (taggedCell_antitone f t hle) hx

/-- Successive dyadic ceiling cells are nested in the increasing direction. -/
theorem taggedCell_dyadicCeiling_mono (f : C(I, ℝ)) (t : I) (h : ℝ)
    (n : ℕ) :
    taggedCell f t (dyadicCeiling h n) ⊆
      taggedCell f t (dyadicCeiling h (n + 1)) := by
  exact taggedCell_antitone f t (dyadicCeiling_succ_le h n)

/-- The left endpoint of a cell at dyadic ceilings converges to the left endpoint at the target
height. -/
theorem tendsto_sInf_taggedCell_dyadicCeiling (f : C(I, ℝ)) (t : I) (h : ℝ)
    (hh : 0 ≤ h) :
    Tendsto (fun n => sInf (taggedCell f t (dyadicCeiling h n))) atTop
      (𝓝 (sInf (taggedCell f t h))) := by
  rw [taggedCell_eq_iUnion_dyadicCeiling f t h hh, sInf_iUnion]
  apply tendsto_atTop_ciInf
  · intro n m hnm
    have hsubset : taggedCell f t (dyadicCeiling h n) ⊆
        taggedCell f t (dyadicCeiling h m) := by
      induction hnm with
      | refl => exact Set.Subset.rfl
      | @step m _ ih =>
        exact ih.trans (taggedCell_dyadicCeiling_mono f t h m)
    exact sInf_le_sInf hsubset
  · exact OrderBot.bddBelow _

/-- The right endpoint of a cell at dyadic ceilings converges to the right endpoint at the target
height. -/
theorem tendsto_sSup_taggedCell_dyadicCeiling (f : C(I, ℝ)) (t : I) (h : ℝ)
    (hh : 0 ≤ h) :
    Tendsto (fun n => sSup (taggedCell f t (dyadicCeiling h n))) atTop
      (𝓝 (sSup (taggedCell f t h))) := by
  rw [taggedCell_eq_iUnion_dyadicCeiling f t h hh, sSup_iUnion]
  apply tendsto_atTop_ciSup
  · intro n m hnm
    have hsubset : taggedCell f t (dyadicCeiling h n) ⊆
        taggedCell f t (dyadicCeiling h m) := by
      induction hnm with
      | refl => exact Set.Subset.rfl
      | @step m _ ih =>
        exact ih.trans (taggedCell_dyadicCeiling_mono f t h m)
    exact sSup_le_sSup hsubset
  · exact OrderTop.bddAbove _
/-- A nondegenerate target cell has nondegenerate cells at all sufficiently fine dyadic ceilings. -/
theorem eventually_taggedCell_dyadicCeiling_nontrivial (f : C(I, ℝ)) (t : I)
    (h : ℝ) (hh : 0 ≤ h)
    (hwidth : sInf (taggedCell f t h) < sSup (taggedCell f t h)) :
    ∀ᶠ n : ℕ in atTop,
      sInf (taggedCell f t (dyadicCeiling h n)) <
        sSup (taggedCell f t (dyadicCeiling h n)) := by
  have hwidthR : ((sInf (taggedCell f t h) : I) : ℝ) <
      ((sSup (taggedCell f t h) : I) : ℝ) := by exact_mod_cast hwidth
  have hslo : 0 ≤ ((sInf (taggedCell f t h) : I) : ℝ) :=
    (sInf (taggedCell f t h)).property.1
  have hshi : ((sSup (taggedCell f t h) : I) : ℝ) ≤ 1 :=
    (sSup (taggedCell f t h)).property.2
  let m : I := ⟨(((sInf (taggedCell f t h) : I) : ℝ) +
      ((sSup (taggedCell f t h) : I) : ℝ)) / 2, by
    constructor <;> linarith⟩
  have hlo : sInf (taggedCell f t h) < m := by
    change ((sInf (taggedCell f t h) : I) : ℝ) < (m : ℝ)
    dsimp [m]
    linarith [hwidthR]
  have hhi : m < sSup (taggedCell f t h) := by
    change (m : ℝ) < ((sSup (taggedCell f t h) : I) : ℝ)
    dsimp [m]
    linarith [hwidthR]
  have hleft : ∀ᶠ n : ℕ in atTop,
      sInf (taggedCell f t (dyadicCeiling h n)) < m :=
    (tendsto_sInf_taggedCell_dyadicCeiling f t h hh).eventually
      (Iio_mem_nhds hlo)
  have hright : ∀ᶠ n : ℕ in atTop,
      m < sSup (taggedCell f t (dyadicCeiling h n)) :=
    (tendsto_sSup_taggedCell_dyadicCeiling f t h hh).eventually
      (Ioi_mem_nhds hhi)
  filter_upwards [hleft, hright] with n hnlo hnhi
  exact hnlo.trans hnhi

end LISPowerLaw.Proofs.StrongBranching

end
