module

public import Mathlib
public import LISPowerLaw.Proofs.StrongBranching.DyadicApprox
public import LISPowerLaw.Proofs.StrongBranching.LiveTag
public import LISPowerLaw.Proofs.TagBranching.CellContinuity

/-! Points in a live level cell persist in sufficiently close dyadic ceiling cells. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.StrongBranching

/-- Every point of a tagged cell at an alive level remains in that tag's cell at all sufficiently
fine dyadic ceiling levels. -/
theorem eventually_mem_taggedCell_dyadicCeiling
    (f : C(I, ℝ)) (t x : I) (h : ℝ) (hh : 0 ≤ h)
    (ht : t ∈ Set.Ioo (0 : I) 1) (htag : h < f t)
    (hx : x ∈ taggedCell f t h) :
    ∀ᶠ n : ℕ in atTop, x ∈ taggedCell f t (dyadicCeiling h n) := by
  have hxCell : x ∈ TagBranching.cellOf f t h := by
    simpa [TagBranching.cellOf_eq_taggedCell] using hx
  have hunion := TagBranching.cellOf_eq_iUnion_strictIntermediateLevels f t h ht htag
  have hxUnion : x ∈ ⋃ k ∈ Set.Ioo h (f t), TagBranching.cellOf f t k := by
    rw [← hunion]
    exact hxCell
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hxUnion
  obtain ⟨hkI, hxk⟩ := Set.mem_iUnion.mp hk
  have hclose : ∀ᶠ n : ℕ in atTop, dyadicCeiling h n < k :=
    (tendsto_dyadicCeiling h hh).eventually (Iio_mem_nhds hkI.1)
  filter_upwards [hclose] with n hnk
  by_cases heq : dyadicCeiling h n = h
  · simpa [heq, TagBranching.cellOf_eq_taggedCell] using hxCell
  ·
    have hsubset : TagBranching.cellOf f t k ⊆
        TagBranching.cellOf f t (dyadicCeiling h n) :=
      TagBranching.cellOf_mono_level f t (le_of_lt hnk)
    have hmem : x ∈ TagBranching.cellOf f t (dyadicCeiling h n) := hsubset hxk
    simpa [TagBranching.cellOf_eq_taggedCell] using hmem

/-- A finite partition of live tags by their cells at height `h` is unchanged at all
sufficiently fine dyadic ceiling heights. -/
theorem eventually_dyadicCell_partition
    {k : ℕ} (f : C(I, ℝ)) (U : Fin k → I) (h : ℝ) (hh : 0 ≤ h)
    (J : Finset (Fin k)) (π : Fin k → Fin k)
    (hAlive : ∀ i ∈ J, U i ∈ Set.Ioo (0 : I) 1 ∧ h < f (U i))
    (hPartition : ∀ i ∈ J, ∀ j ∈ J,
      (U j ∈ taggedCell f (U i) h ↔ π i = π j)) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ J, ∀ j ∈ J,
      (U j ∈ taggedCell f (U i) (dyadicCeiling h n) ↔ π i = π j) := by
  apply J.eventually_all.2
  intro i hi
  apply J.eventually_all.2
  intro j hj
  by_cases hij : π i = π j
  · have hmem : U j ∈ taggedCell f (U i) h := (hPartition i hi j hj).2 hij
    exact (eventually_mem_taggedCell_dyadicCeiling f (U i) (U j) h hh
      (hAlive i hi).1 (hAlive i hi).2 hmem).mono fun n hn =>
        Iff.intro (fun _ => hij) (fun _ => hn)
  · have hnot : U j ∉ taggedCell f (U i) h := by
      intro hmem
      exact hij ((hPartition i hi j hj).1 hmem)
    filter_upwards [] with n
    constructor
    · intro hmem
      have hsubsetCell : TagBranching.cellOf f (U i) (dyadicCeiling h n) ⊆
          TagBranching.cellOf f (U i) h :=
        TagBranching.cellOf_mono_level f (U i) (dyadicCeiling_bounds h hh n).1
      have hsubset : taggedCell f (U i) (dyadicCeiling h n) ⊆ taggedCell f (U i) h := by
        simpa [TagBranching.cellOf_eq_taggedCell] using hsubsetCell
      exact False.elim (hnot (hsubset hmem))
    · intro heq
      exact False.elim (hij heq)

/-- The complete finite tag classification in BR1 is eventually preserved when the dyadic
ceiling decreases to an alive limiting height. -/
theorem eventually_dyadic_hAJ
    {k : ℕ} (f : C(I, ℝ)) (U : Fin k → I) (h : ℝ) (hh : 0 ≤ h)
    (J : Finset (Fin k)) (π : Fin k → Fin k)
    (hAlive : ∀ i : Fin k,
      (i ∈ J ↔ 0 < taggedFragmentLength f (U i) h))
    (hPartition : ∀ i ∈ J, ∀ j ∈ J,
      (U j ∈ taggedCell f (U i) h ↔ π i = π j)) :
    ∀ᶠ n : ℕ in atTop,
      (∀ i, i ∈ J ↔ 0 < taggedFragmentLength f (U i) (dyadicCeiling h n)) ∧
      (∀ i ∈ J, ∀ j ∈ J,
        (U j ∈ taggedCell f (U i) (dyadicCeiling h n) ↔ π i = π j)) := by
  have hliveStable (i : Fin k) : ∀ᶠ n : ℕ in atTop,
      (i ∈ J ↔ 0 < taggedFragmentLength f (U i) (dyadicCeiling h n)) := by
    filter_upwards [eventually_dyadic_liveTag_iff f (U i) h hh] with n hn
    exact (hAlive i).trans hn.symm
  have hAliveTags (i : Fin k) (hi : i ∈ J) :
      U i ∈ Set.Ioo (0 : I) 1 ∧ h < f (U i) :=
    (taggedFragmentLength_pos_iff f (U i) h).mp ((hAlive i).mp hi)
  have hparts := eventually_dyadicCell_partition f U h hh J π hAliveTags hPartition
  have hallLive : ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin k, i ∈ J ↔ 0 < taggedFragmentLength f (U i) (dyadicCeiling h n) := by
    simpa only [Finset.mem_univ, true_implies] using
      (Finset.univ.eventually_all.2 (fun i _ => hliveStable i))
  filter_upwards [hallLive, hparts] with n hlen hcell
  exact ⟨hlen, hcell⟩

end LISPowerLaw.Proofs.StrongBranching

end
