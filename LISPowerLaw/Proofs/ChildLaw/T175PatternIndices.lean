module

public import Mathlib
public import LISPowerLaw.Proofs.LowerBoundCells.T172
public import LISPowerLaw.Proofs.ChildLaw.T175Patterns
public import LISPowerLaw.Proofs.ChildLaw.T175PatternPartition

@[expose] public section

namespace LISPowerLaw.Proofs.ChildLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- Sample indices in the positive split piece, stored as a finite set. -/
noncomputable def positiveSplitTagSampleIndices {n : ℕ}
    (U : Fin (n + 1) → I) (f : C(I, ℝ)) (s : ℕ → Sign)
    (δ : Set.Ioi (0 : ℝ)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i =>
    U i.succ ∈ positiveSplitTagPiece f s (U 0) δ

/-- Sample indices in the sibling split piece, stored as a finite set. -/
noncomputable def positiveSplitSiblingSampleIndices {n : ℕ}
    (U : Fin (n + 1) → I) (f : C(I, ℝ)) (s : ℕ → Sign)
    (δ : Set.Ioi (0 : ℝ)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i =>
    U i.succ ∈ positiveSplitSiblingPiece f s (U 0) δ

/-- The finite set of positive-piece sample indices has cardinality equal to its set `ncard`. -/
theorem positiveSplitTagSampleIndices_card {n : ℕ}
    (U : Fin (n + 1) → I) (f : C(I, ℝ)) (s : ℕ → Sign)
    (δ : Set.Ioi (0 : ℝ)) :
    (positiveSplitTagSampleIndices U f s δ).card =
      Set.ncard {i : Fin n | U i.succ ∈ positiveSplitTagPiece f s (U 0) δ} := by
  classical
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext i
  simp [positiveSplitTagSampleIndices]

/-- The finite set of sibling-piece sample indices has cardinality equal to its set `ncard`. -/
theorem positiveSplitSiblingSampleIndices_card {n : ℕ}
    (U : Fin (n + 1) → I) (f : C(I, ℝ)) (s : ℕ → Sign)
    (δ : Set.Ioi (0 : ℝ)) :
    (positiveSplitSiblingSampleIndices U f s δ).card =
      Set.ncard {i : Fin n | U i.succ ∈ positiveSplitSiblingPiece f s (U 0) δ} := by
  classical
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext i
  simp [positiveSplitSiblingSampleIndices]

/-- A tag lying in another tag's nonempty cell has positive fragment length at that height. -/
theorem taggedFragmentLength_pos_of_mem_taggedCell {f : C(I, ℝ)} {u v : I} {h : ℝ}
    (huv : u ∈ taggedCell f v h) : 0 < taggedFragmentLength f u h := by
  have hcells : taggedCell f u h = taggedCell f v h :=
    FragmentCells.taggedCell_eq_of_mem huv
  have hu : u ∈ taggedCell f u h := by
    rw [hcells]
    exact huv
  exact (taggedFragmentLength_pos_iff_taggedCell_nonempty f u h).2 ⟨u, hu⟩

/-- Every point of an excursion fragment belongs to its own positive-length tagged cell. -/
theorem taggedFragmentLength_pos_of_mem_excursionFragment {f : C(I, ℝ)} {u : I} {h : ℝ}
    (hu : u ∈ excursionFragment f h) : 0 < taggedFragmentLength f u h := by
  have hself : u ∈ taggedCell f u h := by
    change u ∈ connectedComponentIn (excursionFragment f h) u
    exact mem_connectedComponentIn hu
  exact taggedFragmentLength_pos_of_mem_taggedCell hself

/-- A sample in the positive tag piece has an alive tag index in any represented finite-height
pattern. -/
theorem positiveSplitTagPiece_sample_index_mem_pattern {n : ℕ}
    (f : C(I, ℝ)) (s : ℕ → Sign) (U : Fin (n + 1) → I)
    (δ : Set.Ioi (0 : ℝ)) (J : Finset (Fin (n + 1))) (h : ℝ)
    (hh : (h : EReal) = positiveSplitHeight f s (U 0) δ)
    (hactive : ∀ j, j ∈ J ↔ 0 < taggedFragmentLength f (U j) h)
    (i : Fin n) (hi : U i.succ ∈ positiveSplitTagPiece f s (U 0) δ) :
    i.succ ∈ J := by
  apply (hactive i.succ).2
  apply taggedFragmentLength_pos_of_mem_taggedCell
  rw [← LISPowerLaw.Proofs.LowerBoundCells.positiveSplitTagPiece_eq_taggedCell hh]
  exact hi

/-- A sample in the sibling piece lies in the excursion fragment at the represented split
height, hence its own tag is alive in the finite pattern. -/
theorem positiveSplitSiblingPiece_sample_index_mem_pattern {n : ℕ}
    (f : C(I, ℝ)) (s : ℕ → Sign) (U : Fin (n + 1) → I)
    (δ : Set.Ioi (0 : ℝ)) (J : Finset (Fin (n + 1))) (h : ℝ)
    (hh : (h : EReal) = positiveSplitHeight f s (U 0) δ)
    (hactive : ∀ j, j ∈ J ↔ 0 < taggedFragmentLength f (U j) h)
    (i : Fin n) (hi : U i.succ ∈ positiveSplitSiblingPiece f s (U 0) δ) :
    i.succ ∈ J := by
  apply (hactive i.succ).2
  apply taggedFragmentLength_pos_of_mem_excursionFragment
  rw [LISPowerLaw.Proofs.LowerBoundCells.positiveSplitSiblingPiece_eq_of_height hh] at hi
  exact hi.1.2

/-- On a fixed-count canonical pattern stratum, the sample indices in either split piece select
only active tags of the T128 pattern. This supplies the index hypotheses of the child-LIS test. -/
theorem positiveSplitCanonicalCountsPattern_sample_indices {Ω : Type*} {n : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (n + 1) → Ω → I) (δ : Set.Ioi (0 : ℝ))
    (hnonneg : ∀ ω x, 0 ≤ e ω x) (k₁ k₂ : ℕ)
    (J : Finset (Fin (n + 1))) (π : Fin (n + 1) → Fin (n + 1))
    (hcode : IsNormalizedTaggedPatternCode J π) (ω : Ω)
    (hω : ω ∈ {ω | positiveSplitStoppingHeight e s (U 0) δ ω < ⊤ ∧
      Set.ncard {i : Fin n | U i.succ ω ∈
        positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} = k₁ ∧
      Set.ncard {i : Fin n | U i.succ ω ∈
        positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k₂ ∧
      ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ J π})
    (L R : Finset (Fin n))
    (hL : ∀ i ∈ L, U i.succ ω ∈ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ)
    (hR : ∀ i ∈ R, U i.succ ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ) :
    ∃ h : ℝ, positiveSplitStoppingHeight e s (U 0) δ ω = (h : EReal) ∧ 0 ≤ h ∧
      (∀ i ∈ L, i.succ ∈ J) ∧ (∀ i ∈ R, i.succ ∈ J) := by
  obtain ⟨h, hh, hh0, hactive, _⟩ :=
    positiveSplitStoppingHeight_canonicalCountsPattern_spec
      e s U δ hnonneg k₁ k₂ J π hcode ω hω
  have hrepr : (h : EReal) = positiveSplitHeight (e ω) (s ω) (U 0 ω) δ := by
    calc
      (h : EReal) = positiveSplitStoppingHeight e s (U 0) δ ω := hh.symm
      _ = positiveSplitHeight (e ω) (s ω) (U 0 ω) δ := by
        simp [positiveSplitStoppingHeight, hnonneg ω]
  refine ⟨h, hh, hh0, ?_, ?_⟩
  · intro i hi
    exact positiveSplitTagPiece_sample_index_mem_pattern
      (e ω) (s ω) (fun j => U j ω) δ J h hrepr hactive i (hL i hi)
  · intro i hi
    exact positiveSplitSiblingPiece_sample_index_mem_pattern
      (e ω) (s ω) (fun j => U j ω) δ J h hrepr hactive i (hR i hi)
end LISPowerLaw.Proofs.ChildLaw

end
