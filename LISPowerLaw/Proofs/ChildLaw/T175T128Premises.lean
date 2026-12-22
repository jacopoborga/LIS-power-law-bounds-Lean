module

public import Mathlib
public import LISPowerLaw.Proofs.ChildLaw.T175PatternPartition
public import LISPowerLaw.Proofs.ChildLaw.T175FirstCandidate

@[expose] public section

namespace LISPowerLaw.Proofs.ChildLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- Assemble the exact stopping, measurability, and alive-pattern premises for one normalized
T128 summand of the child-law decomposition. -/
theorem positiveSplitStoppingHeight_canonicalCountsPattern_T128_premises
    {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (n + 1) → Ω → I) (δ : Set.Ioi (0 : ℝ))
    (hEval : ∀ t : I, Measurable fun ω => e ω t) (hs : Measurable s)
    (hU : ∀ i, Measurable (U i))
    (hinterior : ∀ ω i, U i ω ∈ Set.Ioo (0 : I) 1)
    (hnonneg : ∀ ω x, 0 ≤ e ω x)
    (h170 : LISPowerLaw.Proofs.GateStatements.positiveSplit_measurable)
    (k₁ k₂ : ℕ) (J : Finset (Fin (n + 1)))
    (π : Fin (n + 1) → Fin (n + 1))
    (hcode : IsNormalizedTaggedPatternCode J π) :
    let τ := positiveSplitStoppingHeight e s (U 0) δ
    let A : Set Ω := {ω | τ ω < ⊤ ∧
      Set.ncard {i : Fin n | U i.succ ω ∈
        positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} = k₁ ∧
      Set.ncard {i : Fin n | U i.succ ω ∈
        positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k₂ ∧
      ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ J π}
    (∀ h : ℝ, ∀ hh : 0 ≤ h,
      MeasurableSet[branchingPast e s U ⟨h, hh⟩] {ω | τ ω ≤ (h : EReal)}) ∧
    MeasurableSet A ∧
    (∀ h : ℝ, ∀ hh : 0 ≤ h,
      MeasurableSet[branchingPast e s U ⟨h, hh⟩]
        (A ∩ {ω | τ ω ≤ (h : EReal)})) ∧
    (∀ ω ∈ A, ∃ h : ℝ, τ ω = (h : EReal) ∧ 0 ≤ h ∧
      (∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω) h) ∧
      ∀ i ∈ J, ∀ j ∈ J,
        (U j ω ∈ taggedCell (e ω) (U i ω) h ↔ π i = π j)) := by
  dsimp
  let τ := positiveSplitStoppingHeight e s (U 0) δ
  let A : Set Ω := {ω | τ ω < ⊤ ∧
    Set.ncard {i : Fin n | U i.succ ω ∈
      positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} = k₁ ∧
    Set.ncard {i : Fin n | U i.succ ω ∈
      positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k₂ ∧
    ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ J π}
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact positiveSplitStoppingHeight_hτ e s U δ 0
  · exact positiveSplitStoppingHeight_canonicalCountsPattern_measurable
      e s U δ hEval hs hU hnonneg h170 k₁ k₂ J π
  · intro h hh
    have hraw := positiveSplitStoppingHeight_countsPattern_hAτ
      e s U δ hinterior hnonneg k₁ k₂ J π h hh
    simpa [A, τ, positiveSplitHeightCanonicalPatternEvent, hcode,
      positiveSplitHeightPatternEvent] using hraw
  · exact positiveSplitStoppingHeight_canonicalCountsPattern_spec
      e s U δ hnonneg k₁ k₂ J π hcode

end LISPowerLaw.Proofs.ChildLaw

end
