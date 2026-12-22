module

public import Mathlib

@[expose] public section

namespace LISPowerLaw.Proofs.ChildLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- For a finite index type, an exact count of membership events is null-measurable whenever
individual membership events are null-measurable. The proof expands the count into finitely many
possible membership patterns. -/
theorem nullMeasurableSet_ncard_membership_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (A : Fin n → Set Ω)
    (hA : ∀ i, NullMeasurableSet (A i) P) (k : ℕ) :
    NullMeasurableSet {ω | Set.ncard {i : Fin n | ω ∈ A i} = k} P := by
  classical
  let selected (ω : Ω) : Finset (Fin n) := Finset.univ.filter fun i => ω ∈ A i
  let pattern (S : Finset (Fin n)) : Set Ω :=
    {ω | (∀ i ∈ S, ω ∈ A i) ∧ ∀ i ∉ S, ω ∉ A i}
  have hcard (ω : Ω) : Set.ncard {i : Fin n | ω ∈ A i} = (selected ω).card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext i
    simp [selected]
  have hpattern (S : Finset (Fin n)) : NullMeasurableSet (pattern S) P := by
    have hrepr : pattern S = (⋂ i ∈ S, A i) ∩ (⋂ i ∈ Sᶜ, (A i)ᶜ) := by
      ext ω
      simp [pattern]
    rw [hrepr]
    exact S.nullMeasurableSet_biInter (fun i hi => hA i) |>.inter
      (Sᶜ.nullMeasurableSet_biInter fun i hi => (hA i).compl)
  let patterns : Finset (Finset (Fin n)) := Finset.univ.filter fun S => S.card = k
  have heq : {ω | Set.ncard {i : Fin n | ω ∈ A i} = k} = ⋃ S ∈ patterns, pattern S := by
    ext ω
    constructor
    · intro hω
      have hω' : (selected ω).card = k := by simpa [hcard ω] using hω
      refine Set.mem_iUnion.mpr ⟨selected ω, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
      · simp [patterns, hω']
      · simp only [pattern, Set.mem_ofPred_eq]
        constructor
        · intro i hi
          exact (Finset.mem_filter.mp hi).2
        · intro i hi
          simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hi
    · intro hω
      rcases Set.mem_iUnion.mp hω with ⟨S, hω⟩
      rcases Set.mem_iUnion.mp hω with ⟨hScard, hωS⟩
      have hselected : selected ω = S := by
        ext i
        constructor
        · intro hi
          by_contra hnot
          have hS := hωS.2 i hnot
          exact hS ((Finset.mem_filter.mp hi).2)
        · intro hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hωS.1 i hi⟩
      change Set.ncard {i : Fin n | ω ∈ A i} = k
      rw [hcard ω, hselected]
      exact (Finset.mem_filter.mp hScard).2
  rw [heq]
  exact patterns.nullMeasurableSet_biUnion fun S hS => hpattern S

end LISPowerLaw.Proofs.ChildLaw

end
