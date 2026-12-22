module

public import Mathlib
public import LISPowerLaw.Frozen.D04_permLIS
public import LISPowerLaw.Frozen.D05_inducedPerm

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval

namespace LISPowerLaw.Proofs.LawTransfer

open LISPowerLaw

theorem measurableSet_tupleSort_fiber (n : ℕ) (perm : Equiv.Perm (Fin n)) :
    MeasurableSet {f : Fin n → I | Tuple.sort f = perm} := by
  have hmono : MeasurableSet {f : Fin n → I | Monotone (f ∘ perm)} := by
    have hset : {f : Fin n → I | Monotone (f ∘ perm)} =
        ⋂ i, ⋂ j, {f : Fin n → I | i ≤ j → f (perm i) ≤ f (perm j)} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rfl
    rw [hset]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => by
      by_cases hij : i ≤ j
      · simpa [hij] using measurableSet_le
          (measurable_pi_apply (perm i) : Measurable fun f : Fin n → I => f (perm i))
          (measurable_pi_apply (perm j) : Measurable fun f : Fin n → I => f (perm j))
      · simp [hij]
  have hstable : MeasurableSet {f : Fin n → I | IsStable f perm} := by
    have hset : {f : Fin n → I | IsStable f perm} =
        ⋂ i, ⋂ j, if (i ≤ j ↔ perm⁻¹ i ≤ perm⁻¹ j) then Set.univ
          else {f : Fin n → I | f i ≠ f j} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rw [Tuple.isStable_iff]
      constructor
      · intro h i j
        split_ifs with hord
        · trivial
        · change f i ≠ f j
          intro heq
          exact hord (h (i := i) (j := j) heq)
      · intro h i j heq
        have hmem := h i j
        change f ∈ (if (i ≤ j ↔ perm⁻¹ i ≤ perm⁻¹ j) then Set.univ
          else {f : Fin n → I | f i ≠ f j}) at hmem
        split_ifs at hmem with hord
        · exact hord
        · change f i ≠ f j at hmem
          exact (hmem heq).elim
    rw [hset]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => by
      split_ifs
      · exact MeasurableSet.univ
      · exact (measurableSet_eq_fun
          (measurable_pi_apply i : Measurable fun f : Fin n → I => f i)
          (measurable_pi_apply j : Measurable fun f : Fin n → I => f j)).compl
  have hsort : {f : Fin n → I | Tuple.sort f = perm} =
      {f | Monotone (f ∘ perm) ∧ IsStable f perm} := by
    ext f
    change (Tuple.sort f = perm) ↔ Monotone (f ∘ perm) ∧ IsStable f perm
    simpa only [eq_comm] using
      (show perm = Tuple.sort f ↔ Monotone (f ∘ perm) ∧ IsStable f perm from
        Tuple.eq_sort_iff)
  rw [hsort]
  exact hmono.inter hstable

/-- Each fiber of the permutation induced by a tuple is measurable. -/
theorem measurableSet_inducedPerm_fiber (n : ℕ) (perm : Equiv.Perm (Fin n)) :
    MeasurableSet {z : Fin n → I × I | inducedPerm z = perm} := by
  let x : (Fin n → I × I) → (Fin n → I) := fun z i => (z i).1
  let y : (Fin n → I × I) → (Fin n → I) := fun z i => (z i).2
  have hx : Measurable x := measurable_pi_iff.2 fun i =>
    measurable_fst.comp (measurable_pi_apply i)
  have hy : Measurable y := measurable_pi_iff.2 fun i =>
    measurable_snd.comp (measurable_pi_apply i)
  have hset : {z : Fin n → I × I | inducedPerm z = perm} =
      ⋃ sx : Equiv.Perm (Fin n), ⋃ sy : Equiv.Perm (Fin n),
        {z | Tuple.sort (x z) = sx ∧ Tuple.sort (y z) = sy ∧
          sx.trans sy.symm = perm} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      refine ⟨Tuple.sort (x z), Tuple.sort (y z), ?_⟩
      simpa [inducedPerm, x, y] using h
    · rintro ⟨sx, sy, hsx, hsy, hperm⟩
      simpa [inducedPerm, x, y, hsx, hsy] using hperm
  rw [hset]
  exact MeasurableSet.iUnion fun sx => MeasurableSet.iUnion fun sy => by
    by_cases hperm : sx.trans sy.symm = perm
    · apply measurableSet_setOfPred.mpr
      have hxs : Measurable fun z : Fin n → I × I => Tuple.sort (x z) = sx :=
        measurableSet_setOfPred.mp ((measurableSet_tupleSort_fiber n sx).preimage hx)
      have hys : Measurable fun z : Fin n → I × I => Tuple.sort (y z) = sy :=
        measurableSet_setOfPred.mp ((measurableSet_tupleSort_fiber n sy).preimage hy)
      simpa [hperm] using hxs.and hys
    · simp [hperm]
end LISPowerLaw.Proofs.LawTransfer

end
