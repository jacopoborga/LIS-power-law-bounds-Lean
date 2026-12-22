module

public import Mathlib
public import LISPowerLaw.Frozen.D14_MinSign
public import LISPowerLaw.Proofs.CellMeasurability.Minima

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.CellMeasurability

theorem measurableSet_minSign (sg : Sign) :
    MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I |
      MinSign z.1 z.2.1 z.2.2 sg} := by
  let M (j : ℕ) : C(I, ℝ) → I := Classical.choose (exists_measurable_ratIntervalMin j)
  have hre : {z : C(I, ℝ) × (ℕ → Sign) × I |
      MinSign z.1 z.2.1 z.2.2 sg} =
      ⋃ j : ℕ,
        {z : C(I, ℝ) × (ℕ → Sign) × I |
          IsUniqueMinOn z.1 (ratInterval j).1 (ratInterval j).2
            (M j z.1) ∧
          M j z.1 = z.2.2 ∧
          (∀ i < j, ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2
            (M j z.1)) ∧
          z.2.1 j = sg} := by
    ext z
    constructor
    · rintro ⟨j, hj, hleast, hsg⟩
      have hMj : M j z.1 = z.2.2 :=
        (Classical.choose_spec (exists_measurable_ratIntervalMin j)).2.2 z.1 z.2.2 hj
      refine Set.mem_iUnion.2 ⟨j, ?_⟩
      refine ⟨?_, hMj, ?_, hsg⟩
      · simpa [hMj] using hj
      · intro i hij hi
        apply hleast i hij
        simpa [hMj] using hi
    · intro hz
      rcases Set.mem_iUnion.1 hz with ⟨j, hj⟩
      have hMj := hj.2.1
      refine ⟨j, ?_, ?_, hj.2.2.2⟩
      · simpa [hMj] using hj.1
      · intro i hij hi
        apply hj.2.2.1 i hij
        simpa [hMj] using hi
  rw [hre]
  refine MeasurableSet.iUnion fun j => ?_
  let Mj : C(I, ℝ) → I := Classical.choose (exists_measurable_ratIntervalMin j)
  have hMj : Measurable Mj := (Classical.choose_spec (exists_measurable_ratIntervalMin j)).1
  let path : C(I, ℝ) × (ℕ → Sign) × I → C(I, ℝ) := fun z => z.1
  let arg : C(I, ℝ) × (ℕ → Sign) × I → I := fun z => Mj z.1
  have hpath : Measurable path := measurable_fst
  have harg : Measurable arg := hMj.comp hpath
  have hpair : Measurable fun z : C(I, ℝ) × (ℕ → Sign) × I => (path z, arg z) :=
    hpath.prodMk harg
  have hu : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I |
      IsUniqueMinOn z.1 (ratInterval j).1 (ratInterval j).2 (Mj z.1)} := by
    exact measurableSet_uniqueMinOn_joint _ _ |>.preimage hpair
  have hleast : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I |
      ∀ i < j, ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (Mj z.1)} := by
    have hterm (i : ℕ) : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I |
        ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (Mj z.1)} := by
      exact (measurableSet_uniqueMinOn_joint _ _ |>.preimage hpair).compl
    have hset : {z : C(I, ℝ) × (ℕ → Sign) × I |
        ∀ i < j, ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (Mj z.1)} =
        ⋂ i : ℕ, if i < j then {z | ¬ IsUniqueMinOn z.1
          (ratInterval i).1 (ratInterval i).2 (Mj z.1)} else Set.univ := by
      ext z
      simp [Set.mem_iInter]
    rw [hset]
    exact MeasurableSet.iInter fun i => by
      split_ifs
      · exact hterm i
      · exact MeasurableSet.univ
  have hsign : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I | z.2.1 j = sg} := by
    exact (measurableSet_singleton sg).preimage
      ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
  have htime : Measurable fun z : C(I, ℝ) × (ℕ → Sign) × I => z.2.2 :=
    measurable_snd.comp measurable_snd
  have heq : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I | Mj z.1 = z.2.2} := by
    exact measurableSet_diagonal.preimage (harg.prodMk htime)
  exact hu.inter (heq.inter (hleast.inter hsign))

end LISPowerLaw.Proofs.CellMeasurability

end
