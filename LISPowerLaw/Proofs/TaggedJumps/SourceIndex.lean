module

public import LISPowerLaw.Proofs.TaggedJumps.IndexUniqueness
public import LISPowerLaw.Frozen.D74_branchingHeights
public import LISPowerLaw.Frozen.D94_taggedMarkedJumpMeasure
public import LISPowerLaw.Proofs.CellMeasurability.BalancedHeight

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.TaggedJumps

/-- Every tagged source atom carries the least rational-interval index of its branching minimum.
This extracts the countable index used in the indexed representation. -/
theorem taggedSource_atom_exists_minSignIndex
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (x : {x : ℝ × Sign // 0 < x.1 ∧
      x.1 ∈ branchingHeights e s x.2 ∧
      0 < taggedFragmentLength e t x.1 ∧
      taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1}) :
    ∃ j : ℕ, ∃ m : I,
      m ∈ Set.Ioo (0 : I) 1 ∧
      MinSign e s m x.1.2 ∧
      e m = x.1.1 ∧
      s j = x.1.2 ∧
      IsUniqueMinOn e (ratInterval j).1 (ratInterval j).2 m ∧
      (∀ i < j, ¬ IsUniqueMinOn e (ratInterval i).1 (ratInterval i).2 m) := by
  obtain ⟨m, hm, hsign, hvalue⟩ := x.2.2.1
  obtain ⟨j, hj, hleast, hsignj⟩ := hsign
  exact ⟨j, m, hm, ⟨j, hj, hleast, hsignj⟩, hvalue, hsignj, hj, hleast⟩

/-- The index encoded by `MinSign` is unique, including its attached sign. -/
theorem minSign_index_unique
    {e : C(I, ℝ)} {m : I}
    {j k : ℕ}
    (hj : IsUniqueMinOn e (ratInterval j).1 (ratInterval j).2 m)
    (hleastj : ∀ i < j, ¬ IsUniqueMinOn e (ratInterval i).1 (ratInterval i).2 m)
    (hk : IsUniqueMinOn e (ratInterval k).1 (ratInterval k).2 m)
    (hleastk : ∀ i < k, ¬ IsUniqueMinOn e (ratInterval i).1 (ratInterval i).2 m) :
    j = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hjk | hkj
  · exact hleastk j hjk hj
  · exact hleastj k hkj hk

/-- Choose the `MinSign` index attached to a tagged source atom. -/
noncomputable def taggedSourceMinSignIndex
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (x : {x : ℝ × Sign // 0 < x.1 ∧
      x.1 ∈ branchingHeights e s x.2 ∧
      0 < taggedFragmentLength e t x.1 ∧
      taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1}) : ℕ :=
  Classical.choose (taggedSource_atom_exists_minSignIndex e s t x)

/-- The chosen source index carries the minimum and the sign defining its atom. -/
theorem taggedSourceMinSignIndex_spec
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (x : {x : ℝ × Sign // 0 < x.1 ∧
      x.1 ∈ branchingHeights e s x.2 ∧
      0 < taggedFragmentLength e t x.1 ∧
      taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1}) :
    ∃ m : I,
      m ∈ Set.Ioo (0 : I) 1 ∧
      MinSign e s m x.1.2 ∧
      e m = x.1.1 ∧
      s (taggedSourceMinSignIndex e s t x) = x.1.2 ∧
      IsUniqueMinOn e
        (ratInterval (taggedSourceMinSignIndex e s t x)).1
        (ratInterval (taggedSourceMinSignIndex e s t x)).2 m ∧
      (∀ i < taggedSourceMinSignIndex e s t x,
        ¬ IsUniqueMinOn e (ratInterval i).1 (ratInterval i).2 m) := by
  exact Classical.choose_spec (taggedSource_atom_exists_minSignIndex e s t x)

/-- Distinct tagged source atoms have distinct selected minimum indices. -/
theorem taggedSourceMinSignIndex_injective
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I) :
    Function.Injective (taggedSourceMinSignIndex e s t) := by
  intro x y hindex
  obtain ⟨mx, hmxI, hmxSign, hmxValue, _, hmxUnique, _⟩ :=
    taggedSourceMinSignIndex_spec e s t x
  obtain ⟨my, hmyI, hmySign, hmyValue, _, hmyUnique, _⟩ :=
    taggedSourceMinSignIndex_spec e s t y
  have hmin : mx = my := by
    apply uniqueMinOn_eq hmxUnique
    simpa [hindex] using hmyUnique
  have hheight : x.1.1 = y.1.1 := by
    calc
      x.1.1 = e mx := hmxValue.symm
      _ = e my := congrArg e hmin
      _ = y.1.1 := hmyValue
  have hsign : x.1.2 = y.1.2 := by
    have hxy : MinSign e s mx x.1.2 ∧ MinSign e s mx y.1.2 := by
      constructor
      · exact hmxSign
      · simpa [hmin] using hmySign
    exact minSign_sign_unique hxy.1 hxy.2
  apply Subtype.ext
  apply Prod.ext
  · exact hheight
  · exact hsign

/-- The tagged source atoms are equivalent to the range of their `MinSign` index map. -/
noncomputable def taggedSourceMinSignIndexEquivRange
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I) :
    {x : ℝ × Sign // 0 < x.1 ∧
      x.1 ∈ branchingHeights e s x.2 ∧
      0 < taggedFragmentLength e t x.1 ∧
      taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1} ≃
      Set.range (taggedSourceMinSignIndex e s t) := by
  let A := {x : ℝ × Sign // 0 < x.1 ∧
    x.1 ∈ branchingHeights e s x.2 ∧
    0 < taggedFragmentLength e t x.1 ∧
    taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1}
  have hf : Function.Injective (taggedSourceMinSignIndex e s t) :=
    taggedSourceMinSignIndex_injective e s t
  let g : A → Set.range (taggedSourceMinSignIndex e s t) :=
    fun x => ⟨taggedSourceMinSignIndex e s t x, ⟨x, rfl⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      exact hf (congrArg Subtype.val h)
    · intro y
      let x := Classical.choose y.2
      have hx := Classical.choose_spec y.2
      refine ⟨x, ?_⟩
      apply Subtype.ext
      exact hx
  exact Equiv.ofBijective g hg

/-- On a source atom, its selected index agrees with the measurable rational-interval minimizer. -/
theorem taggedSourceMinSignIndex_ratMinSelector_eq
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (x : {x : ℝ × Sign // 0 < x.1 ∧
      x.1 ∈ branchingHeights e s x.2 ∧
      0 < taggedFragmentLength e t x.1 ∧
      taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1}) :
    LISPowerLaw.Proofs.CellMeasurability.ratMinSelector
      (taggedSourceMinSignIndex e s t x) e =
        Classical.choose (taggedSourceMinSignIndex_spec e s t x) := by
  have hunique := (Classical.choose_spec
    (taggedSourceMinSignIndex_spec e s t x)).2.2.2.2.1
  exact (Classical.choose_spec
    (LISPowerLaw.Proofs.CellMeasurability.exists_measurable_ratIntervalMin
      (taggedSourceMinSignIndex e s t x))).2.2
      e _ hunique

end LISPowerLaw.Proofs.TaggedJumps

end
