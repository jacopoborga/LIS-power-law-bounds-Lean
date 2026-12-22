module

public import Mathlib
public import LISPowerLaw.Frozen.D114_permLISOn
public import LISPowerLaw.Frozen.D04_permLIS
public import LISPowerLaw.Frozen.D05_inducedPerm
public import LISPowerLaw.Proofs.GateStatements.W2
public import LISPowerLaw.Proofs.Setup.JointExcPsiPermuton

@[expose] public section

namespace LISPowerLaw.Proofs.ChildLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

private theorem measurableSet_tupleSort_fiber (n : ℕ) (perm : Equiv.Perm (Fin n)) :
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

private theorem measurableSet_inducedPerm_fiber (n : ℕ) (perm : Equiv.Perm (Fin n)) :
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
      exact ⟨Tuple.sort (x z), Tuple.sort (y z), by simpa [inducedPerm, x, y] using h⟩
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

/-- The LIS of the permutation induced by a finite measurable point configuration is measurable. -/
theorem measurable_permLIS_inducedPerm (n : ℕ) :
    Measurable (fun z : Fin n → I × I => permLIS (inducedPerm z)) := by
  intro A hA
  have hset : {z : Fin n → I × I | permLIS (inducedPerm z) ∈ A} =
      ⋃ perm : Equiv.Perm (Fin n),
        {z | inducedPerm z = perm ∧ permLIS perm ∈ A} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hz
      exact ⟨inducedPerm z, rfl, hz⟩
    · rintro ⟨perm, hperm, hmem⟩
      rw [hperm]
      exact hmem
  change MeasurableSet {z : Fin n → I × I | permLIS (inducedPerm z) ∈ A}
  rw [hset]
  exact MeasurableSet.iUnion fun perm => by
    by_cases hmem : permLIS perm ∈ A
    · simpa [hmem] using measurableSet_inducedPerm_fiber n perm
    · simp [hmem]

/-- The LIS restricted to a random measurable subset of the sample indices is measurable. -/
theorem measurable_permLISOn_of_mem {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (z : Ω → Fin n → I × I) (hz : Measurable z) (C : Ω → Set I)
    (hC : ∀ i : Fin n, Measurable fun ω => (z ω i).1 ∈ C ω) :
    Measurable fun ω => permLISOn (z ω) (C ω) := by
  classical
  intro A hA
  let selected (ω : Ω) : Finset (Fin n) :=
    Finset.univ.filter fun i => (z ω i).1 ∈ C ω
  let selectedEq (S : Finset (Fin n)) : Set Ω :=
    {ω | (∀ i ∈ S, (z ω i).1 ∈ C ω) ∧ ∀ i ∉ S, (z ω i).1 ∉ C ω}
  have hSelectedEq (S : Finset (Fin n)) : MeasurableSet (selectedEq S) := by
    have hyes : MeasurableSet {ω | ∀ i ∈ S, (z ω i).1 ∈ C ω} :=
      by
        rw [show {ω | ∀ i ∈ S, (z ω i).1 ∈ C ω} =
          ⋂ i ∈ S, {ω | (z ω i).1 ∈ C ω} by ext ω; simp]
        exact S.measurableSet_biInter (fun i _ =>
          (@measurableSet_setOfPred Ω _ _).2 (hC i))
    have hno : MeasurableSet {ω | ∀ i ∉ S, (z ω i).1 ∉ C ω} :=
      by
        rw [show {ω | ∀ i ∉ S, (z ω i).1 ∉ C ω} =
          ⋂ i ∈ Sᶜ, {ω | (z ω i).1 ∈ C ω}ᶜ by ext ω; simp]
        exact Sᶜ.measurableSet_biInter (fun i _ =>
          ((@measurableSet_setOfPred Ω _ _).2 (hC i)).compl)
    change MeasurableSet (selectedEq S)
    exact hyes.inter hno
  have hpartition (ω : Ω) :
      ∃ S : Finset (Fin n), ω ∈ selectedEq S := by
    refine ⟨selected ω, ?_⟩
    simp only [selectedEq, selected, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro i hi
      exact hi
    · intro i hi
      exact hi
  have hpre : {ω | permLISOn (z ω) (C ω) ∈ A} =
      ⋃ S : Finset (Fin n), selectedEq S ∩
        {ω | permLIS (inducedPerm fun i : Fin S.card =>
          z ω (S.orderEmbOfFin rfl i)) ∈ A} := by
    ext ω
    constructor
    · intro hω
      obtain ⟨S, hS⟩ := hpartition ω
      change (∀ i ∈ S, (z ω i).1 ∈ C ω) ∧ ∀ i ∉ S, (z ω i).1 ∉ C ω at hS
      refine Set.mem_iUnion.mpr ⟨S, ?_⟩
      refine ⟨hS, ?_⟩
      have hselected : selected ω = S := by
        ext i
        simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hi
          by_contra hnot
          exact hS.2 i hnot hi
        · intro hi
          exact hS.1 i hi
      have hEq : permLISOn (z ω) (C ω) =
          permLIS (inducedPerm fun i : Fin S.card =>
            z ω (S.orderEmbOfFin rfl i)) := by
        cases hselected
        rfl
      simpa only [Set.mem_ofPred_eq, hEq] using hω
    · intro hω
      rcases Set.mem_iUnion.mp hω with ⟨S, hω⟩
      rcases hω with ⟨hS, hperm⟩
      change (∀ i ∈ S, (z ω i).1 ∈ C ω) ∧ ∀ i ∉ S, (z ω i).1 ∉ C ω at hS
      have hselected : selected ω = S := by
        ext i
        simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hi
          by_contra hnot
          exact hS.2 i hnot hi
        · intro hi
          exact hS.1 i hi
      have hEq : permLISOn (z ω) (C ω) =
          permLIS (inducedPerm fun i : Fin S.card =>
            z ω (S.orderEmbOfFin rfl i)) := by
        cases hselected
        rfl
      simpa only [Set.mem_ofPred_eq, hEq] using hperm
  change MeasurableSet {ω | permLISOn (z ω) (C ω) ∈ A}
  rw [hpre]
  apply MeasurableSet.iUnion
  intro S
  apply (hSelectedEq S).inter
  have hzS : Measurable fun ω => fun i : Fin S.card => z ω (S.orderEmbOfFin rfl i) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (measurable_pi_apply (S.orderEmbOfFin rfl i)).comp hz
  have hLis := (measurable_permLIS_inducedPerm S.card).comp hzS
  exact hLis hA

/-- The LIS on the random tag piece is measurable when the continuous path, sign sequence, and
finite sample are measurable. T170 supplies the measurable extension of the piece to raw paths. -/
theorem measurable_positiveSplit_tagPermLISOn {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (T : Ω → I) (V : Ω → Fin n → I)
    (he : Measurable e) (hs : Measurable s) (hT : Measurable T) (hV : Measurable V)
    (δ : Set.Ioi (0 : ℝ))
    (h170 : LISPowerLaw.Proofs.GateStatements.positiveSplit_measurable) :
    Measurable fun ω => permLISOn
      (fun i => (V ω i, excPsi (e ω) (s ω) (V ω i)))
      (positiveSplitTagPiece (e ω) (s ω) (T ω) δ) := by
  obtain ⟨A, hA, htrace⟩ := (h170 δ).2.1
  have heval : Measurable fun ω => (e ω : I → ℝ) :=
    measurable_pi_iff.mpr fun t => (continuous_eval_const t).measurable.comp he
  have hcoord (i : Fin n) : Measurable fun ω => V ω i :=
    (measurable_pi_apply i).comp hV
  have hpoint (i : Fin n) : Measurable fun ω =>
      (V ω i, excPsi (e ω) (s ω) (V ω i)) := by
    have harg : Measurable fun ω => ((e ω, s ω), V ω i) :=
      (he.prodMk hs).prodMk (hcoord i)
    exact (measurable_snd.prodMk LISPowerLaw.Setup.measurable_excPsi_joint).comp harg
  have hz : Measurable fun ω => fun i : Fin n =>
      (V ω i, excPsi (e ω) (s ω) (V ω i)) :=
    measurable_pi_iff.mpr fun i => hpoint i
  have hmem (i : Fin n) : MeasurableSet
      {ω | V ω i ∈ positiveSplitTagPiece (e ω) (s ω) (T ω) δ} := by
    have harg : Measurable fun ω =>
        ((e ω : I → ℝ), (s ω, (T ω, V ω i))) :=
      heval.prodMk (hs.prodMk (hT.prodMk (hcoord i)))
    have hpre : MeasurableSet
        {ω | ((e ω : I → ℝ), (s ω, (T ω, V ω i))) ∈ A} := harg hA
    have heq : {ω | ((e ω : I → ℝ), (s ω, (T ω, V ω i))) ∈ A} =
        {ω | V ω i ∈ positiveSplitTagPiece (e ω) (s ω) (T ω) δ} := by
      ext ω
      exact htrace (e ω) (s ω) (T ω) (V ω i)
    rw [← heq]
    exact hpre
  apply measurable_permLISOn_of_mem _ hz _
  intro i
  exact (@measurableSet_setOfPred Ω _ _).1 (hmem i)

/-- The LIS on the random sibling piece is measurable under the same inputs as the tag-piece LIS. -/
theorem measurable_positiveSplit_siblingPermLISOn {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (T : Ω → I) (V : Ω → Fin n → I)
    (he : Measurable e) (hs : Measurable s) (hT : Measurable T) (hV : Measurable V)
    (δ : Set.Ioi (0 : ℝ))
    (h170 : LISPowerLaw.Proofs.GateStatements.positiveSplit_measurable) :
    Measurable fun ω => permLISOn
      (fun i => (V ω i, excPsi (e ω) (s ω) (V ω i)))
      (positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ) := by
  obtain ⟨A, hA, htrace⟩ := (h170 δ).2.2
  have heval : Measurable fun ω => (e ω : I → ℝ) :=
    measurable_pi_iff.mpr fun t => (continuous_eval_const t).measurable.comp he
  have hcoord (i : Fin n) : Measurable fun ω => V ω i :=
    (measurable_pi_apply i).comp hV
  have hpoint (i : Fin n) : Measurable fun ω =>
      (V ω i, excPsi (e ω) (s ω) (V ω i)) := by
    have harg : Measurable fun ω => ((e ω, s ω), V ω i) :=
      (he.prodMk hs).prodMk (hcoord i)
    exact (measurable_snd.prodMk LISPowerLaw.Setup.measurable_excPsi_joint).comp harg
  have hz : Measurable fun ω => fun i : Fin n =>
      (V ω i, excPsi (e ω) (s ω) (V ω i)) :=
    measurable_pi_iff.mpr fun i => hpoint i
  have hmem (i : Fin n) : MeasurableSet
      {ω | V ω i ∈ positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ} := by
    have harg : Measurable fun ω =>
        ((e ω : I → ℝ), (s ω, (T ω, V ω i))) :=
      heval.prodMk (hs.prodMk (hT.prodMk (hcoord i)))
    have hpre : MeasurableSet
        {ω | ((e ω : I → ℝ), (s ω, (T ω, V ω i))) ∈ A} := harg hA
    have heq : {ω | ((e ω : I → ℝ), (s ω, (T ω, V ω i))) ∈ A} =
        {ω | V ω i ∈ positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ} := by
      ext ω
      exact htrace (e ω) (s ω) (T ω) (V ω i)
    rw [← heq]
    exact hpre
  apply measurable_permLISOn_of_mem _ hz _
  intro i
  exact (@measurableSet_setOfPred Ω _ _).1 (hmem i)

end LISPowerLaw.Proofs.ChildLaw

end
