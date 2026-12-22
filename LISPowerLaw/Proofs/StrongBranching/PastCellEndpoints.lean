module

public import Mathlib
public import LISPowerLaw.Proofs.StrongBranching.PastMonotonicity
public import LISPowerLaw.Proofs.StrongBranching.LiveTag
public import LISPowerLaw.Proofs.StrongBranching.CellEndpointClass

/-! Rational cell endpoint probes are measurable in the deterministic-height branching past. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal
set_option linter.style.haveILetI false

namespace LISPowerLaw.Proofs.StrongBranching

private abbrev PastCellObservation (k : ℕ) :=
  (I → ℝ) × (ℕ → Sign → Prop) ×
    (Fin k → Set.Ici (0 : ℚ) → I × I)

private noncomputable def pastCellObservation
    {Ω : Type*} {k : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin k → Ω → I)
    (h : Set.Ici (0 : ℝ)) : Ω → PastCellObservation k := fun ω =>
  let path := fun t : I => min (e ω t) (h : ℝ)
  let signs := fun j sg => ∃ m : I, m ∈ Set.Ioo (0 : I) 1 ∧
      IsUniqueMinOn (e ω) (ratInterval j).1 (ratInterval j).2 m ∧
      e ω m ≤ (h : ℝ) ∧ MinSign (e ω) (s ω) m sg
  let cells := fun (i : Fin k) (q : Set.Ici (0 : ℚ)) =>
    (sInf (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (h : ℝ))),
      sSup (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (h : ℝ))))
  (path, (signs, cells))

private theorem branchingPast_eq_comap_pastCellObservation
    {Ω : Type*} {k : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin k → Ω → I)
    (h : Set.Ici (0 : ℝ)) :
    branchingPast e s U h =
      MeasurableSpace.comap (pastCellObservation e s U h) inferInstance := by
  unfold branchingPast pastCellObservation
  rfl

/-- At a rational deterministic height, the entire finite vector of tagged-cell endpoint pairs
is measurable with respect to the branching past. -/
theorem measurable_pastCellEndpoints
    {Ω : Type*} {k : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin k → Ω → I)
    (h : ℝ) (hh : 0 ≤ h) (q : Set.Ici (0 : ℚ))
    (hq : ((q : ℚ) : ℝ) = h) :
    Measurable[branchingPast e s U ⟨h, hh⟩]
      (fun ω i => (sInf (taggedCell (e ω) (U i ω) h),
        sSup (taggedCell (e ω) (U i ω) h))) := by
  have hstate : Measurable[branchingPast e s U ⟨h, hh⟩]
      (pastCellObservation e s U ⟨h, hh⟩) := by
    rw [branchingPast_eq_comap_pastCellObservation]
    exact comap_measurable (pastCellObservation e s U ⟨h, hh⟩)
  letI : MeasurableSpace Ω := branchingPast e s U ⟨h, hh⟩
  apply measurable_pi_iff.mpr
  intro i
  have hcoord : Measurable[branchingPast e s U ⟨h, hh⟩]
      (fun ω => (pastCellObservation e s U ⟨h, hh⟩ ω).2.2 i q) :=
    (measurable_pi_apply q).comp
      ((measurable_pi_apply i).comp
        (measurable_snd.comp (measurable_snd.comp hstate)))
  have hEq : (fun ω => (sInf (taggedCell (e ω) (U i ω) h),
        sSup (taggedCell (e ω) (U i ω) h))) =
      (fun ω => (pastCellObservation e s U ⟨h, hh⟩ ω).2.2 i q) := by
    funext ω
    simp [pastCellObservation, hq]
  rw [hEq]
  exact hcoord

/-- The finite alive-tag and cell-partition event in BR1 is measurable at the height whose
endpoint probes generate the branching past. -/
theorem measurableSet_dyadic_hAJ_event
    {Ω : Type*} {k : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin k → Ω → I)
    (h : ℝ) (hh : 0 ≤ h) (q : Set.Ici (0 : ℚ))
    (hq : ((q : ℚ) : ℝ) = h)
    (J : Finset (Fin k)) (π : Fin k → Fin k) :
    MeasurableSet[branchingPast e s U ⟨h, hh⟩]
      {ω | (∀ i : Fin k,
          (i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω) h)) ∧
        ∀ i ∈ J, ∀ j ∈ J,
          (U j ω ∈ taggedCell (e ω) (U i ω) h ↔ π i = π j)} := by
  classical
  let K : Ω → Fin k → I × I := fun ω i =>
    (sInf (taggedCell (e ω) (U i ω) h), sSup (taggedCell (e ω) (U i ω) h))
  have hK : Measurable[branchingPast e s U ⟨h, hh⟩] K :=
    measurable_pastCellEndpoints e s U h hh q hq
  letI : MeasurableSpace Ω := branchingPast e s U ⟨h, hh⟩
  have hfst (i : Fin k) : Measurable fun ω => (K ω i).1 :=
    measurable_fst.comp ((measurable_pi_apply i).comp hK)
  have hsnd (i : Fin k) : Measurable fun ω => (K ω i).2 :=
    measurable_snd.comp ((measurable_pi_apply i).comp hK)
  have hwidth (i : Fin k) : MeasurableSet {ω | (K ω i).1 < (K ω i).2} :=
    measurableSet_lt (hfst i) (hsnd i)
  have heq (i j : Fin k) : MeasurableSet {ω | K ω i = K ω j} := by
    exact measurableSet_eq_fun ((measurable_pi_apply i).comp hK)
      ((measurable_pi_apply j).comp hK)
  have halive : MeasurableSet {ω | ∀ i : Fin k,
      (i ∈ J ↔ (K ω i).1 < (K ω i).2)} := by
    let A : Fin k → Set Ω := fun i =>
      if i ∈ J then {ω | (K ω i).1 < (K ω i).2}
      else {ω | ¬ (K ω i).1 < (K ω i).2}
    have hA : MeasurableSet (⋂ i, A i) := MeasurableSet.iInter fun i => by
      dsimp [A]
      split_ifs with hi
      · exact hwidth i
      · exact (hwidth i).compl
    convert hA using 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hi i
      by_cases hij : i ∈ J
      · simpa [A, hij] using (hi i).mp hij
      · have hn : ¬ (K ω i).1 < (K ω i).2 := fun hw => hij ((hi i).mpr hw)
        simpa [A, hij] using hn
    · intro hi i
      by_cases hij : i ∈ J
      · have hw : (K ω i).1 < (K ω i).2 := by simpa [A, hij] using hi i
        exact (Iff.intro (fun _ => hw) (fun _ => hij))
      · have hn : ¬ (K ω i).1 < (K ω i).2 := by simpa [A, hij] using hi i
        exact (Iff.intro (fun hj => (hij hj).elim) (fun hw => (hn hw).elim))
  have hparts : MeasurableSet {ω | ∀ i ∈ J, ∀ j ∈ J,
      (K ω i = K ω j ↔ π i = π j)} := by
    let B : Fin k → Fin k → Set Ω := fun i j =>
      if i ∈ J then if j ∈ J then {ω | K ω i = K ω j ↔ π i = π j} else Set.univ
      else Set.univ
    have hB : MeasurableSet (⋂ i, ⋂ j, B i j) := MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun j => by
        dsimp [B]
        split_ifs with hi hj
        · by_cases hp : π i = π j
          · simpa [hp] using heq i j
          · simpa [hp, Set.compl_ofPred] using (heq i j).compl
        · exact MeasurableSet.univ
        · exact MeasurableSet.univ
    convert hB using 1
    ext ω
    simp only [Set.mem_iInter, B, Set.mem_ofPred_eq]
    aesop
  have hraw : MeasurableSet {ω | (∀ i : Fin k,
      (i ∈ J ↔ (K ω i).1 < (K ω i).2)) ∧
      ∀ i ∈ J, ∀ j ∈ J, (K ω i = K ω j ↔ π i = π j)} := halive.inter hparts
  have hsets : {ω | (∀ i : Fin k,
      (i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω) h)) ∧
      ∀ i ∈ J, ∀ j ∈ J,
        (U j ω ∈ taggedCell (e ω) (U i ω) h ↔ π i = π j)} =
      {ω | (∀ i : Fin k, i ∈ J ↔ (K ω i).1 < (K ω i).2) ∧
      ∀ i ∈ J, ∀ j ∈ J, (K ω i = K ω j ↔ π i = π j)} := by
    ext ω
    constructor
    · rintro ⟨hal, hpart⟩
      refine ⟨?_, ?_⟩
      · intro i
        simpa [K] using (hal i).trans
          (taggedFragmentLength_pos_iff_cellWidth (e ω) (U i ω) h)
      · intro i hi j hj
        have hli := (taggedFragmentLength_pos_iff (e ω) (U i ω) h).mp ((hal i).mp hi)
        have hlj := (taggedFragmentLength_pos_iff (e ω) (U j ω) h).mp ((hal j).mp hj)
        have hcell := mem_taggedCell_iff_endpoint_eq (e ω) (U i ω) (U j ω) h
          hli.1 hli.2 hlj.1 hlj.2
        simpa [K] using hcell.symm.trans (hpart i hi j hj)
    · rintro ⟨hal, hpart⟩
      refine ⟨?_, ?_⟩
      · intro i
        simpa [K] using (hal i).trans
          (taggedFragmentLength_pos_iff_cellWidth (e ω) (U i ω) h).symm
      · intro i hi j hj
        have hposi := (taggedFragmentLength_pos_iff_cellWidth (e ω) (U i ω) h).mpr
          ((hal i).mp hi)
        have hposj := (taggedFragmentLength_pos_iff_cellWidth (e ω) (U j ω) h).mpr
          ((hal j).mp hj)
        have hli := (taggedFragmentLength_pos_iff (e ω) (U i ω) h).mp hposi
        have hlj := (taggedFragmentLength_pos_iff (e ω) (U j ω) h).mp hposj
        have hcell := mem_taggedCell_iff_endpoint_eq (e ω) (U i ω) (U j ω) h
          hli.1 hli.2 hlj.1 hlj.2
        have hpart' :
            (sInf (taggedCell (e ω) (U i ω) h) = sInf (taggedCell (e ω) (U j ω) h) ∧
              sSup (taggedCell (e ω) (U i ω) h) = sSup (taggedCell (e ω) (U j ω) h)) ↔
              π i = π j := by simpa [K] using hpart i hi j hj
        exact hcell.trans hpart'
  rw [hsets]
  exact hraw

end LISPowerLaw.Proofs.StrongBranching

end
