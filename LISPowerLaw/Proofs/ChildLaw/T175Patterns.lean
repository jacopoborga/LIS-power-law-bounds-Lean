module

public import LISPowerLaw.Proofs.ChildLaw.T175FirstCandidate
public import LISPowerLaw.Proofs.CellMeasurability.Lengths
public import LISPowerLaw.Proofs.CellMeasurability.TaggedCell

@[expose] public section

namespace LISPowerLaw.Proofs.ChildLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- Coordinatewise measurability of a random continuous path implies measurability as a
continuous-map-valued random variable. -/
theorem measurable_continuousPath_of_eval {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (heval : ∀ t : I, Measurable fun ω => e ω t) : Measurable e :=
  ContinuousMap.measurable_iff_eval.mpr heval

/-- At any path and height, the tags with positive tagged-cell length form a finite union of
cell classes. A class representative in `Fin k` encodes equality of the cells for every pair of
alive tags. -/
theorem positiveTaggedCells_have_finite_pattern {k : ℕ} (f : C(I, ℝ))
    (U : Fin k → I) (h : ℝ) :
    ∃ (J : Finset (Fin k)) (π : Fin k → Fin k),
      (∀ i, i ∈ J ↔ 0 < taggedFragmentLength f (U i) h) ∧
      (∀ i, i ∈ J → ∀ j, j ∈ J →
        (U j ∈ taggedCell f (U i) h ↔ π i = π j)) := by
  classical
  let J : Finset (Fin k) := Finset.univ.filter fun i =>
    0 < taggedFragmentLength f (U i) h
  let R : Fin k → Fin k → Prop := fun i j => U j ∈ taggedCell f (U i) h
  let C (i : Fin k) : Finset (Fin k) := J.filter fun j => R i j
  have hJ (i : Fin k) : i ∈ J ↔ 0 < taggedFragmentLength f (U i) h := by
    simp [J]
  have hnonempty (i : Fin k) (hi : i ∈ J) : (taggedCell f (U i) h).Nonempty := by
    have hpos := (hJ i).mp hi
    by_contra hne
    have hempty : taggedCell f (U i) h = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hzero : taggedFragmentLength f (U i) h = 0 := by
      simp [taggedFragmentLength, hempty]
    rw [hzero] at hpos
    exact (lt_irrefl 0 hpos)
  have hself (i : Fin k) (hi : i ∈ J) : R i i := by
    have hmem := connectedComponentIn_nonempty_iff.mp (hnonempty i hi)
    exact mem_connectedComponentIn hmem
  have hsymm {i j : Fin k} (hi : i ∈ J) (hj : j ∈ J)
      (hij : R i j) : R j i := by
    change U j ∈ taggedCell f (U i) h at hij
    have hcells : taggedCell f (U j) h = taggedCell f (U i) h :=
      FragmentCells.taggedCell_eq_of_mem hij
    change U i ∈ taggedCell f (U j) h
    rw [hcells]
    exact hself i hi
  have htrans {i j l : Fin k} (hij : R i j) (hjl : R j l) : R i l := by
    change U j ∈ taggedCell f (U i) h at hij
    change U l ∈ taggedCell f (U j) h at hjl
    have hcells : taggedCell f (U j) h = taggedCell f (U i) h :=
      FragmentCells.taggedCell_eq_of_mem hij
    rw [hcells] at hjl
    change U l ∈ taggedCell f (U i) h
    exact hjl
  have hneC (i : Fin k) (hi : i ∈ J) : (C i).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨hi, hself i hi⟩⟩
  let pick (S : Finset (Fin k)) : Option (Fin k) :=
    if hS : S.Nonempty then some (S.min' hS) else none
  have hpick_mem (S : Finset (Fin k)) (x : Fin k) (hx : pick S = some x) : x ∈ S := by
    by_cases hS : S.Nonempty
    · have hx' : x = S.min' hS := by simpa [pick, hS] using hx.symm
      rw [hx']
      exact Finset.min'_mem _ _
    · simp [pick, hS] at hx
  have hclassEq {i j : Fin k} (hi : i ∈ J) (hj : j ∈ J) :
      C i = C j ↔ R i j := by
    constructor
    · intro hEq
      have hmemi : i ∈ C i := by
        exact Finset.mem_filter.mpr ⟨hi, hself i hi⟩
      have hmemj : i ∈ C j := by rw [← hEq]; exact hmemi
      exact hsymm hj hi (Finset.mem_filter.mp hmemj).2
    · intro hij
      apply Finset.ext
      intro l
      constructor
      · intro hl
        rcases Finset.mem_filter.mp hl with ⟨hlJ, hil⟩
        exact Finset.mem_filter.mpr ⟨hlJ, htrans (hsymm hi hj hij) hil⟩
      · intro hl
        rcases Finset.mem_filter.mp hl with ⟨hlJ, hjl⟩
        exact Finset.mem_filter.mpr ⟨hlJ, htrans hij hjl⟩
  let π : Fin k → Fin k := fun i => (pick (C i)).getD i
  refine ⟨J, π, hJ, ?_⟩
  intro i hi j hj
  have hpicki : pick (C i) = some (π i) := by
    have hn := hneC i hi
    simp [pick, π, hn]
  have hpickj : pick (C j) = some (π j) := by
    have hn := hneC j hj
    simp [pick, π, hn]
  constructor
  · intro hij
    have hEq : C i = C j := (hclassEq hi hj).mpr hij
    have hpickEq : pick (C i) = pick (C j) := congrArg pick hEq
    rw [hpicki, hpickj] at hpickEq
    exact Option.some.inj hpickEq
  · intro hπ
    have hmemI : π i ∈ C i := hpick_mem (C i) (π i) hpicki
    have hmemJ : π j ∈ C j := hpick_mem (C j) (π j) hpickj
    have hri : R i (π i) := (Finset.mem_filter.mp hmemI).2
    have hrj : R j (π j) := (Finset.mem_filter.mp hmemJ).2
    have hπjJ : π j ∈ J := (Finset.mem_filter.mp hmemJ).1
    rw [hπ] at hri
    exact htrans hri (hsymm hj hπjJ hrj)

/-- Positive cell length is equivalent to nonemptiness of its tagged cell. For a nonempty tagged
cell, its open-interval representation makes the endpoint difference, hence its volume, positive.
-/
theorem taggedFragmentLength_pos_iff_taggedCell_nonempty (f : C(I, ℝ)) (t : I) (h : ℝ) :
    0 < taggedFragmentLength f t h ↔ (taggedCell f t h).Nonempty := by
  constructor
  · intro hpos
    by_contra hne
    have hempty : taggedCell f t h = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hzero : taggedFragmentLength f t h = 0 := by
      simp [taggedFragmentLength, hempty]
    rw [hzero] at hpos
    exact (lt_irrefl 0 hpos)
  · intro hne
    have horder := (taggedCell_nonempty_iff_endpointOrder f t h).mp hne
    have horderReal : ((sInf (taggedCell f t h) : I) : ℝ) <
        ((sSup (taggedCell f t h) : I) : ℝ) := by exact_mod_cast horder
    rw [taggedFragmentLength_eq_endpointDifference f t h hne]
    exact sub_pos.mpr horderReal

/-- On a candidate at the distinguished root, same-cell membership for any pair of tags is
measurable by probing rational levels at or above that candidate height. -/
theorem branchingPastRootCandidateCellMembership_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (k + 1) → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (r : ℕ) (i j : Fin (k + 1)) :
    MeasurableSet[branchingPast e s U b]
      {ω | ω ∈ branchingPastCandidateEvent e s U b δ r 0 ∧
        U j ω ∈ taggedCell (e ω) (U i ω)
          (ratIntervalMinimumValue r
            ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩).toReal} := by
  classical
  let m := branchingPast e s U b
  let H (ω : Ω) : EReal := ratIntervalMinimumValue r
    ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩
  let C : Set Ω := branchingPastCandidateEvent e s U b δ r 0
  let Q (q : Set.Ici (0 : ℚ)) : Set Ω :=
    {ω | H ω ≤ (min ((q : ℚ) : ℝ) (b : ℝ) : EReal) ∧
      (branchingPastState e s U b ω).2.2 i q =
        (branchingPastState e s U b ω).2.2 j q ∧
      (sInf (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
        sSup (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ))) ∧
      (sInf (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
        sSup (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ)))}
  have hH : Measurable[m] H := by
    simpa [H, m] using branchingPast_ratIntervalInfimum_measurable e s U b r
  have hQ (q : Set.Ici (0 : ℚ)) : MeasurableSet[m] (Q q) := by
    have hcut : MeasurableSet[m]
        {ω | H ω ≤ (min ((q : ℚ) : ℝ) (b : ℝ) : EReal)} :=
      measurableSet_le hH measurable_const
    have hpair := branchingPast_endpointObservations_eq_measurable e s U b i j q
    have hi := branchingPast_endpointObservation_nonempty_measurable e s U b i q
    have hj := branchingPast_endpointObservation_nonempty_measurable e s U b j q
    change MeasurableSet[m]
      ({ω | H ω ≤ (min ((q : ℚ) : ℝ) (b : ℝ) : EReal)} ∩
        ({ω | (branchingPastState e s U b ω).2.2 i q =
            (branchingPastState e s U b ω).2.2 j q} ∩
          ({ω | (sInf (taggedCell (e ω) (U i ω)
              (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
              sSup (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ)))} ∩
            {ω | (sInf (taggedCell (e ω) (U j ω)
              (min ((q : ℚ) : ℝ) (b : ℝ))) : I) <
              sSup (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ)))})))
    exact hcut.inter (hpair.inter (hi.inter hj))
  let R : Set Ω := {ω | ω ∈ C ∧ ∃ q : Set.Ici (0 : ℚ), ω ∈ Q q}
  have hR : MeasurableSet[m] R := by
    have hq : MeasurableSet[m] {ω | ∃ q : Set.Ici (0 : ℚ), ω ∈ Q q} := by
      rw [← show (⋃ q : Set.Ici (0 : ℚ), Q q) =
          {ω | ∃ q : Set.Ici (0 : ℚ), ω ∈ Q q} by ext ω; simp]
      exact MeasurableSet.iUnion hQ
    change MeasurableSet[m] (C ∩ {ω | ∃ q : Set.Ici (0 : ℚ), ω ∈ Q q})
    exact (branchingPastCandidateEvent_measurable e s U b δ r 0).inter hq
  have hEq :
      {ω | ω ∈ C ∧ U j ω ∈ taggedCell (e ω) (U i ω) (H ω).toReal} = R := by
    ext ω
    constructor
    · rintro ⟨hc, hcell⟩
      have hcand := hc
      rcases hc with ⟨_, hpos, hcut, _, _, _⟩
      have hnotTop : H ω ≠ ⊤ := by
        intro htop
        simp [H, htop] at hcut
      have hnotBot : H ω ≠ ⊥ := by
        intro hbot
        simp [H, hbot] at hpos
      have hrealcast : ((H ω).toReal : EReal) = H ω := EReal.coe_toReal hnotTop hnotBot
      have hhpos : 0 < (H ω).toReal := by
        apply EReal.coe_lt_coe_iff.mp
        rw [hrealcast]
        exact hpos
      have hhcut : (H ω).toReal ≤ (b : ℝ) := by
        apply EReal.coe_le_coe_iff.mp
        rw [hrealcast]
        exact hcut
      obtain ⟨q, hqcut, hpairs, hni, hnj⟩ :=
        (taggedCell_mem_iff_exists_rational_endpointProbe (e ω)
          hhpos.le hhcut).mp hcell
      refine ⟨hcand, q, ?_⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← hrealcast]
        exact EReal.coe_le_coe_iff.mpr hqcut
      · simpa [branchingPastState] using hpairs
      · exact taggedCell_nonempty_iff_endpointOrder _ _ _ |>.mp hni
      · exact taggedCell_nonempty_iff_endpointOrder _ _ _ |>.mp hnj
    · rintro ⟨hc, q, hq⟩
      have hcand := hc
      rcases hc with ⟨_, hpos, hcut, _, _, _⟩
      rcases hq with ⟨hqcut, hpairsObs, horderI, horderJ⟩
      have hnotTop : H ω ≠ ⊤ := by
        intro htop
        simp [H, htop] at hcut
      have hnotBot : H ω ≠ ⊥ := by
        intro hbot
        simp [H, hbot] at hpos
      have hrealcast : ((H ω).toReal : EReal) = H ω := EReal.coe_toReal hnotTop hnotBot
      have hhpos : 0 ≤ (H ω).toReal := by
        apply EReal.coe_le_coe_iff.mp
        rw [hrealcast]
        exact le_of_lt hpos
      have hhcut : (H ω).toReal ≤ (b : ℝ) := by
        apply EReal.coe_le_coe_iff.mp
        rw [hrealcast]
        exact hcut
      have hqcutReal : (H ω).toReal ≤ min ((q : ℚ) : ℝ) (b : ℝ) := by
        apply EReal.coe_le_coe_iff.mp
        rw [hrealcast]
        exact hqcut
      have hpairs :
          (sInf (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ))),
            sSup (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ)))) =
          (sInf (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ))),
            sSup (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ)))) := by
        simpa [branchingPastState] using hpairsObs
      have hni : (taggedCell (e ω) (U i ω) (min ((q : ℚ) : ℝ) (b : ℝ))).Nonempty :=
        taggedCell_nonempty_iff_endpointOrder _ _ _ |>.mpr horderI
      have hnj : (taggedCell (e ω) (U j ω) (min ((q : ℚ) : ℝ) (b : ℝ))).Nonempty :=
        taggedCell_nonempty_iff_endpointOrder _ _ _ |>.mpr horderJ
      exact ⟨hcand, (taggedCell_mem_iff_exists_rational_endpointProbe (e ω)
        hhpos hhcut).mpr ⟨q, hqcutReal, hpairs, hni, hnj⟩⟩
  change MeasurableSet[m]
    {ω | ω ∈ C ∧ U j ω ∈ taggedCell (e ω) (U i ω) (H ω).toReal}
  rw [hEq]
  exact hR

/-- A rational-index candidate's exact alive-tag/class pattern is observable in its signed past.
Alive tags are detected by the self-cell test; pairwise class equality is detected by the
recorded endpoint observations. -/
noncomputable def branchingPastCandidatePatternEvent {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (k + 1) → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (r : ℕ) (J : Finset (Fin (k + 1))) (π : Fin (k + 1) → Fin (k + 1)) : Set Ω :=
  {ω | ω ∈ branchingPastCandidateEvent e s U b δ r 0 ∧
    (∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω)
      (ratIntervalMinimumValue r
        ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩).toReal) ∧
    (∀ i, i ∈ J → ∀ j, j ∈ J →
      (U j ω ∈ taggedCell (e ω) (U i ω)
        (ratIntervalMinimumValue r
          ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩).toReal ↔ π i = π j))}

/-- Measurability of the fixed-candidate pattern event, before taking the countable union over
the first qualifying candidate. -/
theorem branchingPastCandidatePatternEvent_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (k + 1) → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (r : ℕ) (J : Finset (Fin (k + 1))) (π : Fin (k + 1) → Fin (k + 1)) :
    MeasurableSet[branchingPast e s U b]
      (branchingPastCandidatePatternEvent e s U b δ r J π) := by
  classical
  let m := branchingPast e s U b
  let C : Set Ω := branchingPastCandidateEvent e s U b δ r 0
  let H (ω : Ω) : ℝ := (ratIntervalMinimumValue r
    ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩).toReal
  let Alive (i : Fin (k + 1)) : Set Ω :=
    {ω | ω ∈ C ∧ 0 < taggedFragmentLength (e ω) (U i ω) (H ω)}
  let Same (i j : Fin (k + 1)) : Set Ω :=
    {ω | ω ∈ C ∧ U j ω ∈ taggedCell (e ω) (U i ω) (H ω)}
  have hC : MeasurableSet[m] C := by
    simpa [C, m] using branchingPastCandidateEvent_measurable e s U b δ r 0
  have hAlive (i : Fin (k + 1)) : MeasurableSet[m] (Alive i) := by
    have hSame : MeasurableSet[m] (Same i i) := by
      simpa [Same, C, H, m] using
        branchingPastRootCandidateCellMembership_measurable e s U b δ r i i
    have hEq : Alive i = Same i i := by
      ext ω
      simp only [Alive, Same, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hc, hpos⟩
        refine ⟨hc, ?_⟩
        have hne := (taggedFragmentLength_pos_iff_taggedCell_nonempty
          (e ω) (U i ω) (H ω)).mp hpos
        exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp hne)
      · rintro ⟨hc, hself⟩
        refine ⟨hc, ?_⟩
        exact (taggedFragmentLength_pos_iff_taggedCell_nonempty
          (e ω) (U i ω) (H ω)).mpr ⟨U i ω, hself⟩
    rw [hEq]
    exact hSame
  have hSame (i j : Fin (k + 1)) : MeasurableSet[m] (Same i j) := by
    simpa [Same, C, H, m] using
      branchingPastRootCandidateCellMembership_measurable e s U b δ r i j
  let AliveCondition (i : Fin (k + 1)) : Set Ω :=
    if i ∈ J then Alive i else (Alive i)ᶜ
  let PairCondition (i j : Fin (k + 1)) : Set Ω :=
    if i ∈ J ∧ j ∈ J then
      if π i = π j then Same i j else (Same i j)ᶜ
    else Set.univ
  have hAliveCondition (i : Fin (k + 1)) :
      MeasurableSet[m] (AliveCondition i) := by
    by_cases hi : i ∈ J
    · simp [AliveCondition, hi, hAlive]
    · simp [AliveCondition, hi, hAlive]
  have hPairCondition (i j : Fin (k + 1)) :
      MeasurableSet[m] (PairCondition i j) := by
    by_cases hij : i ∈ J ∧ j ∈ J
    · by_cases hp : π i = π j
      · simp [PairCondition, hij, hp, hSame]
      · simp [PairCondition, hij, hp, hSame]
    · simp [PairCondition, hij]
  let P : Set Ω := {ω | ω ∈ C ∧ (∀ i : Fin (k + 1), ω ∈ AliveCondition i) ∧
    ∀ i : Fin (k + 1), ∀ j : Fin (k + 1), ω ∈ PairCondition i j}
  have hP : MeasurableSet[m] P := by
    have hAi : MeasurableSet[m] {ω | ∀ i : Fin (k + 1), ω ∈ AliveCondition i} := by
      rw [show {ω | ∀ i : Fin (k + 1), ω ∈ AliveCondition i} =
          ⋂ i : Fin (k + 1), AliveCondition i by ext ω; simp]
      exact MeasurableSet.iInter hAliveCondition
    have hPairs : MeasurableSet[m]
        {ω | ∀ i : Fin (k + 1), ∀ j : Fin (k + 1), ω ∈ PairCondition i j} := by
      rw [show {ω | ∀ i : Fin (k + 1), ∀ j : Fin (k + 1), ω ∈ PairCondition i j} =
          ⋂ i : Fin (k + 1), ⋂ j : Fin (k + 1), PairCondition i j by
            ext ω
            simp]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter (hPairCondition i)
    change MeasurableSet[m]
      (C ∩ ({ω | ∀ i : Fin (k + 1), ω ∈ AliveCondition i} ∩
        {ω | ∀ i : Fin (k + 1), ∀ j : Fin (k + 1), ω ∈ PairCondition i j}))
    exact hC.inter (hAi.inter hPairs)
  have hEq : branchingPastCandidatePatternEvent e s U b δ r J π = P := by
    ext ω
    constructor
    · intro hp
      rcases hp with ⟨hc, hactive, hclass⟩
      refine ⟨hc, ?_, ?_⟩
      · intro i
        by_cases hi : i ∈ J
        · have hlen := (hactive i).mp hi
          simpa [AliveCondition, Alive, C, hi] using And.intro hc hlen
        · have hnot : ¬ 0 < taggedFragmentLength (e ω) (U i ω) (H ω) :=
            fun hlen => hi ((hactive i).mpr hlen)
          simp [AliveCondition, Alive, C, hi, hnot]
      · intro i j
        by_cases hi : i ∈ J
        · by_cases hj : j ∈ J
          · by_cases heq : π i = π j
            · have hsame : ω ∈ Same i j := by
                simpa [Same, C] using And.intro hc ((hclass i hi j hj).mpr heq)
              simpa [PairCondition, hi, hj, heq] using hsame
            · have hnot : ω ∉ Same i j := by
                intro hsame
                have hcell : U j ω ∈ taggedCell (e ω) (U i ω) (H ω) := hsame.2
                exact heq ((hclass i hi j hj).mp hcell)
              simpa [PairCondition, hi, hj, heq] using hnot
          · simp [PairCondition, hi, hj]
        · simp [PairCondition, hi]
    · rintro ⟨hc, hAliveAll, hPairAll⟩
      refine ⟨hc, ?_, ?_⟩
      · intro i
        by_cases hi : i ∈ J
        · have hmem : ω ∈ Alive i := by
            simpa [AliveCondition, hi] using hAliveAll i
          exact ⟨fun _ => hmem.2, fun _ => hi⟩
        · have hnot : ω ∉ Alive i := by
            simpa [AliveCondition, hi] using hAliveAll i
          exact ⟨fun hi' => (hi hi').elim, fun hlen => (hnot ⟨hc, hlen⟩).elim⟩
      · intro i hi j hj
        by_cases heq : π i = π j
        · have hsame : ω ∈ Same i j := by
            simpa [PairCondition, hi, hj, heq] using hPairAll i j
          exact ⟨fun _ => heq, fun _ => hsame.2⟩
        · have hnot : ω ∉ Same i j := by
            simpa [PairCondition, hi, hj, heq] using hPairAll i j
          exact ⟨fun hcell => False.elim (hnot ⟨hc, hcell⟩), fun h => (heq h).elim⟩
  change MeasurableSet[m] (branchingPastCandidatePatternEvent e s U b δ r J π)
  rw [hEq]
  exact hP

/-- The first-candidate version of the fixed pattern event is measurable. -/
noncomputable def branchingPastFirstCandidatePatternEvent {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (k + 1) → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (r : ℕ) (J : Finset (Fin (k + 1))) (π : Fin (k + 1) → Fin (k + 1)) : Set Ω :=
  branchingPastFirstCandidateEvent e s U b δ 0 r ∩
    branchingPastCandidatePatternEvent e s U b δ r J π

theorem branchingPastFirstCandidatePatternEvent_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (k + 1) → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (r : ℕ) (J : Finset (Fin (k + 1))) (π : Fin (k + 1) → Fin (k + 1)) :
    MeasurableSet[branchingPast e s U b]
      (branchingPastFirstCandidatePatternEvent e s U b δ r J π) := by
  change MeasurableSet[branchingPast e s U b]
    (branchingPastFirstCandidateEvent e s U b δ 0 r ∩
      branchingPastCandidatePatternEvent e s U b δ r J π)
  exact (branchingPastFirstCandidateEvent_measurable e s U b δ 0 r).inter
    (branchingPastCandidatePatternEvent_measurable e s U b δ r J π)

/-- For each fixed alive-tag/class pattern, its intersection with the finite stopping-height
sublevel is measurable in the branching past. The proof resolves the random split height through
the first rational-interval candidate and the fixed-candidate pattern event above. -/
theorem positiveSplitStoppingHeight_pattern_sublevel_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (k + 1) → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (J : Finset (Fin (k + 1))) (π : Fin (k + 1) → Fin (k + 1)) :
    MeasurableSet[branchingPast e s U b]
      {ω | positiveSplitStoppingHeight e s (U 0) δ ω ≤ (b : EReal) ∧
        (∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω)
          (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal) ∧
        (∀ i, i ∈ J → ∀ j, j ∈ J →
          (U j ω ∈ taggedCell (e ω) (U i ω)
            (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal ↔ π i = π j))} := by
  classical
  let N : Set Ω := {ω | ∀ x : I, 0 ≤ e ω x}
  let FirstPattern (r : ℕ) : Set Ω :=
    branchingPastFirstCandidatePatternEvent e s U b δ r J π
  have hN : MeasurableSet[branchingPast e s U b] N :=
    branchingPast_pathNonnegative_measurable e s U b
  have hFirstPattern (r : ℕ) : MeasurableSet[branchingPast e s U b] (FirstPattern r) := by
    simpa [FirstPattern] using
      branchingPastFirstCandidatePatternEvent_measurable e s U b δ r J π
  have hUnion : MeasurableSet[branchingPast e s U b] (⋃ r : ℕ, FirstPattern r) :=
    MeasurableSet.iUnion hFirstPattern
  let E : Set Ω := {ω |
    positiveSplitStoppingHeight e s (U 0) δ ω ≤ (b : EReal) ∧
      (∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω)
        (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal) ∧
      (∀ i, i ∈ J → ∀ j, j ∈ J →
        (U j ω ∈ taggedCell (e ω) (U i ω)
          (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal ↔ π i = π j))}
  have hEq : E = N ∩ ⋃ r : ℕ, FirstPattern r := by
    ext ω
    by_cases hpath : ∀ x : I, 0 ≤ e ω x
    · have hτ : positiveSplitStoppingHeight e s (U 0) δ ω =
          positiveSplitHeight (e ω) (s ω) (U 0 ω) δ := by
        simp [positiveSplitStoppingHeight, hpath]
      have hNω : ω ∈ N := hpath
      change (positiveSplitStoppingHeight e s (U 0) δ ω ≤ (b : EReal) ∧
          (∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω)
            (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal) ∧
          (∀ i, i ∈ J → ∀ j, j ∈ J →
            (U j ω ∈ taggedCell (e ω) (U i ω)
              (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal ↔ π i = π j)) ↔
        (ω ∈ N ∧ ω ∈ ⋃ r : ℕ, FirstPattern r))
      rw [hτ]
      constructor
      · rintro ⟨hbound, hactive, hclass⟩
        have hinterior := positiveSplitHeight_finite_implies_root_interior
          (e ω) (s ω) (U 0 ω) δ (lt_of_le_of_lt hbound (EReal.coe_lt_top _))
        obtain ⟨r, hfirst⟩ := positiveSplitHeight_exists_firstCandidate
          e s U b δ ω 0 hinterior hpath hbound
        have hheight := positiveSplitHeight_eq_firstCandidateHeight
          e s U b δ ω 0 r hinterior hpath hfirst
        have htoReal : (ratIntervalMinimumValue r
            ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩).toReal =
              (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal :=
          congrArg EReal.toReal hheight
        have hPattern : ω ∈ branchingPastCandidatePatternEvent e s U b δ r J π := by
          refine ⟨hfirst.1, ?_, ?_⟩
          · intro i
            simpa [htoReal] using hactive i
          · intro i hi j hj
            simpa [htoReal] using hclass i hi j hj
        exact ⟨hNω, Set.mem_iUnion.mpr ⟨r, ⟨hfirst, hPattern⟩⟩⟩
      · rintro ⟨_, hUnionω⟩
        obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hUnionω
        rcases hr with ⟨hfirst, hPattern⟩
        obtain ⟨hcandidate, hactive, hclass⟩ := hPattern
        have hinterior := branchingPastCandidateEvent_root_interior
          e s U b δ r 0 ω hcandidate
        have hheight := positiveSplitHeight_eq_firstCandidateHeight
          e s U b δ ω 0 r hinterior hpath hfirst
        rcases hcandidate with ⟨_, _, hcut, _, _, _⟩
        have hbound : positiveSplitHeight (e ω) (s ω) (U 0 ω) δ ≤ (b : EReal) := by
          rw [← hheight]
          exact hcut
        have htoReal : (ratIntervalMinimumValue r
            ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩).toReal =
              (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal :=
          congrArg EReal.toReal hheight
        refine ⟨hbound, ?_, ?_⟩
        · intro i
          simpa [htoReal] using hactive i
        · intro i hi j hj
          simpa [htoReal] using hclass i hi j hj
    · change (positiveSplitStoppingHeight e s (U 0) δ ω ≤ (b : EReal) ∧
          (∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω)
            (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal) ∧
          (∀ i, i ∈ J → ∀ j, j ∈ J →
            (U j ω ∈ taggedCell (e ω) (U i ω)
              (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal ↔ π i = π j)) ↔
        (ω ∈ N ∧ ω ∈ ⋃ r : ℕ, FirstPattern r))
      unfold positiveSplitStoppingHeight
      rw [dite_eq_right hpath]
      constructor
      · rintro ⟨hle, _⟩
        exact False.elim ((not_le_of_gt (EReal.coe_lt_top (b : ℝ))) hle)
      · rintro ⟨hn, _⟩
        exact False.elim (hpath hn)
  have htarget :
      {ω | positiveSplitStoppingHeight e s (U 0) δ ω ≤ (b : EReal) ∧
        (∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω)
          (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal) ∧
        (∀ i, i ∈ J → ∀ j, j ∈ J →
          (U j ω ∈ taggedCell (e ω) (U i ω)
            (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal ↔ π i = π j))} = E := rfl
  rw [htarget, hEq]
  exact hN.inter hUnion

/-- The exact alive-tag/class pattern at the geometric split height. -/
def positiveSplitHeightPatternEvent {Ω : Type*} {k : ℕ}
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin (k + 1) → Ω → I)
    (δ : Set.Ioi (0 : ℝ)) (J : Finset (Fin (k + 1)))
    (π : Fin (k + 1) → Fin (k + 1)) : Set Ω :=
  {ω | (∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω)
      (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal) ∧
    ∀ i, i ∈ J → ∀ j, j ∈ J →
      (U j ω ∈ taggedCell (e ω) (U i ω)
        (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal ↔ π i = π j)}

/-- If the path, signs, and tags are measurable, the global alive-tag/class event is measurable.
The split height is composed through T170's extension, and random-height cell membership uses
the joint measurable tagged-cell predicate. -/
theorem positiveSplitHeightPatternEvent_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (k + 1) → Ω → I) (δ : Set.Ioi (0 : ℝ))
    (J : Finset (Fin (k + 1))) (π : Fin (k + 1) → Fin (k + 1))
    (he : Measurable e) (hs : Measurable s) (hU : ∀ i, Measurable (U i))
    (h170 : LISPowerLaw.Proofs.GateStatements.positiveSplit_measurable) :
    MeasurableSet (positiveSplitHeightPatternEvent e s U δ J π) := by
  classical
  obtain ⟨g, hg, htrace⟩ := (h170 δ).1
  let H : Ω → ℝ := fun ω => (g ((e ω : I → ℝ), s ω, U 0 ω)).toReal
  have hG : Measurable (fun ω => g ((e ω : I → ℝ), s ω, U 0 ω)) :=
    by
      have heFun : Measurable (fun ω => (e ω : I → ℝ)) :=
        measurable_pi_iff.mpr fun t =>
          (continuous_eval_const t).measurable.comp he
      have hTuple : Measurable (fun ω => ((e ω : I → ℝ), s ω, U 0 ω)) := by
        exact heFun.prodMk (hs.prodMk (hU 0))
      exact hg.comp hTuple
  have hH : Measurable H := by
    simpa [H, Function.comp_def] using measurable_ereal_toReal.comp hG
  have hH_eq (ω : Ω) : H ω =
      (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal := by
    exact congrArg EReal.toReal (htrace (e ω) (s ω) (U 0 ω))
  let Alive (i : Fin (k + 1)) : Set Ω :=
    {ω | 0 < taggedFragmentLength (e ω) (U i ω) (H ω)}
  let Same (i j : Fin (k + 1)) : Set Ω :=
    {ω | U j ω ∈ taggedCell (e ω) (U i ω) (H ω)}
  have hAlive (i : Fin (k + 1)) : MeasurableSet (Alive i) := by
    have hL : Measurable (fun ω => taggedFragmentLength (e ω) (U i ω) (H ω)) :=
      LISPowerLaw.Proofs.CellMeasurability.measurable_taggedFragmentLength.comp
        (he.prodMk ((hU i).prodMk hH))
    exact measurableSet_lt measurable_const hL
  have hSame (i j : Fin (k + 1)) : MeasurableSet (Same i j) := by
    let T : Ω → C(I, ℝ) × I × ℝ × I := fun ω =>
      (e ω, U i ω, H ω, U j ω)
    have hT : Measurable T := by fun_prop
    exact LISPowerLaw.Proofs.CellMeasurability.measurableSet_mem_taggedCell.preimage hT
  let AliveCondition (i : Fin (k + 1)) : Set Ω :=
    if i ∈ J then Alive i else (Alive i)ᶜ
  let PairCondition (i j : Fin (k + 1)) : Set Ω :=
    if i ∈ J ∧ j ∈ J then
      if π i = π j then Same i j else (Same i j)ᶜ
    else Set.univ
  have hAliveCondition (i : Fin (k + 1)) : MeasurableSet (AliveCondition i) := by
    by_cases hi : i ∈ J <;> simp [AliveCondition, hi, hAlive]
  have hPairCondition (i j : Fin (k + 1)) : MeasurableSet (PairCondition i j) := by
    by_cases hij : i ∈ J ∧ j ∈ J
    · by_cases hp : π i = π j <;> simp [PairCondition, hij, hp, hSame]
    · simp [PairCondition, hij]
  let P : Set Ω := {ω | (∀ i : Fin (k + 1), ω ∈ AliveCondition i) ∧
    ∀ i : Fin (k + 1), ∀ j : Fin (k + 1), ω ∈ PairCondition i j}
  have hP : MeasurableSet P := by
    have hA : MeasurableSet {ω | ∀ i : Fin (k + 1), ω ∈ AliveCondition i} := by
      rw [show {ω | ∀ i : Fin (k + 1), ω ∈ AliveCondition i} =
          ⋂ i : Fin (k + 1), AliveCondition i by ext ω; simp]
      exact MeasurableSet.iInter hAliveCondition
    have hR : MeasurableSet
        {ω | ∀ i : Fin (k + 1), ∀ j : Fin (k + 1), ω ∈ PairCondition i j} := by
      rw [show {ω | ∀ i : Fin (k + 1), ∀ j : Fin (k + 1), ω ∈ PairCondition i j} =
          ⋂ i : Fin (k + 1), ⋂ j : Fin (k + 1), PairCondition i j by ext ω; simp]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter (hPairCondition i)
    change MeasurableSet
      ({ω | ∀ i : Fin (k + 1), ω ∈ AliveCondition i} ∩
        {ω | ∀ i : Fin (k + 1), ∀ j : Fin (k + 1), ω ∈ PairCondition i j})
    exact hA.inter hR
  have hEq : positiveSplitHeightPatternEvent e s U δ J π = P := by
    ext ω
    constructor
    · rintro ⟨hactive, hclass⟩
      refine ⟨?_, ?_⟩
      · intro i
        by_cases hi : i ∈ J
        · have hlen := (hactive i).mp hi
          simpa [AliveCondition, Alive, hH_eq ω, hi] using hlen
        · have hnot : ¬ 0 < taggedFragmentLength (e ω) (U i ω) (H ω) := by
            intro hlen
            exact hi ((hactive i).mpr (by simpa [hH_eq ω] using hlen))
          simp [AliveCondition, Alive, hi, hnot]
      · intro i j
        by_cases hi : i ∈ J
        · by_cases hj : j ∈ J
          · by_cases hp : π i = π j
            · have hsame : ω ∈ Same i j := by
                simpa [Same, hH_eq ω] using (hclass i hi j hj).mpr hp
              simpa [PairCondition, hi, hj, hp] using hsame
            · have hnot : ω ∉ Same i j := by
                intro hsame
                exact hp ((hclass i hi j hj).mp (by simpa [Same, hH_eq ω] using hsame))
              simpa [PairCondition, hi, hj, hp] using hnot
          · simp [PairCondition, hi, hj]
        · simp [PairCondition, hi]
    · rintro ⟨hactive, hclass⟩
      refine ⟨?_, ?_⟩
      · intro i
        by_cases hi : i ∈ J
        · have hmem : ω ∈ Alive i := by simpa [AliveCondition, hi] using hactive i
          have hlen : 0 < taggedFragmentLength (e ω) (U i ω) (H ω) := by
            simpa [Alive] using hmem
          exact ⟨fun _ => by simpa [hH_eq ω] using hlen, fun _ => hi⟩
        · have hnot : ω ∉ Alive i := by simpa [AliveCondition, hi] using hactive i
          exact ⟨fun hi' => (hi hi').elim,
            fun hlen => (hnot (by simpa [Alive, hH_eq ω] using hlen)).elim⟩
      · intro i hi j hj
        by_cases hp : π i = π j
        · have hsame : ω ∈ Same i j := by
            simpa [PairCondition, hi, hj, hp] using hclass i j
          exact ⟨fun _ => hp, fun _ => by simpa [Same, hH_eq ω] using hsame⟩
        · have hnot : ω ∉ Same i j := by
            simpa [PairCondition, hi, hj, hp] using hclass i j
          exact ⟨fun hcell => False.elim (hnot (by simpa [Same, hH_eq ω] using hcell)),
            fun heq => (hp heq).elim⟩
  rw [hEq]
  exact hP

/-- Jointly impose the two child occupancy counts and a fixed alive-tag/cell-class pattern
below the stopping height. This is the stopped-measurability event used for one summand of the
T128 pattern decomposition. -/
theorem positiveSplitStoppingHeight_countsPattern_sublevel_measurable
    {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (n + 1) → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (hinterior : ∀ ω i, U i ω ∈ Set.Ioo (0 : I) 1)
    (hnonneg : ∀ ω x, 0 ≤ e ω x) (k₁ k₂ : ℕ)
    (J : Finset (Fin (n + 1))) (π : Fin (n + 1) → Fin (n + 1)) :
    MeasurableSet[branchingPast e s U b]
      {ω | positiveSplitStoppingHeight e s (U 0) δ ω ≤ (b : EReal) ∧
        Set.ncard {i : Fin n | U i.succ ω ∈
          positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} = k₁ ∧
        Set.ncard {i : Fin n | U i.succ ω ∈
          positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k₂ ∧
        (∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω)
          (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal) ∧
        (∀ i, i ∈ J → ∀ j, j ∈ J →
          (U j ω ∈ taggedCell (e ω) (U i ω)
            (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal ↔ π i = π j))} := by
  let C : Set Ω := {ω | positiveSplitStoppingHeight e s (U 0) δ ω ≤ (b : EReal) ∧
    Set.ncard {i : Fin n | U i.succ ω ∈ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} = k₁ ∧
    Set.ncard {i : Fin n | U i.succ ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k₂}
  let P : Set Ω := {ω | positiveSplitStoppingHeight e s (U 0) δ ω ≤ (b : EReal) ∧
    (∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω)
      (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal) ∧
    (∀ i, i ∈ J → ∀ j, j ∈ J →
      (U j ω ∈ taggedCell (e ω) (U i ω)
        (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal ↔ π i = π j))}
  have hC : MeasurableSet[branchingPast e s U b] C := by
    have hraw := positiveSplitHeight_twoCounts_sublevel_measurable_of_pathConditions
      e s U b δ hinterior hnonneg k₁ k₂
    have hEq : C = {ω | positiveSplitHeight (e ω) (s ω) (U 0 ω) δ ≤ (b : EReal) ∧
        Set.ncard {i : Fin n | U i.succ ω ∈
          positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} = k₁ ∧
        Set.ncard {i : Fin n | U i.succ ω ∈
          positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k₂} := by
      ext ω
      simp [C, positiveSplitStoppingHeight, hnonneg ω]
    rw [hEq]
    exact hraw
  have hP : MeasurableSet[branchingPast e s U b] P := by
    simpa [P] using positiveSplitStoppingHeight_pattern_sublevel_measurable
      e s U b δ J π
  have hEq : {ω | positiveSplitStoppingHeight e s (U 0) δ ω ≤ (b : EReal) ∧
      Set.ncard {i : Fin n | U i.succ ω ∈ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} = k₁ ∧
      Set.ncard {i : Fin n | U i.succ ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k₂ ∧
      (∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω)
        (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal) ∧
      (∀ i, i ∈ J → ∀ j, j ∈ J →
        (U j ω ∈ taggedCell (e ω) (U i ω)
          (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal ↔ π i = π j))} = C ∩ P := by
    ext ω
    simp only [C, P, Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  rw [hEq]
  exact hC.inter hP

/-- The finite-height summand with fixed child counts and fixed `(J, π)` has the exact T128
joint stopped-measurability property. -/
theorem positiveSplitStoppingHeight_countsPattern_hAτ
    {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (n + 1) → Ω → I) (δ : Set.Ioi (0 : ℝ))
    (hinterior : ∀ ω i, U i ω ∈ Set.Ioo (0 : I) 1)
    (hnonneg : ∀ ω x, 0 ≤ e ω x) (k₁ k₂ : ℕ)
    (J : Finset (Fin (n + 1))) (π : Fin (n + 1) → Fin (n + 1)) :
    let τ := positiveSplitStoppingHeight e s (U 0) δ
    let A : Set Ω := {ω | τ ω < ⊤ ∧
      Set.ncard {i : Fin n | U i.succ ω ∈
        positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} = k₁ ∧
      Set.ncard {i : Fin n | U i.succ ω ∈
        positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k₂ ∧
      (∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω)
        (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal) ∧
      (∀ i, i ∈ J → ∀ j, j ∈ J →
        (U j ω ∈ taggedCell (e ω) (U i ω)
          (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal ↔ π i = π j))}
    ∀ h : ℝ, ∀ hh : 0 ≤ h,
      MeasurableSet[branchingPast e s U ⟨h, hh⟩] (A ∩ {ω | τ ω ≤ (h : EReal)}) := by
  dsimp
  intro h hh
  let A : Set Ω := {ω | positiveSplitStoppingHeight e s (U 0) δ ω < ⊤ ∧
    Set.ncard {i : Fin n | U i.succ ω ∈ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} = k₁ ∧
    Set.ncard {i : Fin n | U i.succ ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k₂ ∧
    (∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω)
      (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal) ∧
    (∀ i, i ∈ J → ∀ j, j ∈ J →
      (U j ω ∈ taggedCell (e ω) (U i ω)
        (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal ↔ π i = π j))}
  have hEq : A ∩ {ω | positiveSplitStoppingHeight e s (U 0) δ ω ≤ (h : EReal)} =
      {ω | positiveSplitStoppingHeight e s (U 0) δ ω ≤ (h : EReal) ∧
        Set.ncard {i : Fin n | U i.succ ω ∈ positiveSplitTagPiece
          (e ω) (s ω) (U 0 ω) δ} = k₁ ∧
        Set.ncard {i : Fin n | U i.succ ω ∈ positiveSplitSiblingPiece
          (e ω) (s ω) (U 0 ω) δ} = k₂ ∧
        (∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω)
          (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal) ∧
        (∀ i, i ∈ J → ∀ j, j ∈ J →
          (U j ω ∈ taggedCell (e ω) (U i ω)
            (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal ↔ π i = π j))} := by
    ext ω
    simp only [A, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨_, hk₁, hk₂, hactive, hclass⟩, hle⟩
      exact ⟨hle, hk₁, hk₂, hactive, hclass⟩
    · rintro ⟨hle, hk₁, hk₂, hactive, hclass⟩
      exact ⟨⟨lt_of_le_of_lt hle (EReal.coe_lt_top h), hk₁, hk₂, hactive, hclass⟩, hle⟩
  rw [hEq]
  exact positiveSplitStoppingHeight_countsPattern_sublevel_measurable
    e s U ⟨h, hh⟩ δ hinterior hnonneg k₁ k₂ J π

/-- A fixed finite-height, fixed-count, fixed-pattern summand is globally measurable when its
path, signs, and finitely many tags are measurable. The T170 extensions are used only at the
continuous paths `e ω`. -/
theorem positiveSplitStoppingHeight_countsPattern_measurable
    {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (n + 1) → Ω → I) (δ : Set.Ioi (0 : ℝ))
    (hEval : ∀ t : I, Measurable fun ω => e ω t) (hs : Measurable s)
    (hU : ∀ i, Measurable (U i)) (hnonneg : ∀ ω x, 0 ≤ e ω x)
    (h170 : LISPowerLaw.Proofs.GateStatements.positiveSplit_measurable)
    (k₁ k₂ : ℕ) (J : Finset (Fin (n + 1)))
    (π : Fin (n + 1) → Fin (n + 1)) :
    MeasurableSet {ω | positiveSplitStoppingHeight e s (U 0) δ ω < ⊤ ∧
      Set.ncard {i : Fin n | U i.succ ω ∈
        positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} = k₁ ∧
      Set.ncard {i : Fin n | U i.succ ω ∈
        positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k₂ ∧
      ω ∈ positiveSplitHeightPatternEvent e s U δ J π} := by
  classical
  obtain ⟨g, hg, htraceH⟩ := (h170 δ).1
  obtain ⟨Atag, hAtag, htraceTag⟩ := (h170 δ).2.1
  obtain ⟨Asib, hAsib, htraceSib⟩ := (h170 δ).2.2
  have he : Measurable e := measurable_continuousPath_of_eval e hEval
  let E : Ω → I → ℝ := fun ω t => e ω t
  have hE : Measurable E := measurable_pi_iff.mpr hEval
  have hBase : Measurable (fun ω => (E ω, s ω, U 0 ω)) :=
    hE.prodMk (hs.prodMk (hU 0))
  let G : Ω → EReal := fun ω => g (E ω, s ω, U 0 ω)
  have hG : Measurable G := hg.comp hBase
  have hGEq : G = fun ω => positiveSplitHeight (e ω) (s ω) (U 0 ω) δ := by
    funext ω
    exact htraceH (e ω) (s ω) (U 0 ω)
  have hHeight : Measurable (fun ω => positiveSplitHeight (e ω) (s ω) (U 0 ω) δ) := by
    rw [← hGEq]
    exact hG
  have hRawFinite : MeasurableSet
      {ω | positiveSplitHeight (e ω) (s ω) (U 0 ω) δ < ⊤} :=
    measurableSet_preimage hHeight (measurableSet_lt measurable_id measurable_const)
  have hFiniteEq : {ω | positiveSplitStoppingHeight e s (U 0) δ ω < ⊤} =
      {ω | positiveSplitHeight (e ω) (s ω) (U 0 ω) δ < ⊤} := by
    ext ω
    simp [positiveSplitStoppingHeight, hnonneg ω]
  have hFinite : MeasurableSet
      {ω | positiveSplitStoppingHeight e s (U 0) δ ω < ⊤} := by
    rw [hFiniteEq]
    exact hRawFinite
  let Xi (i : Fin n) : Ω → ((I → ℝ) × (ℕ → Sign) × I × I) :=
    fun ω => (E ω, s ω, U 0 ω, U i.succ ω)
  have hXi (i : Fin n) : Measurable (Xi i) := by
    have hpair : Measurable (fun ω => (U 0 ω, U i.succ ω)) :=
      (hU 0).prodMk (hU i.succ)
    exact hE.prodMk (hs.prodMk hpair)
  have hTag (i : Fin n) : MeasurableSet
      {ω | U i.succ ω ∈ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} := by
    have hpull : MeasurableSet (Xi i ⁻¹' Atag) := measurableSet_preimage (hXi i) hAtag
    have hEq : Xi i ⁻¹' Atag =
        {ω | U i.succ ω ∈ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} := by
      ext ω
      exact htraceTag (e ω) (s ω) (U 0 ω) (U i.succ ω)
    rw [← hEq]
    exact hpull
  have hSib (i : Fin n) : MeasurableSet
      {ω | U i.succ ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} := by
    have hpull : MeasurableSet (Xi i ⁻¹' Asib) := measurableSet_preimage (hXi i) hAsib
    have hEq : Xi i ⁻¹' Asib =
        {ω | U i.succ ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} := by
      ext ω
      exact htraceSib (e ω) (s ω) (U 0 ω) (U i.succ ω)
    rw [← hEq]
    exact hpull
  have hCountTag : MeasurableSet
      {ω | Set.ncard {i : Fin n | U i.succ ω ∈
        positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} = k₁} :=
    measurableSet_ncard_membership_eq
      (fun i : Fin n => {ω | U i.succ ω ∈
        positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ}) hTag k₁
  have hCountSib : MeasurableSet
      {ω | Set.ncard {i : Fin n | U i.succ ω ∈
        positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k₂} :=
    measurableSet_ncard_membership_eq
      (fun i : Fin n => {ω | U i.succ ω ∈
        positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ}) hSib k₂
  have hPattern : MeasurableSet (positiveSplitHeightPatternEvent e s U δ J π) :=
    positiveSplitHeightPatternEvent_measurable e s U δ J π he hs hU h170
  let A : Set Ω := {ω | positiveSplitStoppingHeight e s (U 0) δ ω < ⊤ ∧
    Set.ncard {i : Fin n | U i.succ ω ∈ positiveSplitTagPiece
      (e ω) (s ω) (U 0 ω) δ} = k₁ ∧
    Set.ncard {i : Fin n | U i.succ ω ∈ positiveSplitSiblingPiece
      (e ω) (s ω) (U 0 ω) δ} = k₂ ∧ ω ∈ positiveSplitHeightPatternEvent e s U δ J π}
  have hEq : A = {ω | positiveSplitStoppingHeight e s (U 0) δ ω < ⊤} ∩
      {ω | Set.ncard {i : Fin n | U i.succ ω ∈
        positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} = k₁} ∩
      {ω | Set.ncard {i : Fin n | U i.succ ω ∈
        positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k₂} ∩
      positiveSplitHeightPatternEvent e s U δ J π := by
    ext ω
    simp only [A, Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  change MeasurableSet A
  rw [hEq]
  exact ((hFinite.inter hCountTag).inter hCountSib).inter hPattern

end LISPowerLaw.Proofs.ChildLaw

end
