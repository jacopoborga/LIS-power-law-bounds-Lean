module

public import Mathlib
public import LISPowerLaw.Proofs.LowerBoundCells.T172
public import LISPowerLaw.Proofs.ChildLaw.T175FirstCandidate
public import LISPowerLaw.Proofs.ChildLaw.CountEvent
public import LISPowerLaw.Proofs.ChildLaw.T175T128Premises
public import LISPowerLaw.Proofs.ChildLaw.T175PatternIndices
public import LISPowerLaw.Proofs.ChildLaw.T175ChildStatistics
public import LISPowerLaw.Proofs.GateStatements.W2

@[expose] public section

namespace LISPowerLaw.Proofs.ChildLaw

universe u

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- At a first observable candidate, membership in the distinguished tag piece is measurable
from the endpoint observations of the signed past. -/
theorem branchingPastFirstCandidateTagMembership_measurable {Ω : Type*} {k : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin k → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (i j : Fin k) (r : ℕ)
    (hinterior : ∀ ω a, U a ω ∈ Set.Ioo (0 : I) 1)
    (hnonneg : ∀ ω x, 0 ≤ e ω x) :
    MeasurableSet[branchingPast e s U b]
      {ω | ω ∈ branchingPastFirstCandidateEvent e s U b δ i r ∧
        U j ω ∈ positiveSplitTagPiece (e ω) (s ω) (U i ω) δ} := by
  let H (ω : Ω) : EReal := ratIntervalMinimumValue r
    ⟨fun t : I => min (e ω t) (b : ℝ), by fun_prop⟩
  let First : Set Ω := branchingPastFirstCandidateEvent e s U b δ i r
  let Candidate : Set Ω := branchingPastCandidateEvent e s U b δ r i
  let Cell : Set Ω := {ω | U j ω ∈ taggedCell (e ω) (U i ω) (H ω).toReal}
  let Target : Set Ω := {ω | ω ∈ First ∧ U j ω ∈
    positiveSplitTagPiece (e ω) (s ω) (U i ω) δ}
  let Observable : Set Ω := {ω | ω ∈ First ∧ ω ∈ Cell}
  have hFirst : MeasurableSet[branchingPast e s U b] First := by
    simpa [First] using branchingPastFirstCandidateEvent_measurable e s U b δ i r
  have hCell : MeasurableSet[branchingPast e s U b]
      {ω | ω ∈ Candidate ∧ ω ∈ Cell} := by
    simpa [Candidate, Cell, H] using
      branchingPastCandidateSameCell_measurable e s U b δ r i j
  have hObservable : MeasurableSet[branchingPast e s U b] Observable := by
    have hEq : Observable = First ∩ {ω | ω ∈ Candidate ∧ ω ∈ Cell} := by
      ext ω
      constructor
      · rintro ⟨hf, hc⟩
        exact ⟨hf, hf.1, hc⟩
      · rintro ⟨hf, _, hc⟩
        exact ⟨hf, hc⟩
    rw [hEq]
    exact hFirst.inter hCell
  have hEq : Target = Observable := by
    ext ω
    constructor
    · rintro ⟨hfirst, hpiece⟩
      have hcandidate : ω ∈ Candidate := hfirst.1
      have hheight := positiveSplitHeight_eq_firstCandidateHeight
        e s U b δ ω i r (hinterior ω i) (hnonneg ω) hfirst
      obtain ⟨_, hpos, hcut, _, _, _⟩ := hcandidate
      have hHtop : H ω < ⊤ := lt_of_le_of_lt hcut (EReal.coe_lt_top _)
      have hHbot : H ω ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe 0).trans hpos)
      have hrepr : ((H ω).toReal : EReal) =
          positiveSplitHeight (e ω) (s ω) (U i ω) δ := by
        calc
          ((H ω).toReal : EReal) = H ω := EReal.coe_toReal (ne_of_lt hHtop) hHbot
          _ = positiveSplitHeight (e ω) (s ω) (U i ω) δ := hheight
      have hcell : U j ω ∈ taggedCell (e ω) (U i ω) (H ω).toReal := by
        rw [← LISPowerLaw.Proofs.LowerBoundCells.positiveSplitTagPiece_eq_taggedCell hrepr]
        exact hpiece
      exact ⟨hfirst, hcell⟩
    · rintro ⟨hfirst, hcell⟩
      have hheight := positiveSplitHeight_eq_firstCandidateHeight
        e s U b δ ω i r (hinterior ω i) (hnonneg ω) hfirst
      have hcandidate : ω ∈ Candidate := hfirst.1
      obtain ⟨_, hpos, hcut, _, _, _⟩ := hcandidate
      have hHtop : H ω < ⊤ := lt_of_le_of_lt hcut (EReal.coe_lt_top _)
      have hHbot : H ω ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe 0).trans hpos)
      have hrepr : ((H ω).toReal : EReal) =
          positiveSplitHeight (e ω) (s ω) (U i ω) δ := by
        calc
          ((H ω).toReal : EReal) = H ω := EReal.coe_toReal (ne_of_lt hHtop) hHbot
          _ = positiveSplitHeight (e ω) (s ω) (U i ω) δ := hheight
      have hpiece : U j ω ∈ positiveSplitTagPiece (e ω) (s ω) (U i ω) δ := by
        rw [LISPowerLaw.Proofs.LowerBoundCells.positiveSplitTagPiece_eq_taggedCell hrepr]
        exact hcell
      exact ⟨hfirst, hpiece⟩
  change MeasurableSet[branchingPast e s U b] Target
  rw [hEq]
  exact hObservable

/-- A fixed membership pattern of finitely many events is measurable in any sigma-algebra
containing each event. -/
theorem measurableSet_exactFiniteMembershipPattern {Ω : Type*} {m : MeasurableSpace Ω}
    {n : ℕ} (A : Fin n → Set Ω) (hA : ∀ i, MeasurableSet[m] (A i))
    (L : Finset (Fin n)) :
    MeasurableSet[m] {ω | (∀ i ∈ L, ω ∈ A i) ∧ ∀ i ∉ L, ω ∉ A i} := by
  have hleft : MeasurableSet[m] {ω | ∀ i ∈ L, ω ∈ A i} := by
    rw [show {ω | ∀ i ∈ L, ω ∈ A i} = ⋂ i ∈ L, A i by ext ω; simp]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => hA i
  have hright : MeasurableSet[m] {ω | ∀ i ∉ L, ω ∉ A i} := by
    rw [show {ω | ∀ i ∉ L, ω ∉ A i} = ⋂ i ∈ Lᶜ, (A i)ᶜ by
      ext ω
      simp]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => (hA i).compl
  exact hleft.inter hright

/-- The exact positive-piece and sibling-piece sample-index sets are measurable together with
each finite split-height sublevel. The proof resolves the random height through its first
observable candidate and then uses the pointwise finite membership patterns. -/
theorem positiveSplitHeight_exactSampleSets_sublevel_measurable {Ω : Type*} {n : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (n + 1) → Ω → I) (b : Set.Ici (0 : ℝ)) (δ : Set.Ioi (0 : ℝ))
    (hinterior : ∀ ω i, U i ω ∈ Set.Ioo (0 : I) 1)
    (hnonneg : ∀ ω x, 0 ≤ e ω x) (L R : Finset (Fin n)) :
    MeasurableSet[branchingPast e s U b]
      {ω | positiveSplitHeight (e ω) (s ω) (U 0 ω) δ ≤ (b : EReal) ∧
        (∀ i ∈ L, U i.succ ω ∈ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
        (∀ i ∉ L, U i.succ ω ∉ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
        (∀ i ∈ R, U i.succ ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ) ∧
        ∀ i ∉ R, U i.succ ω ∉ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} := by
  classical
  let m := branchingPast e s U b
  let First (r : ℕ) : Set Ω := branchingPastFirstCandidateEvent e s U b δ 0 r
  let TagA (r : ℕ) (i : Fin n) : Set Ω :=
    {ω | ω ∈ First r ∧ U i.succ ω ∈ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ}
  let SibA (r : ℕ) (i : Fin n) : Set Ω :=
    {ω | ω ∈ First r ∧ U i.succ ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ}
  let TagPattern (r : ℕ) : Set Ω :=
    {ω | (∀ i ∈ L, ω ∈ TagA r i) ∧ ∀ i ∉ L, ω ∉ TagA r i}
  let SibPattern (r : ℕ) : Set Ω :=
    {ω | (∀ i ∈ R, ω ∈ SibA r i) ∧ ∀ i ∉ R, ω ∉ SibA r i}
  let D (r : ℕ) : Set Ω := First r ∩ (TagPattern r ∩ SibPattern r)
  have hFirst (r : ℕ) : MeasurableSet[m] (First r) := by
    simpa [First, m] using branchingPastFirstCandidateEvent_measurable e s U b δ 0 r
  have hTagA (r : ℕ) (i : Fin n) : MeasurableSet[m] (TagA r i) := by
    simpa [TagA, First, m] using
      branchingPastFirstCandidateTagMembership_measurable e s U b δ 0 i.succ r
        (fun ω j => hinterior ω j) hnonneg
  have hSibA (r : ℕ) (i : Fin n) : MeasurableSet[m] (SibA r i) := by
    simpa [SibA, First, m] using
      branchingPastFirstCandidateSiblingMembership_measurable e s U b δ 0 i.succ r
        hinterior hnonneg
  have hTagPattern (r : ℕ) : MeasurableSet[m] (TagPattern r) :=
    measurableSet_exactFiniteMembershipPattern (TagA r) (hTagA r) L
  have hSibPattern (r : ℕ) : MeasurableSet[m] (SibPattern r) :=
    measurableSet_exactFiniteMembershipPattern (SibA r) (hSibA r) R
  have hD (r : ℕ) : MeasurableSet[m] (D r) := by
    exact (hFirst r).inter ((hTagPattern r).inter (hSibPattern r))
  have hUnion :
      {ω | positiveSplitHeight (e ω) (s ω) (U 0 ω) δ ≤ (b : EReal) ∧
        (∀ i ∈ L, U i.succ ω ∈ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
        (∀ i ∉ L, U i.succ ω ∉ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
        (∀ i ∈ R, U i.succ ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ) ∧
        ∀ i ∉ R, U i.succ ω ∉ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} =
      ⋃ r : ℕ, D r := by
    ext ω
    constructor
    · rintro ⟨hbound, hL, hLnot, hR, hRnot⟩
      obtain ⟨r, hfirst⟩ := positiveSplitHeight_exists_firstCandidate
        e s U b δ ω 0 (hinterior ω 0) (hnonneg ω) hbound
      refine Set.mem_iUnion.mpr ⟨r, ?_⟩
      refine ⟨hfirst, ?_⟩
      refine ⟨?_, ?_⟩
      · constructor
        · intro i hi
          exact ⟨hfirst, hL i hi⟩
        · intro i hi hAi
          exact hLnot i hi hAi.2
      · constructor
        · intro i hi
          exact ⟨hfirst, hR i hi⟩
        · intro i hi hAi
          exact hRnot i hi hAi.2
    · intro hω
      rcases Set.mem_iUnion.mp hω with ⟨r, hr⟩
      rcases hr with ⟨hfirst, hpatterns⟩
      rcases hpatterns with ⟨htag, hsib⟩
      have hheight := positiveSplitHeight_eq_firstCandidateHeight
        e s U b δ ω 0 r (hinterior ω 0) (hnonneg ω) hfirst
      have hCand : ω ∈ branchingPastCandidateEvent e s U b δ r 0 := hfirst.1
      rcases hCand with ⟨_, _, hcut, _, _, _⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [← hheight]
        exact hcut
      · intro i hi
        have hAi := htag.1 i hi
        exact hAi.2
      · intro i hi hmem
        apply htag.2 i hi
        exact ⟨hfirst, hmem⟩
      · intro i hi
        have hAi := hsib.1 i hi
        exact hAi.2
      · intro i hi hmem
        apply hsib.2 i hi
        exact ⟨hfirst, hmem⟩
  rw [hUnion]
  exact MeasurableSet.iUnion hD

/-- The exact positive-piece and sibling-piece sample-index sets are globally measurable under
T170's raw-path extensions. -/
theorem positiveSplitHeight_exactSampleSets_measurable {Ω : Type*} {n : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (n + 1) → Ω → I) (δ : Set.Ioi (0 : ℝ))
    (hEval : ∀ t : I, Measurable fun ω => e ω t) (hs : Measurable s)
    (hU : ∀ i, Measurable (U i))
    (h170 : LISPowerLaw.Proofs.GateStatements.positiveSplit_measurable)
    (L R : Finset (Fin n)) :
    MeasurableSet
      {ω | (∀ i ∈ L, U i.succ ω ∈ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
        (∀ i ∉ L, U i.succ ω ∉ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
        (∀ i ∈ R, U i.succ ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ) ∧
        ∀ i ∉ R, U i.succ ω ∉ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} := by
  classical
  obtain ⟨_, ⟨Atag, hAtag, htraceTag⟩, ⟨Asib, hAsib, htraceSib⟩⟩ := h170 δ
  have heval : Measurable fun ω => (e ω : I → ℝ) := by
    apply measurable_pi_iff.mpr
    intro t
    exact (continuous_eval_const t).measurable.comp
      (ContinuousMap.measurable_iff_eval.mpr hEval)
  let TagEvent (i : Fin n) : Set Ω :=
    {ω | U i.succ ω ∈ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ}
  let SibEvent (i : Fin n) : Set Ω :=
    {ω | U i.succ ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ}
  have hTagEvent (i : Fin n) : MeasurableSet (TagEvent i) := by
    have harg : Measurable fun ω =>
        ((e ω : I → ℝ), (s ω, (U 0 ω, U i.succ ω))) := by
      exact heval.prodMk (hs.prodMk ((hU 0).prodMk (hU i.succ)))
    have hpre : MeasurableSet
        {ω | ((e ω : I → ℝ), (s ω, (U 0 ω, U i.succ ω))) ∈ Atag} := harg hAtag
    have hEq : {ω | ((e ω : I → ℝ), (s ω, (U 0 ω, U i.succ ω))) ∈ Atag} = TagEvent i := by
      ext ω
      exact htraceTag (e ω) (s ω) (U 0 ω) (U i.succ ω)
    rw [← hEq]
    exact hpre
  have hSibEvent (i : Fin n) : MeasurableSet (SibEvent i) := by
    have harg : Measurable fun ω =>
        ((e ω : I → ℝ), (s ω, (U 0 ω, U i.succ ω))) := by
      exact heval.prodMk (hs.prodMk ((hU 0).prodMk (hU i.succ)))
    have hpre : MeasurableSet
        {ω | ((e ω : I → ℝ), (s ω, (U 0 ω, U i.succ ω))) ∈ Asib} := harg hAsib
    have hEq : {ω | ((e ω : I → ℝ), (s ω, (U 0 ω, U i.succ ω))) ∈ Asib} = SibEvent i := by
      ext ω
      exact htraceSib (e ω) (s ω) (U 0 ω) (U i.succ ω)
    rw [← hEq]
    exact hpre
  have hTag := measurableSet_exactFiniteMembershipPattern TagEvent hTagEvent L
  have hSib := measurableSet_exactFiniteMembershipPattern SibEvent hSibEvent R
  have hEq :
      {ω | (∀ i ∈ L, U i.succ ω ∈ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
        (∀ i ∉ L, U i.succ ω ∉ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
        (∀ i ∈ R, U i.succ ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ) ∧
        ∀ i ∉ R, U i.succ ω ∉ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} =
      {ω | (∀ i ∈ L, ω ∈ TagEvent i) ∧ ∀ i ∉ L, ω ∉ TagEvent i} ∩
      {ω | (∀ i ∈ R, ω ∈ SibEvent i) ∧ ∀ i ∉ R, ω ∉ SibEvent i} := by
    ext ω
    simp [TagEvent, SibEvent, and_assoc]
  rw [hEq]
  exact hTag.inter hSib

/-- Adding the exact positive and sibling sample-index sets to a normalized fixed-count pattern
stratum preserves both ambient measurability and the stopped measurability required by T128. -/
theorem positiveSplitStoppingHeight_countsPattern_exactSamples_T128_measurable
    {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (n + 1) → Ω → I) (δ : Set.Ioi (0 : ℝ))
    (hEval : ∀ t : I, Measurable fun ω => e ω t) (hs : Measurable s)
    (hU : ∀ i, Measurable (U i))
    (hinterior : ∀ ω i, U i ω ∈ Set.Ioo (0 : I) 1)
    (hnonneg : ∀ ω x, 0 ≤ e ω x)
    (h170 : LISPowerLaw.Proofs.GateStatements.positiveSplit_measurable)
    (k₁ k₂ : ℕ) (J : Finset (Fin (n + 1)))
    (π : Fin (n + 1) → Fin (n + 1)) (hcode : IsNormalizedTaggedPatternCode J π)
    (L R : Finset (Fin n)) :
    let τ := positiveSplitStoppingHeight e s (U 0) δ
    let A : Set Ω := {ω | τ ω < ⊤ ∧
      Set.ncard {i : Fin n | U i.succ ω ∈
        positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} = k₁ ∧
      Set.ncard {i : Fin n | U i.succ ω ∈
        positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k₂ ∧
      ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ J π}
    let Exact : Set Ω := {ω |
      (∀ i ∈ L, U i.succ ω ∈ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
      (∀ i ∉ L, U i.succ ω ∉ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
      (∀ i ∈ R, U i.succ ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ) ∧
      ∀ i ∉ R, U i.succ ω ∉ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ}
    MeasurableSet (A ∩ Exact) ∧
    (∀ h : ℝ, ∀ hh : 0 ≤ h,
      MeasurableSet[branchingPast e s U ⟨h, hh⟩] (A ∩ Exact ∩
        {ω | τ ω ≤ (h : EReal)})) := by
  dsimp
  let τ := positiveSplitStoppingHeight e s (U 0) δ
  let A : Set Ω := {ω | τ ω < ⊤ ∧
    Set.ncard {i : Fin n | U i.succ ω ∈
      positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} = k₁ ∧
    Set.ncard {i : Fin n | U i.succ ω ∈
      positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k₂ ∧
    ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ J π}
  let Exact : Set Ω := {ω |
    (∀ i ∈ L, U i.succ ω ∈ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
    (∀ i ∉ L, U i.succ ω ∉ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
    (∀ i ∈ R, U i.succ ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ) ∧
    ∀ i ∉ R, U i.succ ω ∉ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ}
  have hprem := positiveSplitStoppingHeight_canonicalCountsPattern_T128_premises
    e s U δ hEval hs hU hinterior hnonneg h170 k₁ k₂ J π hcode
  rcases hprem with ⟨_, hA, hAτ, _⟩
  have hExact : MeasurableSet Exact := by
    simpa [Exact] using
      positiveSplitHeight_exactSampleSets_measurable e s U δ hEval hs hU h170 L R
  have hAExact : MeasurableSet (A ∩ Exact) := by
    exact hA.inter hExact
  refine ⟨hAExact, ?_⟩
  intro h hh
  have hsub : MeasurableSet[branchingPast e s U ⟨h, hh⟩]
      {ω | τ ω ≤ (h : EReal) ∧ ω ∈ Exact} := by
    simpa [Exact, τ, positiveSplitStoppingHeight, hnonneg] using
      positiveSplitHeight_exactSampleSets_sublevel_measurable e s U ⟨h, hh⟩ δ
        hinterior hnonneg L R
  have hEq : A ∩ Exact ∩ {ω | τ ω ≤ (h : EReal)} =
      (A ∩ {ω | τ ω ≤ (h : EReal)}) ∩
        {ω | τ ω ≤ (h : EReal) ∧ ω ∈ Exact} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [hEq]
  exact hAτ h hh |>.inter hsub

/-- On an exact sample-index stratum, the finite tag sets supplied by the sample are precisely
the fixed index sets used to define the child-LIS test. -/
theorem positiveSplit_exactSampleIndices_eq_fixedSets {n : ℕ}
    (U : Fin (n + 1) → I) (f : C(I, ℝ)) (s : ℕ → Sign)
    (δ : Set.Ioi (0 : ℝ)) (L R : Finset (Fin n))
    (hExact : (∀ i ∈ L, U i.succ ∈ positiveSplitTagPiece f s (U 0) δ) ∧
      (∀ i ∉ L, U i.succ ∉ positiveSplitTagPiece f s (U 0) δ) ∧
      (∀ i ∈ R, U i.succ ∈ positiveSplitSiblingPiece f s (U 0) δ) ∧
      ∀ i ∉ R, U i.succ ∉ positiveSplitSiblingPiece f s (U 0) δ) :
    positiveSplitTagSampleIndices U f s δ = L ∧
      positiveSplitSiblingSampleIndices U f s δ = R := by
  rcases hExact with ⟨hL, hLnot, hR, hRnot⟩
  constructor
  · ext i
    simp only [positiveSplitTagSampleIndices, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hi
      by_contra hnot
      exact hLnot i hnot hi
    · exact hL i
  · ext i
    simp only [positiveSplitSiblingSampleIndices, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hi
      by_contra hnot
      exact hRnot i hnot hi
    · exact hR i

/-- On a canonical fixed-count pattern, every index in either exact child sample set is an
active T128 tag. -/
theorem positiveSplit_exactSampleIndices_are_active {Ω : Type*} {n : ℕ}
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
    (hExact : (∀ i ∈ L, U i.succ ω ∈
        positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
      (∀ i ∉ L, U i.succ ω ∉
        positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
      (∀ i ∈ R, U i.succ ω ∈
        positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ) ∧
      ∀ i ∉ R, U i.succ ω ∉
        positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ) :
    (∀ i ∈ L, i.succ ∈ J) ∧ ∀ i ∈ R, i.succ ∈ J := by
  rcases hExact with ⟨hL, _, hR, _⟩
  obtain ⟨_, _, _, hLactive, hRactive⟩ :=
    positiveSplitCanonicalCountsPattern_sample_indices
      e s U δ hnonneg k₁ k₂ J π hcode ω hω L R hL hR
  exact ⟨hLactive, hRactive⟩

/-- The fixed exact membership sets have the prescribed child counts on their count stratum. -/
theorem positiveSplit_exactSampleIndices_card_eq_counts {Ω : Type*} {n : ℕ}
    [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (n + 1) → Ω → I) (δ : Set.Ioi (0 : ℝ))
    (k₁ k₂ : ℕ) (ω : Ω)
    (hcounts : ω ∈ {ω | Set.ncard {i : Fin n | U i.succ ω ∈
        positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} = k₁ ∧
      Set.ncard {i : Fin n | U i.succ ω ∈
        positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k₂})
    (L R : Finset (Fin n))
    (hExact : (∀ i ∈ L, U i.succ ω ∈ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
      (∀ i ∉ L, U i.succ ω ∉ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
      (∀ i ∈ R, U i.succ ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ) ∧
      ∀ i ∉ R, U i.succ ω ∉ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ) :
    L.card = k₁ ∧ R.card = k₂ := by
  rcases hcounts with ⟨hk₁, hk₂⟩
  have hsets := positiveSplit_exactSampleIndices_eq_fixedSets
    (fun i => U i ω) (e ω) (s ω) δ L R hExact
  constructor
  · rw [← hsets.1]
    exact (positiveSplitTagSampleIndices_card (fun i => U i ω) (e ω) (s ω) δ).trans hk₁
  · rw [← hsets.2]
    exact (positiveSplitSiblingSampleIndices_card (fun i => U i ω) (e ω) (s ω) δ).trans hk₂

/-- For each path and finite sample vector, there is a unique pair of finite index sets giving
the exact positive-piece and sibling-piece membership pattern. -/
theorem existsUnique_positiveSplit_exactSampleIndexSets {n : ℕ}
    (U : Fin (n + 1) → I) (f : C(I, ℝ)) (s : ℕ → Sign)
    (δ : Set.Ioi (0 : ℝ)) :
    ∃! LR : Finset (Fin n) × Finset (Fin n),
      (∀ i ∈ LR.1, U i.succ ∈ positiveSplitTagPiece f s (U 0) δ) ∧
      (∀ i ∉ LR.1, U i.succ ∉ positiveSplitTagPiece f s (U 0) δ) ∧
      (∀ i ∈ LR.2, U i.succ ∈ positiveSplitSiblingPiece f s (U 0) δ) ∧
      ∀ i ∉ LR.2, U i.succ ∉ positiveSplitSiblingPiece f s (U 0) δ := by
  classical
  let L := positiveSplitTagSampleIndices U f s δ
  let R := positiveSplitSiblingSampleIndices U f s δ
  refine ⟨(L, R), ?_, ?_⟩
  · constructor
    · intro i hi
      simpa [L, positiveSplitTagSampleIndices] using hi
    · constructor
      · intro i hi hmem
        apply hi
        simpa [L, positiveSplitTagSampleIndices] using hmem
      · constructor
        · intro i hi
          simpa [R, positiveSplitSiblingSampleIndices] using hi
        · intro i hi hmem
          apply hi
          simpa [R, positiveSplitSiblingSampleIndices] using hmem
  · intro LR hLR
    rcases hLR with ⟨hL, hLnot, hR, hRnot⟩
    apply Prod.ext
    · ext i
      simp only [L, positiveSplitTagSampleIndices, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨hL i, fun hmem => by_contra fun hnot => hLnot i hnot hmem⟩
    · ext i
      simp only [R, positiveSplitSiblingSampleIndices, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨hR i, fun hmem => by_contra fun hnot => hRnot i hnot hmem⟩

/-- Any event depending on finitely many split-piece sample memberships decomposes as the union
of its exact positive/sibling index strata. -/
theorem positiveSplit_exactSampleIndexSets_iUnion {Ω : Type*} {n : ℕ}
    (E Q : Ω → Prop) (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (n + 1) → Ω → I) (δ : Set.Ioi (0 : ℝ)) :
    {ω | E ω ∧ Q ω} =
      ⋃ LR : Finset (Fin n) × Finset (Fin n),
        {ω | E ω ∧
          (∀ i ∈ LR.1, U i.succ ω ∈ positiveSplitTagPiece
            (e ω) (s ω) (U 0 ω) δ) ∧
          (∀ i ∉ LR.1, U i.succ ω ∉ positiveSplitTagPiece
            (e ω) (s ω) (U 0 ω) δ) ∧
          (∀ i ∈ LR.2, U i.succ ω ∈ positiveSplitSiblingPiece
            (e ω) (s ω) (U 0 ω) δ) ∧
          (∀ i ∉ LR.2, U i.succ ω ∉ positiveSplitSiblingPiece
            (e ω) (s ω) (U 0 ω) δ) ∧ Q ω} := by
  classical
  ext ω
  constructor
  · rintro ⟨hE, hQ⟩
    obtain ⟨LR, hLR, _⟩ := existsUnique_positiveSplit_exactSampleIndexSets
      (fun i => U i ω) (e ω) (s ω) δ
    exact Set.mem_iUnion.mpr ⟨LR, ⟨hE, hLR.1, hLR.2.1, hLR.2.2.1,
      hLR.2.2.2, hQ⟩⟩
  · intro hω
    obtain ⟨LR, hLR⟩ := Set.mem_iUnion.mp hω
    rcases hLR with ⟨hE, _, _, _, _, hQ⟩
    exact ⟨hE, hQ⟩

/-- Distinct exact sample-index strata are disjoint. -/
theorem pairwiseDisjoint_positiveSplit_exactSampleIndexStrata {Ω : Type*} {n : ℕ}
    (E Q : Ω → Prop) (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (n + 1) → Ω → I) (δ : Set.Ioi (0 : ℝ)) :
    Set.PairwiseDisjoint (Set.univ : Set (Finset (Fin n) × Finset (Fin n)))
      (fun LR => {ω | E ω ∧
        (∀ i ∈ LR.1, U i.succ ω ∈ positiveSplitTagPiece
          (e ω) (s ω) (U 0 ω) δ) ∧
        (∀ i ∉ LR.1, U i.succ ω ∉ positiveSplitTagPiece
          (e ω) (s ω) (U 0 ω) δ) ∧
        (∀ i ∈ LR.2, U i.succ ω ∈ positiveSplitSiblingPiece
          (e ω) (s ω) (U 0 ω) δ) ∧
        (∀ i ∉ LR.2, U i.succ ω ∉ positiveSplitSiblingPiece
          (e ω) (s ω) (U 0 ω) δ) ∧ Q ω}) := by
  classical
  intro LR₁ _ LR₂ _ hne
  apply Set.disjoint_left.mpr
  intro ω hω₁ hω₂
  obtain ⟨LR₀, _, hUnique⟩ := existsUnique_positiveSplit_exactSampleIndexSets
    (fun i => U i ω) (e ω) (s ω) δ
  have hExact₁ :
      (∀ i ∈ LR₁.1, U i.succ ω ∈ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
      (∀ i ∉ LR₁.1, U i.succ ω ∉ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
      (∀ i ∈ LR₁.2, U i.succ ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ) ∧
      ∀ i ∉ LR₁.2, U i.succ ω ∉ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ :=
    ⟨hω₁.2.1, hω₁.2.2.1, hω₁.2.2.2.1, hω₁.2.2.2.2.1⟩
  have hExact₂ :
      (∀ i ∈ LR₂.1, U i.succ ω ∈ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
      (∀ i ∉ LR₂.1, U i.succ ω ∉ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
      (∀ i ∈ LR₂.2, U i.succ ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ) ∧
      ∀ i ∉ LR₂.2, U i.succ ω ∉ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ :=
    ⟨hω₂.2.1, hω₂.2.2.1, hω₂.2.2.2.1, hω₂.2.2.2.2.1⟩
  have h₁ : LR₁ = LR₀ := hUnique LR₁ hExact₁
  have h₂ : LR₂ = LR₀ := hUnique LR₂ hExact₂
  exact hne (h₁.trans h₂.symm)

/-- The probability of an event on a finite sample vector is the sum of its probabilities over
the measurable exact membership strata. -/
theorem measure_eq_tsum_positiveSplit_exactSampleIndexStrata {Ω : Type*} {n : ℕ}
    [MeasurableSpace Ω] (P : Measure Ω) (E Q : Ω → Prop)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (n + 1) → Ω → I) (δ : Set.Ioi (0 : ℝ))
    (hmeas : ∀ LR : Finset (Fin n) × Finset (Fin n),
      MeasurableSet {ω | E ω ∧
        (∀ i ∈ LR.1, U i.succ ω ∈ positiveSplitTagPiece
          (e ω) (s ω) (U 0 ω) δ) ∧
        (∀ i ∉ LR.1, U i.succ ω ∉ positiveSplitTagPiece
          (e ω) (s ω) (U 0 ω) δ) ∧
        (∀ i ∈ LR.2, U i.succ ω ∈ positiveSplitSiblingPiece
          (e ω) (s ω) (U 0 ω) δ) ∧
        (∀ i ∉ LR.2, U i.succ ω ∉ positiveSplitSiblingPiece
          (e ω) (s ω) (U 0 ω) δ) ∧ Q ω}) :
    P {ω | E ω ∧ Q ω} =
      ∑' LR : Finset (Fin n) × Finset (Fin n),
        P {ω | E ω ∧
          (∀ i ∈ LR.1, U i.succ ω ∈ positiveSplitTagPiece
            (e ω) (s ω) (U 0 ω) δ) ∧
          (∀ i ∉ LR.1, U i.succ ω ∉ positiveSplitTagPiece
            (e ω) (s ω) (U 0 ω) δ) ∧
          (∀ i ∈ LR.2, U i.succ ω ∈ positiveSplitSiblingPiece
            (e ω) (s ω) (U 0 ω) δ) ∧
          (∀ i ∉ LR.2, U i.succ ω ∉ positiveSplitSiblingPiece
            (e ω) (s ω) (U 0 ω) δ) ∧ Q ω} := by
  classical
  rw [positiveSplit_exactSampleIndexSets_iUnion E Q e s U δ]
  exact measure_iUnion
    (by simpa [Set.PairwiseDisjoint, Set.pairwise_univ] using
      pairwiseDisjoint_positiveSplit_exactSampleIndexStrata E Q e s U δ) hmeas

/-- A fixed finite-count event decomposes as a sum over the canonical alive-tag and cell
equivalence patterns. -/
theorem measure_eq_tsum_positiveSplit_canonicalPatternStrata {Ω : Type*} {n : ℕ}
    [MeasurableSpace Ω] (P : Measure Ω) (E Q : Ω → Prop)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (n + 1) → Ω → I) (δ : Set.Ioi (0 : ℝ))
    (hmeas : ∀ code : Finset (Fin (n + 1)) × (Fin (n + 1) → Fin (n + 1)),
      MeasurableSet {ω | E ω ∧
        ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ code.1 code.2 ∧ Q ω}) :
    P {ω | E ω ∧ Q ω} =
      ∑' code : Finset (Fin (n + 1)) × (Fin (n + 1) → Fin (n + 1)),
        P {ω | E ω ∧
          ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ code.1 code.2 ∧ Q ω} := by
  classical
  let Code := Finset (Fin (n + 1)) × (Fin (n + 1) → Fin (n + 1))
  let Stratum (code : Code) : Set Ω := {ω | E ω ∧
    ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ code.1 code.2 ∧ Q ω}
  have hUnion : {ω | E ω ∧ Q ω} = ⋃ code : Code, Stratum code := by
    ext ω
    constructor
    · rintro ⟨hE, hQ⟩
      obtain ⟨J, π, _, hpattern⟩ :=
        positiveSplitHeightCanonicalPatternEvent_cover e s U δ ω
      exact Set.mem_iUnion.mpr ⟨(J, π), ⟨hE, hpattern, hQ⟩⟩
    · intro hω
      obtain ⟨code, hcode⟩ := Set.mem_iUnion.mp hω
      exact ⟨hcode.1, hcode.2.2⟩
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set Code) Stratum := by
    intro code₁ _ code₂ _ hne
    apply Set.disjoint_left.mpr
    intro ω hω₁ hω₂
    have heq := positiveSplitHeightCanonicalPatternEvent_unique e s U δ
      code₁.1 code₂.1 code₁.2 code₂.2 ω hω₁.2.1 hω₂.2.1
    exact hne heq
  rw [hUnion]
  exact measure_iUnion (by simpa [Set.PairwiseDisjoint, Set.pairwise_univ] using hdisj)
    (by
      intro code
      simpa [Stratum] using hmeas code)

/-- The finite-count event decomposes jointly over canonical alive-tag patterns and exact child
sample-index sets. -/
theorem measure_eq_tsum_positiveSplit_patternAndSampleStrata {Ω : Type*} {n : ℕ}
    [MeasurableSpace Ω] (P : Measure Ω) (E Q : Ω → Prop)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (n + 1) → Ω → I) (δ : Set.Ioi (0 : ℝ))
    (hmeas : ∀ (code : Finset (Fin (n + 1)) × (Fin (n + 1) → Fin (n + 1)))
      (LR : Finset (Fin n) × Finset (Fin n)),
      MeasurableSet {ω | E ω ∧
        ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ code.1 code.2 ∧
        (∀ i ∈ LR.1, U i.succ ω ∈ positiveSplitTagPiece
          (e ω) (s ω) (U 0 ω) δ) ∧
        (∀ i ∉ LR.1, U i.succ ω ∉ positiveSplitTagPiece
          (e ω) (s ω) (U 0 ω) δ) ∧
        (∀ i ∈ LR.2, U i.succ ω ∈ positiveSplitSiblingPiece
          (e ω) (s ω) (U 0 ω) δ) ∧
        (∀ i ∉ LR.2, U i.succ ω ∉ positiveSplitSiblingPiece
          (e ω) (s ω) (U 0 ω) δ) ∧ Q ω}) :
    P {ω | E ω ∧ Q ω} =
      ∑' code : Finset (Fin (n + 1)) × (Fin (n + 1) → Fin (n + 1)),
        ∑' LR : Finset (Fin n) × Finset (Fin n),
          P {ω | E ω ∧
            ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ code.1 code.2 ∧
            (∀ i ∈ LR.1, U i.succ ω ∈ positiveSplitTagPiece
              (e ω) (s ω) (U 0 ω) δ) ∧
            (∀ i ∉ LR.1, U i.succ ω ∉ positiveSplitTagPiece
              (e ω) (s ω) (U 0 ω) δ) ∧
            (∀ i ∈ LR.2, U i.succ ω ∈ positiveSplitSiblingPiece
              (e ω) (s ω) (U 0 ω) δ) ∧
            (∀ i ∉ LR.2, U i.succ ω ∉ positiveSplitSiblingPiece
              (e ω) (s ω) (U 0 ω) δ) ∧ Q ω} := by
  classical
  have hOuterMeas (code : Finset (Fin (n + 1)) ×
      (Fin (n + 1) → Fin (n + 1))) :
      MeasurableSet {ω | E ω ∧
        ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ code.1 code.2 ∧ Q ω} := by
    have hAssoc : {ω | E ω ∧
        ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ code.1 code.2 ∧ Q ω} =
        {ω | (E ω ∧
          ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ code.1 code.2) ∧ Q ω} := by
      ext ω
      simp [and_assoc]
    rw [hAssoc, positiveSplit_exactSampleIndexSets_iUnion
      (fun ω => E ω ∧
        ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ code.1 code.2)
      Q e s U δ]
    exact MeasurableSet.iUnion fun LR => by
      simpa [and_assoc] using hmeas code LR
  have hOuter := measure_eq_tsum_positiveSplit_canonicalPatternStrata
    P E Q e s U δ hOuterMeas
  rw [hOuter]
  refine tsum_congr fun code => ?_
  have hInner := measure_eq_tsum_positiveSplit_exactSampleIndexStrata P
    (fun ω => E ω ∧
      ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ code.1 code.2)
    Q e s U δ (by
      intro LR
      simpa [and_assoc] using hmeas code LR)
  simpa [and_assoc] using hInner

/-- With T170 and nonnegative paths, the fixed-count event with any measurable test event
decomposes measurably and additively over all canonical-pattern and exact-sample strata. -/
theorem positiveSplitStoppingHeight_countEvent_patternSample_decomposition
    {Ω : Type*} {n : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (n + 1) → Ω → I) (δ : Set.Ioi (0 : ℝ))
    (hEval : ∀ t : I, Measurable fun ω => e ω t) (hs : Measurable s)
    (hU : ∀ i, Measurable (U i))
    (hinterior : ∀ ω i, U i ω ∈ Set.Ioo (0 : I) 1)
    (hnonneg : ∀ ω x, 0 ≤ e ω x)
    (h170 : LISPowerLaw.Proofs.GateStatements.positiveSplit_measurable)
    (k₁ k₂ : ℕ) (Q : Ω → Prop) (hQ : MeasurableSet {ω | Q ω}) :
    P {ω | positiveSplitStoppingHeight e s (U 0) δ ω < ⊤ ∧
      Set.ncard {i : Fin n | U i.succ ω ∈
        positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} = k₁ ∧
      Set.ncard {i : Fin n | U i.succ ω ∈
        positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k₂ ∧ Q ω} =
      ∑' code : Finset (Fin (n + 1)) × (Fin (n + 1) → Fin (n + 1)),
        ∑' LR : Finset (Fin n) × Finset (Fin n),
          P {ω | positiveSplitStoppingHeight e s (U 0) δ ω < ⊤ ∧
            Set.ncard {i : Fin n | U i.succ ω ∈
              positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} = k₁ ∧
            Set.ncard {i : Fin n | U i.succ ω ∈
              positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k₂ ∧
            ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ code.1 code.2 ∧
            (∀ i ∈ LR.1, U i.succ ω ∈ positiveSplitTagPiece
              (e ω) (s ω) (U 0 ω) δ) ∧
            (∀ i ∉ LR.1, U i.succ ω ∉ positiveSplitTagPiece
              (e ω) (s ω) (U 0 ω) δ) ∧
            (∀ i ∈ LR.2, U i.succ ω ∈ positiveSplitSiblingPiece
              (e ω) (s ω) (U 0 ω) δ) ∧
            (∀ i ∉ LR.2, U i.succ ω ∉ positiveSplitSiblingPiece
              (e ω) (s ω) (U 0 ω) δ) ∧ Q ω} := by
  let E : Ω → Prop := fun ω =>
    positiveSplitStoppingHeight e s (U 0) δ ω < ⊤ ∧
      Set.ncard {i : Fin n | U i.succ ω ∈
        positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} = k₁ ∧
      Set.ncard {i : Fin n | U i.succ ω ∈
        positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k₂
  have hstratum (code : Finset (Fin (n + 1)) ×
      (Fin (n + 1) → Fin (n + 1))) (LR : Finset (Fin n) × Finset (Fin n)) :
      MeasurableSet {ω | E ω ∧
        ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ code.1 code.2 ∧
        (∀ i ∈ LR.1, U i.succ ω ∈ positiveSplitTagPiece
          (e ω) (s ω) (U 0 ω) δ) ∧
        (∀ i ∉ LR.1, U i.succ ω ∉ positiveSplitTagPiece
          (e ω) (s ω) (U 0 ω) δ) ∧
        (∀ i ∈ LR.2, U i.succ ω ∈ positiveSplitSiblingPiece
          (e ω) (s ω) (U 0 ω) δ) ∧
        (∀ i ∉ LR.2, U i.succ ω ∉ positiveSplitSiblingPiece
          (e ω) (s ω) (U 0 ω) δ) ∧ Q ω} := by
    rcases code with ⟨J, π⟩
    by_cases hcode : IsNormalizedTaggedPatternCode J π
    · obtain ⟨hBase, _⟩ :=
        positiveSplitStoppingHeight_countsPattern_exactSamples_T128_measurable
          e s U δ hEval hs hU hinterior hnonneg h170 k₁ k₂ J π hcode LR.1 LR.2
      have hBaseQ : MeasurableSet ({ω | positiveSplitStoppingHeight e s (U 0) δ ω < ⊤ ∧
          Set.ncard {i : Fin n | U i.succ ω ∈
            positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} = k₁ ∧
          Set.ncard {i : Fin n | U i.succ ω ∈
            positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k₂ ∧
          ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ J π} ∩
          {ω | (∀ i ∈ LR.1, U i.succ ω ∈
              positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
            (∀ i ∉ LR.1, U i.succ ω ∉
              positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
            (∀ i ∈ LR.2, U i.succ ω ∈
              positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ) ∧
            ∀ i ∉ LR.2, U i.succ ω ∉
              positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ}) := by
        simpa only [Set.mem_inter_iff, Set.mem_ofPred_eq] using hBase
      have hEq : {ω | E ω ∧
          ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ J π ∧
          (∀ i ∈ LR.1, U i.succ ω ∈ positiveSplitTagPiece
            (e ω) (s ω) (U 0 ω) δ) ∧
          (∀ i ∉ LR.1, U i.succ ω ∉ positiveSplitTagPiece
            (e ω) (s ω) (U 0 ω) δ) ∧
          (∀ i ∈ LR.2, U i.succ ω ∈ positiveSplitSiblingPiece
            (e ω) (s ω) (U 0 ω) δ) ∧
          (∀ i ∉ LR.2, U i.succ ω ∉ positiveSplitSiblingPiece
            (e ω) (s ω) (U 0 ω) δ) ∧ Q ω} =
          ({ω | positiveSplitStoppingHeight e s (U 0) δ ω < ⊤ ∧
            Set.ncard {i : Fin n | U i.succ ω ∈
              positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} = k₁ ∧
            Set.ncard {i : Fin n | U i.succ ω ∈
              positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k₂ ∧
            ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ J π} ∩
          {ω | (∀ i ∈ LR.1, U i.succ ω ∈
              positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
            (∀ i ∉ LR.1, U i.succ ω ∉
              positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ) ∧
            (∀ i ∈ LR.2, U i.succ ω ∈
              positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ) ∧
            ∀ i ∉ LR.2, U i.succ ω ∉
              positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ}) ∩ {ω | Q ω} := by
        ext ω
        simp [E, and_assoc]
      rw [hEq]
      exact hBaseQ.inter hQ
    · simp [positiveSplitHeightCanonicalPatternEvent, hcode]
  simpa [E, and_assoc] using
    measure_eq_tsum_positiveSplit_patternAndSampleStrata P E Q e s U δ hstratum
end LISPowerLaw.Proofs.ChildLaw

end
