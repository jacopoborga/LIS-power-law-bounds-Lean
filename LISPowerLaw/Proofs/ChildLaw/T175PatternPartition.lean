module

public import LISPowerLaw.Proofs.ChildLaw.T175Patterns

@[expose] public section

namespace LISPowerLaw.Proofs.ChildLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- The canonical representative of the positive-length cell class of a tag. -/
noncomputable def positiveTaggedCanonicalRepresentative {k : ℕ} (f : C(I, ℝ))
    (U : Fin k → I) (h : ℝ) (J : Finset (Fin k)) (i : Fin k) : Fin k := by
  classical
  if hi : i ∈ J then
    let C := J.filter fun j => U j ∈ taggedCell f (U i) h
    exact if hC : C.Nonempty then C.min' hC else i
  else
    exact i

/-- The least index carrying a fixed label in a proposed finite pattern. -/
noncomputable def positiveTaggedCanonicalCodeLabel {k : ℕ}
    (J : Finset (Fin k)) (π : Fin k → Fin k) (i : Fin k) : Fin k := by
  classical
  if hi : i ∈ J then
    let C := J.filter fun j => π i = π j
    exact if hC : C.Nonempty then C.min' hC else i
  else
    exact i

/-- A static finite code is normalized when each active label is its class's least index and
each inactive label is its own index. -/
def IsNormalizedTaggedPatternCode {k : ℕ} (J : Finset (Fin k)) (π : Fin k → Fin k) : Prop :=
  ∀ i, π i = positiveTaggedCanonicalCodeLabel J π i

/-- For a fixed alive-tag/cell-class pattern, the geometric canonical-label condition is a
static condition on the finite code `(J, π)`. -/
theorem positiveTaggedCanonicalPattern_iff_normalizedCode {k : ℕ} (f : C(I, ℝ))
    (U : Fin k → I) (h : ℝ) (J : Finset (Fin k)) (π : Fin k → Fin k)
    (hactive : ∀ i, i ∈ J ↔ 0 < taggedFragmentLength f (U i) h)
    (hclass : ∀ i, i ∈ J → ∀ j, j ∈ J →
      (U j ∈ taggedCell f (U i) h ↔ π i = π j)) :
    (∀ i, π i = positiveTaggedCanonicalRepresentative f U h J i) ↔
      IsNormalizedTaggedPatternCode J π := by
  classical
  constructor
  · intro hcanonical i
    rw [hcanonical i]
    by_cases hi : i ∈ J
    · let Cg := J.filter fun j => U j ∈ taggedCell f (U i) h
      let Cπ := J.filter fun j => π i = π j
      have hsets : Cg = Cπ := by
        apply Finset.ext
        intro j
        simp only [Cg, Cπ, Finset.mem_filter]
        constructor
        · rintro ⟨hj, hcell⟩
          exact ⟨hj, (hclass i hi j hj).mp hcell⟩
        · rintro ⟨hj, heq⟩
          exact ⟨hj, (hclass i hi j hj).mpr heq⟩
      have hCg : Cg.Nonempty := by
        have hpos := (hactive i).mp hi
        have hne : (taggedCell f (U i) h).Nonempty :=
          (taggedFragmentLength_pos_iff_taggedCell_nonempty f (U i) h).mp hpos
        have hself : U i ∈ taggedCell f (U i) h :=
          mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp hne)
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, hself⟩⟩
      have hCπ : Cπ.Nonempty := by
        refine ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩⟩
        rfl
      have hrepGeom : positiveTaggedCanonicalRepresentative f U h J i =
          Cg.min' hCg := by
        change (if h : i ∈ J then
          if hC : Cg.Nonempty then Cg.min' hC else i else i) = _
        rw [dite_eq_left hi, dite_eq_left hCg]
      have hrepCode : positiveTaggedCanonicalCodeLabel J π i = Cπ.min' hCπ := by
        change (if h : i ∈ J then
          if hC : Cπ.Nonempty then Cπ.min' hC else i else i) = _
        rw [dite_eq_left hi, dite_eq_left hCπ]
      rw [hrepGeom, hrepCode]
      apply le_antisymm
      · exact Finset.min'_le Cg _ (by rw [hsets]; exact Finset.min'_mem Cπ hCπ)
      · exact Finset.min'_le Cπ _ (by rw [← hsets]; exact Finset.min'_mem Cg hCg)
    · simp [positiveTaggedCanonicalRepresentative, positiveTaggedCanonicalCodeLabel, hi]

  · intro hcode i
    rw [hcode i]
    by_cases hi : i ∈ J
    · let Cg := J.filter fun j => U j ∈ taggedCell f (U i) h
      let Cπ := J.filter fun j => π i = π j
      have hsets : Cg = Cπ := by
        apply Finset.ext
        intro j
        simp only [Cg, Cπ, Finset.mem_filter]
        constructor
        · rintro ⟨hj, hcell⟩
          exact ⟨hj, (hclass i hi j hj).mp hcell⟩
        · rintro ⟨hj, heq⟩
          exact ⟨hj, (hclass i hi j hj).mpr heq⟩
      have hpos := (hactive i).mp hi
      have hne : (taggedCell f (U i) h).Nonempty :=
        (taggedFragmentLength_pos_iff_taggedCell_nonempty f (U i) h).mp hpos
      have hself : U i ∈ taggedCell f (U i) h :=
        mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp hne)
      have hCg : Cg.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hself⟩⟩
      have hCπ : Cπ.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
      have hrepGeom : positiveTaggedCanonicalRepresentative f U h J i =
          Cg.min' hCg := by
        change (if h : i ∈ J then
          if hC : Cg.Nonempty then Cg.min' hC else i else i) = _
        rw [dite_eq_left hi, dite_eq_left hCg]
      have hrepCode : positiveTaggedCanonicalCodeLabel J π i = Cπ.min' hCπ := by
        change (if h : i ∈ J then
          if hC : Cπ.Nonempty then Cπ.min' hC else i else i) = _
        rw [dite_eq_left hi, dite_eq_left hCπ]
      rw [hrepGeom, hrepCode]
      apply le_antisymm
      · exact Finset.min'_le Cπ _ (by rw [← hsets]; exact Finset.min'_mem Cg hCg)
      · exact Finset.min'_le Cg _ (by rw [hsets]; exact Finset.min'_mem Cπ hCπ)
    · simp [positiveTaggedCanonicalRepresentative, positiveTaggedCanonicalCodeLabel, hi]

/-- A finite tagged-cell pattern whose labels are the least active indices in their classes;
inactive labels are normalized to their own indices. -/
def IsPositiveTaggedCanonicalPattern {k : ℕ} (f : C(I, ℝ)) (U : Fin k → I) (h : ℝ)
    (J : Finset (Fin k)) (π : Fin k → Fin k) : Prop :=
  (∀ i, i ∈ J ↔ 0 < taggedFragmentLength f (U i) h) ∧
  (∀ i, i ∈ J → ∀ j, j ∈ J →
    (U j ∈ taggedCell f (U i) h ↔ π i = π j)) ∧
  ∀ i, π i = positiveTaggedCanonicalRepresentative f U h J i

/-- Every finite tagged configuration has a unique normalized pattern of alive tags and cell
classes. The finite representative is the least alive tag in its class. -/
theorem positiveTaggedCells_have_unique_canonical_pattern {k : ℕ} (f : C(I, ℝ))
    (U : Fin k → I) (h : ℝ) :
    ∃! pattern : Finset (Fin k) × (Fin k → Fin k),
      IsPositiveTaggedCanonicalPattern f U h pattern.1 pattern.2 := by
  classical
  obtain ⟨J, π₀, hJ, hπ₀⟩ := positiveTaggedCells_have_finite_pattern f U h
  let C (i : Fin k) : Finset (Fin k) := J.filter fun j => U j ∈ taggedCell f (U i) h
  have hself (i : Fin k) (hi : i ∈ J) : U i ∈ taggedCell f (U i) h := by
    have hpos := (hJ i).mp hi
    have hne : (taggedCell f (U i) h).Nonempty :=
      (taggedFragmentLength_pos_iff_taggedCell_nonempty f (U i) h).mp hpos
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp hne)
  have hsymm {i j : Fin k} (hi : i ∈ J) (hj : j ∈ J)
      (hij : U j ∈ taggedCell f (U i) h) : U i ∈ taggedCell f (U j) h := by
    have hcells : taggedCell f (U j) h = taggedCell f (U i) h :=
      FragmentCells.taggedCell_eq_of_mem hij
    rw [hcells]
    exact hself i hi
  have htrans {i j l : Fin k} (hij : U j ∈ taggedCell f (U i) h)
      (hjl : U l ∈ taggedCell f (U j) h) : U l ∈ taggedCell f (U i) h := by
    have hcells : taggedCell f (U j) h = taggedCell f (U i) h :=
      FragmentCells.taggedCell_eq_of_mem hij
    rw [hcells] at hjl
    exact hjl
  have hCne (i : Fin k) (hi : i ∈ J) : (C i).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨hi, hself i hi⟩⟩
  let π : Fin k → Fin k := fun i => positiveTaggedCanonicalRepresentative f U h J i
  have hπ : ∀ i, i ∈ J → ∀ j, j ∈ J →
      (U j ∈ taggedCell f (U i) h ↔ π i = π j) := by
    intro i hi j hj
    constructor
    · intro hij
      have hEq : C i = C j := by
        apply Finset.ext
        intro l
        simp only [C, Finset.mem_filter]
        constructor
        · rintro ⟨hl, hil⟩
          exact ⟨hl, htrans (hsymm hi hj hij) hil⟩
        · rintro ⟨hl, hjl⟩
          exact ⟨hl, htrans hij hjl⟩
      have hreprI : π i = (C i).min' (hCne i hi) := by
        change (if h : i ∈ J then
          if hC : (C i).Nonempty then (C i).min' hC else i else i) = _
        rw [dite_eq_left hi]
        rw [dite_eq_left (hCne i hi)]
      have hreprJ : π j = (C j).min' (hCne j hj) := by
        change (if h : j ∈ J then
          if hC : (C j).Nonempty then (C j).min' hC else j else j) = _
        rw [dite_eq_left hj]
        rw [dite_eq_left (hCne j hj)]
      calc
        π i = (C i).min' (hCne i hi) := hreprI
        _ = (C j).min' (hCne j hj) := by
          apply le_antisymm
          · exact Finset.min'_le (C i) _
              (hEq.symm ▸ Finset.min'_mem (C j) (hCne j hj))
          · exact Finset.min'_le (C j) _
              (hEq ▸ Finset.min'_mem (C i) (hCne i hi))
        _ = π j := hreprJ.symm
    · intro hlabels
      have hri : π i ∈ C i := by
        have hmem : (C i).min' (hCne i hi) ∈ C i := Finset.min'_mem _ _
        change (if h : i ∈ J then
          if hC : (C i).Nonempty then (C i).min' hC else i else i) ∈ C i
        rw [dite_eq_left hi]
        rw [dite_eq_left (hCne i hi)]
        exact hmem
      have hrj : π j ∈ C j := by
        have hmem : (C j).min' (hCne j hj) ∈ C j := Finset.min'_mem _ _
        change (if h : j ∈ J then
          if hC : (C j).Nonempty then (C j).min' hC else j else j) ∈ C j
        rw [dite_eq_left hj]
        rw [dite_eq_left (hCne j hj)]
        exact hmem
      have hri' : π i ∈ J ∧ U (π i) ∈ taggedCell f (U i) h := by
        simpa [C] using hri
      have hrj' : π j ∈ J ∧ U (π j) ∈ taggedCell f (U j) h := by
        simpa [C] using hrj
      have hlabsi : π₀ i = π₀ (π i) := (hπ₀ i hi (π i) hri'.1).mp hri'.2
      have hlabsj : π₀ j = π₀ (π j) := (hπ₀ j hj (π j) hrj'.1).mp hrj'.2
      have hindex : π i = π j := hlabels
      have hbase : π₀ i = π₀ j := by
        calc
          π₀ i = π₀ (π i) := hlabsi
          _ = π₀ (π j) := congrArg π₀ hindex
          _ = π₀ j := hlabsj.symm
      exact (hπ₀ i hi j hj).mpr hbase
  have hpattern : IsPositiveTaggedCanonicalPattern f U h J π := by
    refine ⟨hJ, hπ, ?_⟩
    intro i
    rfl
  refine ⟨(J, π), hpattern, ?_⟩
  rintro ⟨J', π'⟩ hpattern'
  rcases hpattern' with ⟨hJ', hπ', hcanon'⟩
  have hJeq : J' = J := by
    apply Finset.ext
    intro i
    rw [hJ', hJ]
  subst J'
  have hπeq : π' = π := by
    funext i
    exact (hcanon' i).trans rfl
  exact congrArg (fun q : Finset (Fin k) × (Fin k → Fin k) => q) (Prod.ext rfl hπeq)

/-- Keep only the fixed patterns whose finite label code is normalized. -/
noncomputable def positiveSplitHeightCanonicalPatternEvent {Ω : Type*} {k : ℕ}
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin (k + 1) → Ω → I)
    (δ : Set.Ioi (0 : ℝ)) (J : Finset (Fin (k + 1)))
    (π : Fin (k + 1) → Fin (k + 1)) : Set Ω := by
  classical
  exact if IsNormalizedTaggedPatternCode J π then
    positiveSplitHeightPatternEvent e s U δ J π else ∅
/-- The normalized static code turns the alive/class event into the canonical geometric pattern
condition at the split height. -/
theorem positiveSplitHeightCanonicalPatternEvent_iff {Ω : Type*} {k : ℕ}
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (k + 1) → Ω → I) (δ : Set.Ioi (0 : ℝ))
    (J : Finset (Fin (k + 1))) (π : Fin (k + 1) → Fin (k + 1))
    (hcode : IsNormalizedTaggedPatternCode J π) (ω : Ω) :
    ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ J π ↔
      IsPositiveTaggedCanonicalPattern (e ω) (fun i => U i ω)
        (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal J π := by
  rw [positiveSplitHeightCanonicalPatternEvent, ite_eq_left hcode]
  change ((∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω)
        (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal) ∧
      (∀ i, i ∈ J → ∀ j, j ∈ J →
        (U j ω ∈ taggedCell (e ω) (U i ω)
          (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal ↔ π i = π j))) ↔
    ((∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω)
        (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal) ∧
      (∀ i, i ∈ J → ∀ j, j ∈ J →
        (U j ω ∈ taggedCell (e ω) (U i ω)
          (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal ↔ π i = π j)) ∧
      ∀ i, π i = positiveTaggedCanonicalRepresentative (e ω) (fun i => U i ω)
        (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal J i)
  have hbase := positiveTaggedCanonicalPattern_iff_normalizedCode (e ω)
    (fun i => U i ω) (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal J π
  constructor
  · rintro ⟨ha, hc⟩
    exact ⟨ha, hc, (hbase ha hc).mpr hcode⟩
  · rintro ⟨ha, hc, _⟩
    exact ⟨ha, hc⟩

/-- A point belongs to at most one canonical `(J, π)` event at its split height. -/
theorem positiveSplitHeightCanonicalPatternEvent_unique {Ω : Type*} {k : ℕ}
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin (k + 1) → Ω → I)
    (δ : Set.Ioi (0 : ℝ)) (J J' : Finset (Fin (k + 1)))
    (π π' : Fin (k + 1) → Fin (k + 1)) (ω : Ω)
    (hω : ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ J π)
    (hω' : ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ J' π') :
    (J, π) = (J', π') := by
  classical
  have hcode : IsNormalizedTaggedPatternCode J π := by
    by_contra hnot
    simp [positiveSplitHeightCanonicalPatternEvent, hnot] at hω
  have hcode' : IsNormalizedTaggedPatternCode J' π' := by
    by_contra hnot
    simp [positiveSplitHeightCanonicalPatternEvent, hnot] at hω'
  have hcanon := (positiveSplitHeightCanonicalPatternEvent_iff
    e s U δ J π hcode ω).mp hω
  have hcanon' := (positiveSplitHeightCanonicalPatternEvent_iff
    e s U δ J' π' hcode' ω).mp hω'
  obtain ⟨pattern, hpattern, hunique⟩ := positiveTaggedCells_have_unique_canonical_pattern
    (e ω) (fun i => U i ω)
    (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal
  have hEq : (J, π) = pattern := hunique (J, π) hcanon
  have hEq' : (J', π') = pattern := hunique (J', π') hcanon'
  exact hEq.trans hEq'.symm

/-- The normalized fixed-pattern events cover every sample path. Their index type is finite, so
the events form a finite partition of the sample space. -/
theorem positiveSplitHeightCanonicalPatternEvent_cover {Ω : Type*} {k : ℕ}
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin (k + 1) → Ω → I)
    (δ : Set.Ioi (0 : ℝ)) (ω : Ω) :
    ∃ J : Finset (Fin (k + 1)), ∃ π : Fin (k + 1) → Fin (k + 1),
      IsNormalizedTaggedPatternCode J π ∧
      ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ J π := by
  obtain ⟨pattern, hpattern, _⟩ := positiveTaggedCells_have_unique_canonical_pattern
    (e ω) (fun i => U i ω)
    (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal
  rcases pattern with ⟨J, π⟩
  rcases hpattern with ⟨hactive, hclass, hcanonical⟩
  have hcode := (positiveTaggedCanonicalPattern_iff_normalizedCode (e ω)
    (fun i => U i ω) (positiveSplitHeight (e ω) (s ω) (U 0 ω) δ).toReal J π
    hactive hclass).mp hcanonical
  refine ⟨J, π, hcode, ?_⟩
  exact (positiveSplitHeightCanonicalPatternEvent_iff e s U δ J π hcode ω).mpr
    ⟨hactive, hclass, hcanonical⟩

/-- The finite-height, fixed-count stratum intersected with a normalized pattern event is
measurable. This is the ambient `hA` set for its T128 summand. -/
theorem positiveSplitStoppingHeight_canonicalCountsPattern_measurable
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
      ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ J π} := by
  classical
  by_cases hcode : IsNormalizedTaggedPatternCode J π
  · simpa [positiveSplitHeightCanonicalPatternEvent, hcode,
      positiveSplitHeightPatternEvent] using
      positiveSplitStoppingHeight_countsPattern_measurable
        e s U δ hEval hs hU hnonneg h170 k₁ k₂ J π
  · simp [positiveSplitHeightCanonicalPatternEvent, hcode]

/-- On a normalized pattern summand, the stopping height itself is a real witness for the
alive-tag and cell-equivalence conditions required by T128. -/
theorem positiveSplitStoppingHeight_canonicalCountsPattern_spec
    {Ω : Type*} {n : ℕ}
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign)
    (U : Fin (n + 1) → Ω → I) (δ : Set.Ioi (0 : ℝ))
    (hnonneg : ∀ ω x, 0 ≤ e ω x) (k₁ k₂ : ℕ)
    (J : Finset (Fin (n + 1))) (π : Fin (n + 1) → Fin (n + 1))
    (hcode : IsNormalizedTaggedPatternCode J π) :
    ∀ ω ∈ {ω | positiveSplitStoppingHeight e s (U 0) δ ω < ⊤ ∧
      Set.ncard {i : Fin n | U i.succ ω ∈
        positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} = k₁ ∧
      Set.ncard {i : Fin n | U i.succ ω ∈
        positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = k₂ ∧
      ω ∈ positiveSplitHeightCanonicalPatternEvent e s U δ J π},
      ∃ h : ℝ, positiveSplitStoppingHeight e s (U 0) δ ω = (h : EReal) ∧ 0 ≤ h ∧
        (∀ i, i ∈ J ↔ 0 < taggedFragmentLength (e ω) (U i ω) h) ∧
        ∀ i ∈ J, ∀ j ∈ J,
          (U j ω ∈ taggedCell (e ω) (U i ω) h ↔ π i = π j) := by
  intro ω hω
  rcases hω with ⟨hfinite, _, _, hpattern⟩
  have hτ : positiveSplitStoppingHeight e s (U 0) δ ω =
      positiveSplitHeight (e ω) (s ω) (U 0 ω) δ := by
    simp [positiveSplitStoppingHeight, hnonneg ω]
  have hτnonneg : (0 : EReal) ≤ positiveSplitStoppingHeight e s (U 0) δ ω := by
    rw [hτ]
    exact positiveSplitHeight_nonneg (e ω) (s ω) (U 0 ω) δ
  have hnotTop : positiveSplitStoppingHeight e s (U 0) δ ω ≠ ⊤ := ne_of_lt hfinite
  have hnotBot : positiveSplitStoppingHeight e s (U 0) δ ω ≠ ⊥ := by
    intro hbot
    rw [hbot] at hτnonneg
    exact (not_le_of_gt (EReal.bot_lt_coe 0)) hτnonneg
  let h := (positiveSplitStoppingHeight e s (U 0) δ ω).toReal
  have hcast : (h : EReal) = positiveSplitStoppingHeight e s (U 0) δ ω :=
    EReal.coe_toReal hnotTop hnotBot
  have hnonnegReal : 0 ≤ h := by
    apply EReal.coe_le_coe_iff.mp
    rw [hcast]
    exact hτnonneg
  have hpat := (positiveSplitHeightCanonicalPatternEvent_iff
    e s U δ J π hcode ω).mp hpattern
  rcases hpat with ⟨hactive, hclass, _⟩
  refine ⟨h, hcast.symm, hnonnegReal, ?_, ?_⟩
  · intro i
    simpa [h, hτ] using hactive i
  · intro i hi j hj
    simpa [h, hτ] using hclass i hi j hj

end LISPowerLaw.Proofs.ChildLaw

end
