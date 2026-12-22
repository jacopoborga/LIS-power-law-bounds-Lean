module

public import Mathlib

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonTime

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

def strictPastStepGenerators {E : Type*} [MeasurableSpace E] :
    Set (Set ((ℝ≥0 × E) × Measure (ℝ≥0 × E))) :=
  {s | ∃ C : Set (ℝ≥0 × E), MeasurableSet C ∧ s = Prod.fst ⁻¹' C} ∪
  {s | ∃ (q : ℚ) (A : Set (ℝ≥0 × E)), MeasurableSet A ∧
      ∃ (B : Set ℝ≥0∞), MeasurableSet B ∧ s = {p |
        (if (q : ℝ) < (p.1.1 : ℝ) then
          p.2 (A ∩ {w : ℝ≥0 × E | (w.1 : ℝ) ≤ (q : ℝ)}) else 0) ∈ B}}

@[instance_reducible]
def strictPastStepSigma (E : Type*) [MeasurableSpace E] :
    MeasurableSpace ((ℝ≥0 × E) × Measure (ℝ≥0 × E)) :=
  MeasurableSpace.generateFrom strictPastStepGenerators

def thresholdPatternSet {E ι : Type*} [MeasurableSpace E]
    (S : Finset ι) (q : ι → ℝ) (J : Finset ι) : Set (ℝ≥0 × E) :=
  {z | ∀ i ∈ S, (q i < (z.1 : ℝ) ↔ i ∈ J)}

theorem measurableSet_thresholdPatternSet {E ι : Type*} [MeasurableSpace E]
    (S : Finset ι) (q : ι → ℝ) (J : Finset ι) :
    MeasurableSet (thresholdPatternSet (E := E) S q J) := by
  classical
  unfold thresholdPatternSet
  have hEq : {z : ℝ≥0 × E | ∀ i ∈ S, (q i < (z.1 : ℝ) ↔ i ∈ J)} =
      ⋂ i ∈ S, {z : ℝ≥0 × E | (q i < (z.1 : ℝ) ↔ i ∈ J)} := by
    ext z
    simp
  rw [hEq]
  have htime : Measurable (fun z : ℝ≥0 × E => (z.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp measurable_fst
  refine Finset.measurableSet_biInter S ?_
  intro i hi
  by_cases hJ : i ∈ J
  · simpa [hJ] using (measurableSet_lt measurable_const htime)
  · simpa [hJ] using (measurableSet_le htime measurable_const)

theorem thresholdPatternSet_disjoint {E ι : Type*} [MeasurableSpace E]
    (S : Finset ι) (q : ι → ℝ) {J K : Finset ι}
    (hJS : J ⊆ S) (hKS : K ⊆ S) (hJK : J ≠ K) :
    Disjoint (thresholdPatternSet (E := E) S q J)
      (thresholdPatternSet (E := E) S q K) := by
  apply Set.disjoint_left.mpr
  intro z hzJ hzK
  apply hJK
  ext i
  by_cases hiS : i ∈ S
  · exact (hzJ i hiS).symm.trans (hzK i hiS)
  · have hiJ : i ∉ J := fun hiJ => hiS (hJS hiJ)
    have hiK : i ∉ K := fun hiK => hiS (hKS hiK)
    simp [hiJ, hiK]
theorem thresholdPatternSet_exists_nnreal_cutoff {E ι : Type*} [MeasurableSpace E]
    (S : Finset ι) (q : ι → ℝ) {J : Finset ι}
    (hJS : J ⊆ S) (hJ : J.Nonempty) (hq0 : ∀ i ∈ J, 0 ≤ q i) :
    ∃ a : ℝ≥0, (∀ i ∈ J, q i ≤ (a : ℝ)) ∧
      thresholdPatternSet S q J ⊆ {z : ℝ≥0 × E | a < z.1} := by
  classical
  let Q : Finset ℝ := J.image q
  have hQ : Q.Nonempty := hJ.image q
  let r : ℝ := Q.max' hQ
  have hrmem : r ∈ Q := by
    exact Finset.max'_mem Q hQ
  obtain ⟨i, hi, hqi⟩ := Finset.mem_image.mp hrmem
  have hr0 : 0 ≤ r := hqi ▸ hq0 i hi
  let a : ℝ≥0 := ⟨r, hr0⟩
  refine ⟨a, ?_, ?_⟩
  · intro j hj
    have hjQ : q j ∈ Q := Finset.mem_image.mpr ⟨j, hj, rfl⟩
    change q j ≤ r
    exact Finset.le_max' Q (q j) hjQ
  · intro z hz
    have hqit : q i < (z.1 : ℝ) := (hz i (hJS hi)).mpr hi
    change r < (z.1 : ℝ)
    rw [← hqi]
    exact hqit
theorem Measure.restrict_restrict_Iic_eq_past {E : Type*} [MeasurableSpace E]
    (m : Measure (ℝ≥0 × E)) (a b : ℝ≥0) (hab : a < b) :
    (m.restrict {w : ℝ≥0 × E | w.1 < b}).restrict
      {w : ℝ≥0 × E | w.1 ≤ a} = m.restrict {w | w.1 ≤ a} := by
  have hA : MeasurableSet {w : ℝ≥0 × E | w.1 ≤ a} :=
    measurableSet_le measurable_fst measurable_const
  rw [Measure.restrict_restrict hA]
  congr 1
  ext w
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hle, _⟩
    exact hle
  · intro hle
    exact ⟨hle, hle.trans_lt hab⟩
theorem Measure.restrict_strictPast_apply_eq_iSup_rat {E : Type*} [MeasurableSpace E]
    (m : Measure (ℝ≥0 × E)) (t : ℝ≥0) (s : Set (ℝ≥0 × E))
    (hs : MeasurableSet s) :
    (m.restrict {w : ℝ≥0 × E | w.1 < t}) s =
      ⨆ q : ℚ, if (q : ℝ) < (t : ℝ) then
        m (s ∩ {w : ℝ≥0 × E | (w.1 : ℝ) ≤ (q : ℝ)}) else 0 := by
  classical
  let A : ℚ → Set (ℝ≥0 × E) := fun q =>
    s ∩ {w | (w.1 : ℝ) ≤ (q : ℝ)}
  let T : Set ℚ := {q | (q : ℝ) < (t : ℝ)}
  have hTcount : T.Countable := Set.Countable.mono (Set.subset_univ T) Set.countable_univ
  have hTdirected : DirectedOn (fun q₁ q₂ : ℚ => A q₁ ⊆ A q₂) T := by
    intro q₁ hq₁ q₂ hq₂
    change (q₁ : ℝ) < (t : ℝ) at hq₁
    change (q₂ : ℝ) < (t : ℝ) at hq₂
    refine ⟨max q₁ q₂, ?_, ?_, ?_⟩
    · change ((max q₁ q₂ : ℚ) : ℝ) < (t : ℝ)
      exact_mod_cast (max_lt hq₁ hq₂)
    · intro w hw
      refine ⟨hw.1, ?_⟩
      change (w.1 : ℝ) ≤ ((max q₁ q₂ : ℚ) : ℝ)
      exact le_trans hw.2 (by exact_mod_cast (le_max_left q₁ q₂))
    · intro w hw
      refine ⟨hw.1, ?_⟩
      change (w.1 : ℝ) ≤ ((max q₁ q₂ : ℚ) : ℝ)
      exact le_trans hw.2 (by exact_mod_cast (le_max_right q₁ q₂))
  have hUnion : s ∩ {w : ℝ≥0 × E | w.1 < t} = ⋃ q ∈ T, A q := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hws, hwt⟩
      obtain ⟨q, hwq, hqt⟩ := exists_rat_btwn
        (show (w.1 : ℝ) < (t : ℝ) by exact_mod_cast hwt)
      exact ⟨q, hqt, hws, le_of_lt hwq⟩
    · rintro ⟨q, hqt, hws, hwq⟩
      change (q : ℝ) < (t : ℝ) at hqt
      exact ⟨hws, by exact_mod_cast lt_of_le_of_lt hwq hqt⟩
  have hsup_eq : (⨆ q : ℚ, if (q : ℝ) < (t : ℝ) then m (A q) else 0) =
      ⨆ q ∈ T, m (A q) := by
    apply le_antisymm
    · apply iSup_le
      intro q
      by_cases hq : q ∈ T
      · change (q : ℝ) < (t : ℝ) at hq
        rw [ite_eq_left hq]
        exact le_iSup_of_le q (le_iSup_of_le hq le_rfl)
      · change ¬ ((q : ℝ) < (t : ℝ)) at hq
        simp [hq]
    · apply iSup₂_le
      intro q hq
      change (q : ℝ) < (t : ℝ) at hq
      exact le_iSup_of_le q (by simp [hq])
  calc
    (m.restrict {w : ℝ≥0 × E | w.1 < t}) s =
        m (s ∩ {w : ℝ≥0 × E | w.1 < t}) := Measure.restrict_apply hs
    _ = m (⋃ q ∈ T, A q) := congrArg m hUnion
    _ = ⨆ q ∈ T, m (A q) := measure_biUnion_eq_iSup hTcount hTdirected
    _ = ⨆ q : ℚ, if (q : ℝ) < (t : ℝ) then m (A q) else 0 := hsup_eq.symm
theorem measurable_strictPast_step_term {E : Type*} [MeasurableSpace E]
    (q : ℚ) (A : Set (ℝ≥0 × E)) (hA : MeasurableSet A) :
    Measurable[strictPastStepSigma E] (fun p : (ℝ≥0 × E) × Measure (ℝ≥0 × E) =>
      if (q : ℝ) < (p.1.1 : ℝ) then
        p.2 (A ∩ {w : ℝ≥0 × E | (w.1 : ℝ) ≤ (q : ℝ)}) else 0) := by
  intro B hB
  exact MeasurableSpace.measurableSet_generateFrom
    (Or.inr ⟨q, A, hA, B, hB, rfl⟩)

theorem measurable_strictPast_restriction_stepSigma {E : Type*} [MeasurableSpace E] :
    Measurable[strictPastStepSigma E]
      (fun p : (ℝ≥0 × E) × Measure (ℝ≥0 × E) =>
        (p.1, p.2.restrict {w : ℝ≥0 × E | w.1 < p.1.1})) := by
  have htime : Measurable[strictPastStepSigma E]
      (fun p : (ℝ≥0 × E) × Measure (ℝ≥0 × E) => p.1) := by
    intro C hC
    exact MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨C, hC, rfl⟩)
  have hrest : Measurable[strictPastStepSigma E]
      (fun p : (ℝ≥0 × E) × Measure (ℝ≥0 × E) =>
        p.2.restrict {w : ℝ≥0 × E | w.1 < p.1.1}) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have hEval : (fun p : (ℝ≥0 × E) × Measure (ℝ≥0 × E) =>
        (p.2.restrict {w : ℝ≥0 × E | w.1 < p.1.1}) A) =
        fun p => ⨆ q : ℚ, if (q : ℝ) < (p.1.1 : ℝ) then
          p.2 (A ∩ {w : ℝ≥0 × E | (w.1 : ℝ) ≤ (q : ℝ)}) else 0 := by
      funext p
      exact Measure.restrict_strictPast_apply_eq_iSup_rat p.2 p.1.1 A hA
    rw [hEval]
    exact Measurable.iSup fun q => measurable_strictPast_step_term q A hA
  exact htime.prodMk hrest

theorem measurable_comp_strictPast_restriction_stepSigma {E : Type*}
    [MeasurableSpace E]
    {G : ((ℝ≥0 × E) × Measure (ℝ≥0 × E)) → ℝ≥0∞} (hG : Measurable G) :
    Measurable[strictPastStepSigma E]
      (fun p : (ℝ≥0 × E) × Measure (ℝ≥0 × E) =>
        G (p.1, p.2.restrict {w : ℝ≥0 × E | w.1 < p.1.1})) := by
  exact hG.comp measurable_strictPast_restriction_stepSigma
theorem measurable_restrict_strictPast {E : Type*} [MeasurableSpace E] :
    Measurable (fun p : (ℝ≥0 × E) × Measure (ℝ≥0 × E) =>
      p.2.restrict {w : ℝ≥0 × E | w.1 < p.1.1}) := by
  classical
  let A : Set (ℝ≥0 × E) → ℚ → Set (ℝ≥0 × E) := fun s q =>
    s ∩ {w | (w.1 : ℝ) ≤ (q : ℝ)}
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have htime : Measurable (fun p : (ℝ≥0 × E) × Measure (ℝ≥0 × E) =>
      (p.1.1 : ℝ)) := by fun_prop
  have hA (q : ℚ) : MeasurableSet (A s q) := by
    apply hs.inter
    exact measurableSet_le (by fun_prop) measurable_const
  have hcoord (q : ℚ) :
      Measurable (fun p : (ℝ≥0 × E) × Measure (ℝ≥0 × E) => p.2 (A s q)) :=
    (Measure.measurable_coe (hA q)).comp measurable_snd
  have hterm (q : ℚ) : Measurable (fun p : (ℝ≥0 × E) × Measure (ℝ≥0 × E) =>
      if (q : ℝ) < (p.1.1 : ℝ) then p.2 (A s q) else 0) := by
    apply Measurable.ite
    · exact measurableSet_lt measurable_const htime
    · exact hcoord q
    · exact measurable_const
  have hsup : Measurable (fun p : (ℝ≥0 × E) × Measure (ℝ≥0 × E) =>
      ⨆ q : ℚ, if (q : ℝ) < (p.1.1 : ℝ) then p.2 (A s q) else 0) :=
    Measurable.iSup hterm
  have hEval (p : (ℝ≥0 × E) × Measure (ℝ≥0 × E)) :
      (p.2.restrict {w : ℝ≥0 × E | w.1 < p.1.1}) s =
        ⨆ q : ℚ, if (q : ℝ) < (p.1.1 : ℝ) then p.2 (A s q) else 0 := by
    let T : Set ℚ := {q | (q : ℝ) < (p.1.1 : ℝ)}
    have hTcount : T.Countable := Set.Countable.mono (Set.subset_univ T) Set.countable_univ
    have hTdirected : DirectedOn (fun q₁ q₂ : ℚ => A s q₁ ⊆ A s q₂) T := by
      intro q₁ hq₁ q₂ hq₂
      change (q₁ : ℝ) < (p.1.1 : ℝ) at hq₁
      change (q₂ : ℝ) < (p.1.1 : ℝ) at hq₂
      refine ⟨max q₁ q₂, ?_, ?_, ?_⟩
      · change ((max q₁ q₂ : ℚ) : ℝ) < (p.1.1 : ℝ)
        exact_mod_cast (max_lt hq₁ hq₂)
      · intro w hw
        refine ⟨hw.1, ?_⟩
        change (w.1 : ℝ) ≤ ((max q₁ q₂ : ℚ) : ℝ)
        exact le_trans hw.2 (by exact_mod_cast (le_max_left q₁ q₂))
      · intro w hw
        refine ⟨hw.1, ?_⟩
        change (w.1 : ℝ) ≤ ((max q₁ q₂ : ℚ) : ℝ)
        exact le_trans hw.2 (by exact_mod_cast (le_max_right q₁ q₂))
    have hUnion : s ∩ {w : ℝ≥0 × E | w.1 < p.1.1} = ⋃ q ∈ T, A s q := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨hws, hwt⟩
        obtain ⟨q, hwq, hqz⟩ := exists_rat_btwn (show (w.1 : ℝ) < (p.1.1 : ℝ) by exact_mod_cast hwt)
        exact ⟨q, hqz, hws, le_of_lt hwq⟩
      · rintro ⟨q, hqz, hws, hwq⟩
        change (q : ℝ) < (p.1.1 : ℝ) at hqz
        exact ⟨hws, by exact_mod_cast lt_of_le_of_lt hwq hqz⟩
    have hsup_eq : (⨆ q : ℚ, if (q : ℝ) < (p.1.1 : ℝ) then p.2 (A s q) else 0) =
        ⨆ q ∈ T, p.2 (A s q) := by
      apply le_antisymm
      · apply iSup_le
        intro q
        by_cases hq : q ∈ T
        · change (q : ℝ) < (p.1.1 : ℝ) at hq
          rw [ite_eq_left hq]
          exact le_iSup_of_le q (le_iSup_of_le hq le_rfl)
        · change ¬ ((q : ℝ) < (p.1.1 : ℝ)) at hq
          simp [hq]
      · apply iSup₂_le
        intro q hq
        change (q : ℝ) < (p.1.1 : ℝ) at hq
        exact le_iSup_of_le q (by simp [hq])
    calc
      (p.2.restrict {w : ℝ≥0 × E | w.1 < p.1.1}) s =
          p.2 (s ∩ {w : ℝ≥0 × E | w.1 < p.1.1}) :=
        Measure.restrict_apply hs
      _ = p.2 (⋃ q ∈ T, A s q) := congrArg p.2 hUnion
      _ = ⨆ q ∈ T, p.2 (A s q) := measure_biUnion_eq_iSup hTcount hTdirected
      _ = ⨆ q : ℚ, if (q : ℝ) < (p.1.1 : ℝ) then p.2 (A s q) else 0 := hsup_eq.symm
  have hEq : (fun p : (ℝ≥0 × E) × Measure (ℝ≥0 × E) =>
      (p.2.restrict {w : ℝ≥0 × E | w.1 < p.1.1}) s) =
        fun p => ⨆ q : ℚ,
          if (q : ℝ) < (p.1.1 : ℝ) then p.2 (A s q) else 0 := by
    funext p
    exact hEval p
  rw [hEq]
  exact hsup
end LISPowerLaw.Proofs.PoissonTime

end
