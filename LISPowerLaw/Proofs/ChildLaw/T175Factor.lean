module

public import LISPowerLaw.Proofs.ChildLaw.T175Stratum

/-! Evaluate T128 on one stratum, then sum the disjoint decomposition with the same
two marginal factors on every stratum of the given counts. -/

@[expose] public section

namespace LISPowerLaw.Proofs.ChildLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal


universe u

noncomputable def countEvent {Ω : Type*} {n : ℕ} (e : Ω → C(I, ℝ))
    (s : Ω → ℕ → Sign) (U : Fin (n + 1) → Ω → I) (δ : Set.Ioi (0 : ℝ))
    (k l : ℕ) : Set Ω :=
  {ω | positiveSplitStoppingHeight e s (U 0) δ ω < ⊤ ∧
    Set.ncard {i : Fin n | U i.succ ω ∈ positiveSplitTagPiece (e ω) (s ω) (U 0 ω) δ} = k ∧
    Set.ncard {i : Fin n | U i.succ ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (U 0 ω) δ} = l}

noncomputable def referenceMass (μ : Measure CellState) (k : ℕ) (B : Set ℕ) : ℝ≥0∞ :=
  ((μ.prod (tagLaw k)).map rootBlock) (orderEvent k B)

section
variable {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {n : ℕ} (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin (n + 1) → Ω → I)
  (δ : Set.Ioi (0 : ℝ)) (heval : ∀ t : I, Measurable fun ω => e ω t)
  (hsmeas : Measurable s) (hu : ∀ i, Measurable (U i))
  (hint : ∀ ω i, U i ω ∈ Set.Ioo (0 : I) 1) (hnon : ∀ ω x, 0 ≤ e ω x)
  (h170 : GateStatements.positiveSplit_measurable)

include heval hsmeas hu hint hnon h170

omit [IsProbabilityMeasure P] in
theorem countEvent_sum (k l : ℕ) (Q : Set Ω) (hQ : MeasurableSet Q) :
    P (countEvent e s U δ k l ∩ Q) =
      ∑' c : Finset (Fin (n + 1)) × (Fin (n + 1) → Fin (n + 1)),
        ∑' d : Finset (Fin n) × Finset (Fin n),
          P (splitStratum e s U δ k l c.1 c.2 d.1 d.2 ∩ Q) := by
  simpa only [countEvent, splitStratum, Set.inter_def, Set.mem_ofPred_eq, and_assoc] using
    positiveSplitStoppingHeight_countEvent_patternSample_decomposition P e s U δ
      heval hsmeas hu hint hnon h170 k l (fun ω => ω ∈ Q) hQ

variable (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
  (he : IsBrownianExcursion e P)
  (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
  (hes : IndepFun (fun ω t => e ω t) s P)
  (hU : HasLaw (fun ω i => U i ω)
    (Measure.pi fun _ : Fin (n + 1) => (volume : Measure I)) P)
  (hind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P)
  (h128 : GateStatements.excursion_strong_branching.{u})
  (hn : 0 < n)
  (hreg : ∀ᵐ ω ∂P, Regularity.HasStrictDistinctInteriorLocalMinima (e ω))
  (hpairs : ∀ᵐ ω ∂P, ∀ i j : Fin n, i ≠ j →
    (ExcPrec (e ω) (s ω) (U i.succ ω) (U j.succ ω) ↔
      excPsi (e ω) (s ω) (U i.succ ω) < excPsi (e ω) (s ω) (U j.succ ω)))
  (hprob : IsProbabilityMeasure (P.map fun ω => rootState (e ω) (s ω)))

include hp0 hp1 he hs hes hU hind h128 hn hreg hpairs hprob

theorem splitStratum_mass (k l : ℕ) (J : Finset (Fin (n + 1)))
    (π : Fin (n + 1) → Fin (n + 1)) (L R : Finset (Fin n)) (B D : Set ℕ) :
    let μ := P.map fun ω => rootState (e ω) (s ω)
    let A := splitStratum e s U δ k l J π L R
    P (A ∩ splitSuccess e s U δ B D) = P A * (referenceMass μ k B * referenceMass μ l D) := by
  intro μ A
  by_cases hz : P A = 0
  · rw [measure_mono_null Set.inter_subset_left hz, hz, zero_mul]
  obtain ⟨w, hw, hwreg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hz
    (ae_restrict_of_ae hreg)
  have hc : IsNormalizedTaggedPatternCode J π := by
    by_contra hbad
    have hwc := hw.1.2.2.2
    simp [positiveSplitHeightCanonicalPatternEvent, hbad] at hwc
  obtain ⟨hL, hR⟩ := positiveSplit_exactSampleIndices_are_active e s U δ hnon k l J π hc
    w hw.1 L R hw.2
  obtain ⟨hk, hl⟩ := positiveSplit_exactSampleIndices_card_eq_counts e s U δ k l w
    ⟨hw.1.2.1, hw.1.2.2.1⟩ L R hw.2
  obtain ⟨v, hleft, hright, hne⟩ := stratum_labels hn hnon hc hw hwreg hL hR
  let τ := positiveSplitStoppingHeight e s (U 0) δ
  obtain ⟨ht, _, _, hp⟩ := positiveSplitStoppingHeight_canonicalCountsPattern_T128_premises
    e s U δ heval hsmeas hu hint hnon h170 k l J π hc
  obtain ⟨hA, hAt⟩ := positiveSplitStoppingHeight_countsPattern_exactSamples_T128_measurable
    e s U δ heval hsmeas hu hint hnon h170 k l J π hc L R
  let φ := blockTest (blockIndex L hL) (blockIndex R hR) B D
  have hbranch := h128 P p hp0 hp1 e s _ U heval he hs hes hU hind τ ht J π A hA hAt
    (fun ω hω => hp ω hω.1) φ (measurable_blockTest _ _ _ _)
  have hQ := measurableSet_splitSuccess e s U δ B D
    (ContinuousMap.measurable_iff_eval.mpr heval) hsmeas hu h170
  have hleftInt : P (A ∩ splitSuccess e s U δ B D) =
      ∫⁻ ω in A, φ (fun i => actualRecord (e ω) (s ω) (τ ω).toReal (U i ω)) ∂P := by
    rw [Set.inter_comm, ← Measure.restrict_apply hQ, ← lintegral_indicator_one hQ]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae hreg, ae_restrict_of_ae hpairs]
      with ω hω hregω hpairω
    exact (stratum_test_eq hnon hL hR B D hω hregω hpairω).symm
  have hrightInt := reference_blockTest μ (blockIndex L hL) (blockIndex R hR)
    (fun i => π i) (blockIndex_injective _ _) (blockIndex_injective _ _)
    (π 0) v hleft hright hne B D
  rw [hleftInt]
  refine hbranch.trans (congrArg (fun x => P A * x) ?_)
  exact hrightInt.trans (by rw [hk, hl]; rfl)

theorem countEvent_mass (k l : ℕ) (B D : Set ℕ) :
    let μ := P.map fun ω => rootState (e ω) (s ω)
    let A := countEvent e s U δ k l
    P (A ∩ splitSuccess e s U δ B D) = P A * (referenceMass μ k B * referenceMass μ l D) := by
  have hQ := measurableSet_splitSuccess e s U δ B D
    (ContinuousMap.measurable_iff_eval.mpr heval) hsmeas hu h170
  have hsum := countEvent_sum P e s U δ heval hsmeas hu hint hnon h170 k l
  have hall := hsum Set.univ MeasurableSet.univ
  simp only [Set.inter_univ] at hall
  dsimp only
  rw [hsum _ hQ, hall, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun c => ?_
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun d => splitStratum_mass P e s U δ heval hsmeas hu hint hnon h170
    p hp0 hp1 he hs hes hU hind h128 hn hreg hpairs hprob k l c.1 c.2 d.1 d.2 B D

end

end LISPowerLaw.Proofs.ChildLaw

end

