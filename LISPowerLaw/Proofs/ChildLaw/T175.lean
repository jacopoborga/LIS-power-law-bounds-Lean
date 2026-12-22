module

public import Mathlib
public import LISPowerLaw.Proofs.GateStatements.INT
public import LISPowerLaw.Proofs.GateStatements.W2
public import LISPowerLaw.Proofs.LowerBoundCells.T172
public import LISPowerLaw.Proofs.CellMeasurability.Minima
public import LISPowerLaw.Proofs.ChildLaw.CountEvent
public import LISPowerLaw.Proofs.LowerBoundCells.Regularity
public import LISPowerLaw.Proofs.ChildLaw.T175Core
public import LISPowerLaw.Proofs.ChildLaw.T175Stopping
public import LISPowerLaw.Proofs.ChildLaw.T175FirstCandidate
public import LISPowerLaw.Proofs.ChildLaw.T175Patterns
public import LISPowerLaw.Proofs.ChildLaw.T175PatternPartition
public import LISPowerLaw.Proofs.ChildLaw.T175MeasurableLIS
public import LISPowerLaw.Proofs.ChildLaw.T175ContinuousExtension
public import LISPowerLaw.Proofs.ChildLaw.T175Signs
public import LISPowerLaw.Proofs.ChildLaw.T175Permutations
public import LISPowerLaw.Proofs.ChildLaw.T175ChildStatistics
public import LISPowerLaw.Proofs.ChildLaw.T175PatternLIS
public import LISPowerLaw.Proofs.ChildLaw.T175T128Premises
public import LISPowerLaw.Proofs.ChildLaw.T175Versions
public import LISPowerLaw.Proofs.ChildLaw.T175FiniteTags
public import LISPowerLaw.Proofs.ChildLaw.T175PatternIndices
public import LISPowerLaw.Proofs.ChildLaw.T175SampleStrata
public import LISPowerLaw.Proofs.ChildLaw.T175FinitePrecedence
public import LISPowerLaw.Proofs.ChildLaw.T175Factor

@[expose] public section

universe u

namespace LISPowerLaw.Proofs.ChildLaw


open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-!
Proof route for T175:
1. Extract the height and child-set measurable extensions from T170; use the extensions only on
   paths `fun t => e ω t`, where `e ω : C(I, ℝ)`.
2. Show `H(δ)` is an exact stopping height for `branchingPast`, including the joint stopping
   measurability required for the count event. If this fails pointwise, construct an a.s.-equal
   stopping height and transfer the event identity.
3. Apply T128 with `k = n + 1` and tags `T, V₀, …, Vₙ₋₁`, summing over alive patterns `(J, π)`.
   Reconstruct the child sign sequence from `cellSignRelation` and the split signs.
4. For arbitrary measurable `B₁`, `B₂`, build the measurable continuous-path extension of the
   joint LIS test. Use the T161 comparison to identify the resulting child LIS events. Establish
   null measurability of the count event before using the factorization identity.

T176 then sums the T175 identity over child counts at least `δn/3`; T177 combines that estimate
with T171, T173, and T174 and handles the finitely many small sample sizes.
-/

/-- Almost every excursion path has the local-minimum regularity needed to encode the candidate
heights in `branchingPast`; this is the pathwise regularity input for the stopping-time route. -/
theorem ae_positiveSplit_regularPathBundle {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P,
      Regularity.HasStrictDistinctInteriorLocalMinima (e ω) ∧
      ExcursionRegularity.HasNoEqualSplit (e ω) ∧
      Dense {m : I | IsLocalMin (fun t : I => e ω t) m} ∧
      (∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < e ω t) ∧
      e ω 0 = 0 ∧ e ω 1 = 0 ∧
      (∀ m : I, IsLocalMin (fun t : I => e ω t) m →
        volume {t : I | e ω t = e ω m} = 0) :=
  LISPowerLaw.Proofs.LowerBoundCells.ae_regularPathBundle e he_meas he
/-- Almost every excursion sample is nonnegative everywhere on the unit interval. -/
theorem ae_positiveSplit_path_nonnegative {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P, ∀ x : I, 0 ≤ e ω x := by
  filter_upwards [ae_positiveSplit_regularPathBundle e he_meas he] with ω hω
  rcases hω with ⟨_, _, _, hint, hzero, hone, _⟩
  intro x
  by_cases hxzero : x = 0
  · rw [hxzero, hzero]
  · by_cases hxone : x = 1
    · rw [hxone, hone]
    · have hxlo : (0 : I) < x := lt_of_le_of_ne x.property.1 (Ne.symm hxzero)
      have hxhi : x < (1 : I) := lt_of_le_of_ne x.property.2 hxone
      exact (hint x hxlo hxhi).le
/-- The event that the split is finite and the two child sample counts equal fixed naturals is
null-measurable. The raw-path extensions are used only at the continuous paths `e ω`. -/
theorem positiveSplit_countEvent_nullMeasurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (p : I) (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (T : Ω → I)
    (V : ℕ → Ω → I) (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hT : HasLaw T (volume : Measure I) P)
    (hV : HasLaw (fun ω i => V i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (h170 : LISPowerLaw.Proofs.GateStatements.positiveSplit_measurable)
    (δ : Set.Ioi (0 : ℝ)) (n k₁ k₂ : ℕ) :
    NullMeasurableSet {ω | positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤ ∧
      Set.ncard {i : Fin n | V i ω ∈ positiveSplitTagPiece (e ω) (s ω) (T ω) δ} = k₁ ∧
      Set.ncard {i : Fin n | V i ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ} = k₂} P := by
  classical
  obtain ⟨g, hg, htraceH⟩ := (h170 δ).1
  obtain ⟨Atag, hAtag, htraceTag⟩ := (h170 δ).2.1
  obtain ⟨Asib, hAsib, htraceSib⟩ := (h170 δ).2.2
  let E : Ω → I → ℝ := fun ω t => e ω t
  have hE : AEMeasurable E P := (measurable_pi_iff.mpr he_meas).aemeasurable
  have hsmeas : AEMeasurable s P := hs.aemeasurable
  have hTmeas : AEMeasurable T P := hT.aemeasurable
  have hBase : AEMeasurable (fun ω => (E ω, s ω, T ω)) P :=
    hE.prodMk (hsmeas.prodMk hTmeas)
  let G : Ω → EReal := fun ω => g (E ω, s ω, T ω)
  have hG : AEMeasurable G P := hg.comp_aemeasurable hBase
  have hGEq : G =ᵐ[P] fun ω => positiveSplitHeight (e ω) (s ω) (T ω) δ := by
    filter_upwards [] with ω
    exact htraceH (e ω) (s ω) (T ω)
  have hH : AEMeasurable (fun ω => positiveSplitHeight (e ω) (s ω) (T ω) δ) P :=
    hG.congr hGEq
  have hHtop : NullMeasurableSet
      {ω | positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤} P :=
    hH.nullMeasurableSet_preimage
      (measurableSet_lt measurable_id measurable_const)
  let Xi (i : Fin n) : Ω → ((I → ℝ) × (ℕ → Sign) × I × I) :=
    fun ω => (E ω, s ω, T ω, V i ω)
  have hXi (i : Fin n) : AEMeasurable (Xi i) P := by
    have hVi : AEMeasurable (fun ω => V i ω) P :=
      hV.aemeasurable.eval i
    exact hE.prodMk (hsmeas.prodMk (hTmeas.prodMk hVi))
  have hTagEvent (i : Fin n) : NullMeasurableSet
      {ω | V i ω ∈ positiveSplitTagPiece (e ω) (s ω) (T ω) δ} P := by
    have hpre : NullMeasurableSet (Xi i ⁻¹' Atag) P :=
      (hXi i).nullMeasurableSet_preimage hAtag
    have heq : Xi i ⁻¹' Atag =
        {ω | V i ω ∈ positiveSplitTagPiece (e ω) (s ω) (T ω) δ} := by
      ext ω
      exact htraceTag (e ω) (s ω) (T ω) (V i ω)
    rw [← heq]
    exact hpre
  have hSibEvent (i : Fin n) : NullMeasurableSet
      {ω | V i ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ} P := by
    have hpre : NullMeasurableSet (Xi i ⁻¹' Asib) P :=
      (hXi i).nullMeasurableSet_preimage hAsib
    have heq : Xi i ⁻¹' Asib =
        {ω | V i ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ} := by
      ext ω
      exact htraceSib (e ω) (s ω) (T ω) (V i ω)
    rw [← heq]
    exact hpre
  have hTagCount := nullMeasurableSet_ncard_membership_eq
    (fun i : Fin n => {ω | V i ω ∈ positiveSplitTagPiece (e ω) (s ω) (T ω) δ})
    hTagEvent k₁
  have hSibCount := nullMeasurableSet_ncard_membership_eq
    (fun i : Fin n => {ω | V i ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ})
    hSibEvent k₂
  change NullMeasurableSet
    ({ω | positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤} ∩
      ({ω | Set.ncard {i : Fin n | V i ω ∈ positiveSplitTagPiece (e ω) (s ω) (T ω) δ} = k₁} ∩
       {ω | Set.ncard {i : Fin n | V i ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ} = k₂})) P
  exact hHtop.inter (hTagCount.inter hSibCount)
private theorem empty_permLIS (perm : Equiv.Perm (Fin 0)) : permLIS perm = 0 := by
  unfold permLIS
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro S _
  exact (Finset.card_le_univ S).trans (by simp)

private theorem empty_permLISOn (z : Fin 0 → I × I) (C : Set I) : permLISOn z C = 0 := by
  rw [permLISOn_eq_inducedPerm_of_membershipFinset z C ∅ (fun i => Fin.elim0 i)]
  exact empty_permLIS _

theorem lwbound_child_law_of_gates (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (T : Ω → I) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hT : HasLaw T (volume : Measure I) P)
    (hTind : IndepFun T (fun ω => ((fun t => e ω t : I → ℝ), s ω)) P)
    (hV : HasLaw (fun ω i => V i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hTV : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω, T ω)) (fun ω i => V i ω) P)
    (h128 : LISPowerLaw.Proofs.GateStatements.excursion_strong_branching.{u})
    (h170 : LISPowerLaw.Proofs.GateStatements.positiveSplit_measurable) :
    ∀ δ : Set.Ioi (0 : ℝ), ∀ n k₁ k₂ : ℕ,
      NullMeasurableSet {ω | positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤ ∧
        Set.ncard {i : Fin n | V i ω ∈ positiveSplitTagPiece (e ω) (s ω) (T ω) δ} = k₁ ∧
        Set.ncard {i : Fin n | V i ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ} = k₂} P ∧
      ∀ B₁ B₂ : Set ℕ,
        P ({ω | positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤ ∧
            Set.ncard {i : Fin n | V i ω ∈ positiveSplitTagPiece (e ω) (s ω) (T ω) δ} = k₁ ∧
            Set.ncard {i : Fin n | V i ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ} =
              k₂} ∩
          {ω | permLISOn (fun i : Fin n => (V i ω, excPsi (e ω) (s ω) (V i ω)))
            (positiveSplitTagPiece (e ω) (s ω) (T ω) δ) ∈ B₁} ∩
          {ω | permLISOn (fun i : Fin n => (V i ω, excPsi (e ω) (s ω) (V i ω)))
            (positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ) ∈ B₂}) =
        P {ω | positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤ ∧
            Set.ncard {i : Fin n | V i ω ∈ positiveSplitTagPiece (e ω) (s ω) (T ω) δ} = k₁ ∧
            Set.ncard {i : Fin n | V i ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ} =
              k₂} *
          P {ω | permLIS (inducedPerm fun i : Fin k₁ =>
            (V i ω, excPsi (e ω) (s ω) (V i ω))) ∈ B₁} *
          P {ω | permLIS (inducedPerm fun i : Fin k₂ =>
            (V i ω, excPsi (e ω) (s ω) (V i ω))) ∈ B₂} := by
  intro δ n k₁ k₂
  constructor
  · exact positiveSplit_countEvent_nullMeasurable P p e s T V he_meas hs hT hV h170 δ n k₁ k₂
  · intro B₁ B₂
    by_cases hn : n = 0
    · subst n
      have hc (S : Set (Fin 0)) : S.ncard = 0 := by
        rw [show S = ∅ by ext i; exact Fin.elim0 i, Set.ncard_empty]
      by_cases hk : 0 = k₁
      · subst k₁
        by_cases hl : 0 = k₂
        · subst k₂
          by_cases hb : 0 ∈ B₁ <;> by_cases hd : 0 ∈ B₂ <;>
            simp [empty_permLISOn, empty_permLIS, hb, hd]
        · simp [hc, hl]
      · simp [hc, hk]
    let W := fun ω i => V i ω
    obtain ⟨f, hf, hfe, hnon⟩ := exists_measurable_nonnegative_path_version e he_meas
      (ae_positiveSplit_path_nonnegative e he_meas he)
    have hfeval := ContinuousMap.measurable_iff_eval.mp hf
    have hfexc := isBrownianExcursion_congr_ae P e f he hfe.symm
    have hraw : (fun ω t => e ω t) =ᵐ[P] (fun ω t => f ω t) := by
      filter_upwards [hfe] with ω hω
      rw [hω]
    obtain ⟨w, T', W', hw, _, _, hsw, hTT, hWW, hwlaw, hTlaw, hWlaw, hew, hTind', hTV'⟩ :=
      exists_measurable_T175_versions p e s T W hs hT hV hes hTind hTV
    have hfw := hew.congr hraw Filter.EventuallyEq.rfl
    have hTi : IndepFun T' (fun ω => ((fun t => f ω t : I → ℝ), w ω)) P := by
      refine hTind'.congr Filter.EventuallyEq.rfl ?_
      filter_upwards [hfe] with ω hω
      rw [hω]
    have hVi : IndepFun (fun ω => ((fun t => f ω t : I → ℝ), w ω, T' ω)) W' P := by
      refine hTV'.congr ?_ Filter.EventuallyEq.rfl
      filter_upwards [hfe] with ω hω
      rw [hω]
    obtain ⟨U, hu, hU, hind, hEq, hint⟩ := exists_T175_finiteTagFamily_goodVersion
      (n := n) p f w T' W' hwlaw hTlaw hTi hWlaw hVi hfeval
    let U' : Fin (n + 1) → Ω → I := fun i ω => U ω i
    have hcoord : ∀ᵐ ω ∂P, U' 0 ω = T ω ∧ ∀ i : Fin n, U' i.succ ω = V i ω := by
      filter_upwards [hEq, hTT, hWW] with ω hω ht hv
      unfold U'
      rw [← hω]
      simp [finiteTagFamily_zero, finiteTagFamily_succ, ← ht, ← hv, W]
    have hpair := ae_T175_parentPrecedence_finPairs (n := n) p hp0 hp1 f w T'
      (fun i ω => W' ω i) hfeval hfexc hwlaw hfw hWlaw hVi
    have hpair' : ∀ᵐ ω ∂P, ∀ i j : Fin n, i ≠ j →
        (ExcPrec (f ω) (w ω) (U' i.succ ω) (U' j.succ ω) ↔
          excPsi (f ω) (w ω) (U' i.succ ω) < excPsi (f ω) (w ω) (U' j.succ ω)) := by
      filter_upwards [hpair, hEq] with ω hp hu'
      intro i j hij
      unfold U'
      rw [← hu', finiteTagFamily_succ, finiteTagFamily_succ]
      exact hp i j hij
    have hreg := (ae_positiveSplit_regularPathBundle f hfeval hfexc).mono fun _ h => h.1
    obtain ⟨hprob, hmass⟩ := reference_order_mass P p hp0 hp1 f w W' hfeval hfexc hwlaw
      hfw hWlaw (indep_pathSigns_samples_of_indep_splitAndSamples f w T' (fun i ω => W' ω i) hVi)
    have hfactor := countEvent_mass P f w U' δ hfeval hw
      (fun i => (measurable_pi_apply i).comp hu) hint hnon h170 p hp0 hp1 hfexc hwlaw
      hfw hU hind h128 (Nat.pos_of_ne_zero hn) hreg hpair' hprob k₁ k₂ B₁ B₂
    have href (k : ℕ) (B : Set ℕ) :
        referenceMass (P.map fun ω => rootState (f ω) (w ω)) k B = sampleMass P e s W k B := by
      refine (hmass k B).trans ?_
      apply measure_congr
      filter_upwards [hfe, hsw, hWW] with ω hω hsω hvω
      simp only [hω, hsω, hvω]
    dsimp only at hfactor
    rw [href, href] at hfactor
    rw [Set.inter_assoc, mul_assoc]
    refine Eq.trans ?_ (hfactor.trans ?_)
    · apply measure_congr
      filter_upwards [hfe, hsw, hcoord] with ω hω hwω hc
      simp only [countEvent, splitSuccess, Set.mem_inter_iff, Set.mem_ofPred_eq,
        positiveSplitStoppingHeight, dite_eq_left (hnon ω), hc.1, hc.2, hω, hwω]
    · apply congrArg (fun a => a * (sampleMass P e s W k₁ B₁ * sampleMass P e s W k₂ B₂))
      apply measure_congr
      filter_upwards [hfe, hsw, hcoord] with ω hω hwω hc
      simp only [countEvent, Set.mem_ofPred_eq, positiveSplitStoppingHeight,
        dite_eq_left (hnon ω), hc.1, hc.2, hω, hwω]

end LISPowerLaw.Proofs.ChildLaw

end
