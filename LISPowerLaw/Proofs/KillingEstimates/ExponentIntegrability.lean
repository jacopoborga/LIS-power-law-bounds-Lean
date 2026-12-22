module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D12_ratInterval
public import LISPowerLaw.Proofs.GateStatements.INT
public import LISPowerLaw.Proofs.FragmentCells.Core
public import LISPowerLaw.Proofs.GateLemmas.InfrastructureW2
public import LISPowerLaw.Proofs.KillingEstimates.LampertiArea
public import LISPowerLaw.Proofs.KillingEstimates.ExponentialPassage

/-! A nonzero Bochner exponent identity forces integrability of its integrand. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open LISPowerLaw
open scoped unitInterval NNReal ENNReal

namespace LISPowerLaw.Proofs.KillingEstimates

universe u

/-- Convert a subordinator-height threshold into a strict first-passage crossing. -/
theorem exp_neg_lt_iff_neg_log_lt {z ε : ℝ} (hε : 0 < ε) :
    Real.exp (-z) < ε ↔ -Real.log ε < z := by
  rw [← Real.exp_log hε, Real.exp_lt_exp]
  simp only [Real.log_exp]
  constructor <;> intro h <;> linarith

theorem taggedHittingTime_lt_iff_exists_height
    (e : C(I, ℝ)) (t : I) (ε : Set.Ioi (0 : ℝ)) (b : ℝ) :
    taggedHittingTime e t ε < b ↔
      ∃ h : ℝ, 0 < h ∧ taggedFragmentLength e t h < ε ∧ h < b := by
  let A : Set ℝ := {h | 0 < h ∧ taggedFragmentLength e t h < ε}
  have hA := taggedHittingTime_set_nonempty e t ε
  change sInf A < b ↔ _
  simpa [A, and_assoc] using csInf_lt_iff hA.2 hA.1

/-- Enlarging the allowed fragment length can only move the first hitting height down. -/
theorem taggedHittingTime_antitone_epsilon
    (e : C(I, ℝ)) (t : I) (ε₁ ε₂ : Set.Ioi (0 : ℝ))
    (hε : (ε₁ : ℝ) ≤ ε₂) :
    taggedHittingTime e t ε₂ ≤ taggedHittingTime e t ε₁ := by
  unfold taggedHittingTime
  apply csInf_le_csInf (taggedHittingTime_set_nonempty e t ε₂).2
    (taggedHittingTime_set_nonempty e t ε₁).1
  intro h hh
  exact ⟨hh.1, lt_of_lt_of_le hh.2 hε⟩

/-- The survival event is monotone in the fragment threshold. -/
theorem taggedSurvival_mono_epsilon
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I) (ε₁ ε₂ : Set.Ioi (0 : ℝ))
    (hε : (ε₁ : ℝ) ≤ ε₂)
    (hSurvive : (taggedHittingTime e t ε₁ : EReal) < taggedKillingHeight e s t) :
    (taggedHittingTime e t ε₂ : EReal) < taggedKillingHeight e s t := by
  have htime := taggedHittingTime_antitone_epsilon e t ε₁ ε₂ hε
  exact lt_of_le_of_lt (by exact_mod_cast htime) hSurvive

/-- A surviving threshold has a concrete height below the killing height. -/
theorem taggedSurvival_iff_exists_height
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I) (ε : Set.Ioi (0 : ℝ)) :
    (taggedHittingTime e t ε : EReal) < taggedKillingHeight e s t ↔
      ∃ h : ℝ, 0 < h ∧ taggedFragmentLength e t h < ε ∧
        (h : EReal) < taggedKillingHeight e s t := by
  constructor
  · intro hSurvive
    obtain ⟨b, hHitb, hbKill⟩ := EReal.exists_between_coe_real hSurvive
    have hHitb' : taggedHittingTime e t ε < b := by exact_mod_cast hHitb
    obtain ⟨h, hh0, hhε, hhb⟩ :=
      taggedHittingTime_lt_iff_exists_height e t ε b |>.mp hHitb'
    exact ⟨h, hh0, hhε, lt_trans (by exact_mod_cast hhb) hbKill⟩
  · rintro ⟨h, hh0, hhε, hhKill⟩
    have hHit : taggedHittingTime e t ε ≤ h := by
      apply csInf_le (taggedHittingTime_set_nonempty e t ε).2
      exact ⟨hh0, hhε⟩
    exact lt_of_le_of_lt (by exact_mod_cast hHit) hhKill

/-- If the hitting time lies inside the excursion, choose its surviving height there too. -/
theorem taggedSurvival_has_domain_height
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I) (ε : Set.Ioi (0 : ℝ))
    (hSurvive : (taggedHittingTime e t ε : EReal) < taggedKillingHeight e s t)
    (hHitEnd : (taggedHittingTime e t ε : EReal) < (e t : EReal)) :
    ∃ h : ℝ, 0 < h ∧ taggedFragmentLength e t h < ε ∧ h < e t ∧
      (h : EReal) < taggedKillingHeight e s t := by
  obtain ⟨b₁, h₁a, h₁b⟩ := EReal.exists_between_coe_real hSurvive
  obtain ⟨b₂, h₂a, h₂b⟩ := EReal.exists_between_coe_real hHitEnd
  let b := min b₁ b₂
  have htb : taggedHittingTime e t ε < b := by
    have h₁a' : taggedHittingTime e t ε < b₁ := by exact_mod_cast h₁a
    have h₂a' : taggedHittingTime e t ε < b₂ := by exact_mod_cast h₂a
    exact lt_min h₁a' h₂a'
  obtain ⟨h, hh0, hhε, hhb⟩ :=
    taggedHittingTime_lt_iff_exists_height e t ε b |>.mp htb
  have hbE : b < e t := by
    have hb₂ : b₂ < e t := by exact_mod_cast h₂b
    exact lt_of_le_of_lt (min_le_right _ _) hb₂
  have hbe : (b : EReal) < (e t : EReal) := by exact_mod_cast hbE
  have hbk : (b : EReal) < taggedKillingHeight e s t := by
    have hmin : (b : EReal) ≤ (b₁ : EReal) := by
      exact_mod_cast (min_le_left b₁ b₂)
    exact lt_of_le_of_lt hmin h₁b
  exact ⟨h, hh0, hhε, lt_trans hhb hbE,
    lt_trans (by exact_mod_cast hhb) hbk⟩

/-- At a regular positive tag, the threshold is reached before the excursion endpoint. -/
theorem taggedHittingTime_lt_endpoint_of_regular
    (e : C(I, ℝ)) (t : I) (hreg : IsRegularPoint e t) (hpos : 0 < e t)
    (ε : Set.Ioi (0 : ℝ)) :
    (taggedHittingTime e t ε : EReal) < (e t : EReal) := by
  have h := FragmentCells.taggedHittingTime_lt_of_isRegularPoint hreg hpos ε
  exact_mod_cast h.1

/-- An independent uniform tag avoids the null set of nonregular points almost surely. -/
theorem ae_regular_uniform_tag
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P) (hU : HasLaw U (volume : Measure I) P)
    (hEU : IndepFun e U P) : ∀ᵐ ω ∂P, IsRegularPoint (e ω) (U ω) := by
  have heC : Measurable e := Regularity.measurable_continuous_sample he_meas
  have hregularPath := Regularity.ae_volume_not_isRegularPoint he_meas he
  let μU : Measure I := P.map U
  have heLaw : HasLaw e (P.map e) P := ⟨heC.aemeasurable, rfl⟩
  have hbad : ∀ᵐ f : C(I, ℝ) ∂(P.map e),
      (volume : Measure I) {t : I | ¬ IsRegularPoint f t} = 0 := by
    rw [← heLaw.ae_iff
      (measurableSet_setOfPred.1 Regularity.measurableSet_volume_not_isRegularPoint)]
    exact hregularPath
  have hprod : ∀ᵐ f : C(I, ℝ) ∂(P.map e), ∀ᵐ t ∂μU, IsRegularPoint f t := by
    filter_upwards [hbad] with f hf
    have hreg : ∀ᵐ t : I ∂(volume : Measure I), IsRegularPoint f t := by
      rw [ae_iff]
      exact hf
    simpa only [μU, hU.map_eq] using hreg
  have hregularJoint := Lemma22.ae_pair_of_indep_of_ae_product e U
    heC.aemeasurable hU.aemeasurable hEU
    (fun f t => IsRegularPoint f t)
    Setup.measurableSet_isRegularPoint_joint hprod
  simpa using hregularJoint

/-- Independence of the coordinate-function path transfers to its continuous-map form. -/
theorem indepFun_continuousMap_of_coe
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (hInd : IndepFun (fun ω => ((fun t : I => e ω t), s ω)) U P) :
    IndepFun (fun ω => (e ω, s ω)) U P := by
  let pathState : Ω → (I → ℝ) × (ℕ → Sign) :=
    fun ω => ((fun t : I => e ω t), s ω)
  let X : Ω → C(I, ℝ) × (ℕ → Sign) := fun ω => (e ω, s ω)
  let mPath : MeasurableSpace ((I → ℝ) × (ℕ → Sign)) := inferInstance
  let mState : MeasurableSpace (C(I, ℝ) × (ℕ → Sign)) := inferInstance
  have heAlt : Measurable[mPath.comap pathState, inferInstance] e := by
    apply (@ContinuousMap.measurable_iff_eval I ℝ _ _ _ _ _ _ _ _ Ω
      (mPath.comap pathState) e).2
    intro t
    exact (measurable_pi_apply t).comp
      (measurable_fst.comp (comap_measurable pathState))
  have hsAlt : Measurable[mPath.comap pathState, inferInstance] s :=
    measurable_snd.comp (comap_measurable pathState)
  have hXAlt : Measurable[mPath.comap pathState, mState] X := heAlt.prodMk hsAlt
  rw [IndepFun_iff] at hInd ⊢
  intro a b ha hb
  rcases ha with ⟨a', ha', haEq⟩
  have haY : MeasurableSet[mPath.comap pathState] a := by
    rw [← haEq]
    exact hXAlt ha'
  exact hInd a b haY hb

/-- Uniform tags remain regular when independent of the coordinate path and signs. -/
theorem ae_regular_uniform_tag_of_process_independence
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P) (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun U (fun ω => ((fun t : I => e ω t), s ω)) P) :
    ∀ᵐ ω ∂P, IsRegularPoint (e ω) (U ω) := by
  have hPathInd : IndepFun (fun ω => (e ω, s ω)) U P :=
    indepFun_continuousMap_of_coe e s U hU_ind.symm
  have hEU : IndepFun e U P := hPathInd.comp measurable_fst measurable_id
  exact ae_regular_uniform_tag P e U he_meas he hU hEU

private theorem iInf_prop_lt_iff {α : Type*} [CompleteLinearOrder α]
    (p : Prop) [Decidable p] (a b : α) : (⨅ _ : p, a) < b ↔ p ∧ a < b := by
  by_cases hp : p <;> simp [hp]

/-- A first-passage infimum lies below a time exactly when a strict crossing occurs before
that time. -/
theorem firstPassageTime_lt_iff_exists_crossing
    (ξ : ℝ≥0 → ℝ) (x : ℝ) (t : ℝ≥0∞) :
    firstPassageTime ξ x < t ↔
      ∃ s : ℝ≥0, 0 < s ∧ x < ξ s ∧ (s : ℝ≥0∞) < t := by
  unfold firstPassageTime
  change (⨅ s : ℝ≥0, ⨅ (_ : 0 < s ∧ x < ξ s), (s : ℝ≥0∞)) < t ↔ _
  rw [iInf_lt_iff]
  simp only [iInf_prop_lt_iff, and_assoc]

/-- Tagged fragment lengths are bounded by the total unit-interval volume. -/
theorem taggedFragmentLength_le_one (e : C(I, ℝ)) (t : I) (h : ℝ) :
    taggedFragmentLength e t h ≤ 1 := by
  have hmeasure : (volume : Measure I) (taggedCell e t h) ≤ 1 := by
    calc
      _ ≤ volume (Set.univ : Set I) := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  calc
    taggedFragmentLength e t h = ((volume : Measure I) (taggedCell e t h)).toReal := rfl
    _ ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hmeasure
    _ = 1 := ENNReal.toReal_one

/-- The real version of the tagged Lamperti process is nonnegative. -/
theorem taggedLampertiXi_toReal_nonneg (e : C(I, ℝ)) (t : I) (u : ℝ≥0) :
    0 ≤ (taggedLampertiXi e t u).toReal := by
  unfold taggedLampertiXi
  dsimp only
  split_ifs with hzero
  · simp
  · rw [EReal.toReal_coe]
    apply neg_nonneg.mpr
    apply Real.log_nonpos
    · exact ENNReal.toReal_nonneg
    · exact taggedFragmentLength_le_one e t _

/-- Almost sure finiteness of the Lamperti process forces the tag to have positive height. -/
theorem positive_tag_of_taggedLampertiXi_finite
    (e : C(I, ℝ)) (t : I)
    (hfinite : ∀ u : ℝ≥0, taggedLampertiXi e t u ≠ ⊤) : 0 < e t := by
  by_contra hnot
  have hnonpos : e t ≤ 0 := le_of_not_gt hnot
  have htop := taggedLampertiXi_absorbed e t hnonpos (0 : ℝ≥0)
  exact hfinite 0 htop
/-- The T119 fragment formula and T122 killing-time equivalence give the forward passage event. -/
theorem taggedSurvival_implies_taggedXi_passage
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I) (ε : Set.Ioi (0 : ℝ)) (K : ℝ≥0∞)
    (hSurvive : (taggedHittingTime e t ε : EReal) < taggedKillingHeight e s t)
    (hreg : IsRegularPoint e t) (hpos : 0 < e t)
    (hFragment : ∀ h (hh0 : 0 < h), h < e t →
      taggedFragmentLength e t h = Real.exp (-
        (taggedLampertiXi e t
          (lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal)
            ⟨h, le_of_lt hh0⟩).toNNReal).toReal))
    (hClockFinite : ∀ h (hh : 0 ≤ h), h < e t →
      lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal) ⟨h, hh⟩ ≠ ⊤)
    (hKill : ∀ h (hh : 0 ≤ h), h < e t →
      ((h : EReal) < taggedKillingHeight e s t ↔
        lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal) ⟨h, hh⟩ < K)) :
    firstPassageTime (fun u => (taggedLampertiXi e t u).toReal) (-Real.log ε) < K := by
  have hHitEnd := taggedHittingTime_lt_endpoint_of_regular e t hreg hpos ε
  obtain ⟨h, hh0, hhε, hhEnd, hhKill⟩ :=
    taggedSurvival_has_domain_height e s t ε hSurvive hHitEnd
  let ξ : ℝ≥0 → ℝ := fun u => (taggedLampertiXi e t u).toReal
  let τ : ℝ≥0∞ := lampertiTimeChange ξ ⟨h, hh0.le⟩
  have hτpos : 0 < τ :=
    lampertiTimeChange_pos_of_nonneg ξ ⟨h, hh0.le⟩ hh0
      (fun u => taggedLampertiXi_toReal_nonneg e t u)
  have hτfinite : τ ≠ ⊤ := hClockFinite h hh0.le hhEnd
  have hτkill : τ < K := (hKill h hh0.le hhEnd).mp hhKill
  have hρpos : 0 < τ.toNNReal := ENNReal.toNNReal_pos hτpos.ne' hτfinite
  have hρkill : (τ.toNNReal : ℝ≥0∞) < K := by
    rw [ENNReal.coe_toNNReal hτfinite]
    exact hτkill
  have hcross : -Real.log (ε : ℝ) < ξ τ.toNNReal := by
    apply (exp_neg_lt_iff_neg_log_lt ε.2).mp
    rw [← hFragment h hh0 hhEnd]
    exact hhε
  rw [firstPassageTime_lt_iff_exists_crossing]
  exact ⟨τ.toNNReal, hρpos, hcross, hρkill⟩

/-- Equal paths before killing have the same first passage before the killing time. -/
theorem firstPassageTime_mono_before_killing
    (ξ η : ℝ≥0 → ℝ) (x : ℝ) (K : ℝ≥0∞)
    (hEq : ∀ u : ℝ≥0, 0 < u → (u : ℝ≥0∞) < K → ξ u = η u)
    (hPass : firstPassageTime ξ x < K) : firstPassageTime η x < K := by
  rw [firstPassageTime_lt_iff_exists_crossing] at hPass ⊢
  obtain ⟨u, hu0, hux, huK⟩ := hPass
  exact ⟨u, hu0, by simpa [hEq u hu0 huK] using hux, huK⟩

/-- The full marked jump sum equals the selected sum when no killing mark has appeared. -/
theorem markedJumpSum_univ_eq_selected_of_killing_zero
    (N : Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign)) (u : ℝ≥0)
    (hzero : N {z | z.1 ≤ u ∧
      z.2 ∈ {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}} = 0) :
    markedJumpSum N Set.univ u =
      markedJumpSum N {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u := by
  let A : Set (Set.Ioi (0 : ℝ) × Sign) :=
    {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus}
  let B : Set (Set.Ioi (0 : ℝ) × Sign) :=
    {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}
  let S : Set (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign) := {z | z.1 ≤ u ∧ z.2 ∈ A}
  let T : Set (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign) := {z | z.1 ≤ u ∧ z.2 ∈ B}
  have hcover : ∀ y : Set.Ioi (0 : ℝ) × Sign, y ∈ A ∨ y ∈ B := by
    rintro ⟨y, m⟩
    cases m with
    | plus => left; simp [A]
    | minus =>
      by_cases hy : (y : ℝ) ≤ Real.log 2
      · left; simp [A, hy]
      · right; simp [B, not_le.mp hy]
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    intro z hzS hzT
    rcases hzS with ⟨_, hyA⟩
    rcases hzT with ⟨_, hyB⟩
    rcases z with ⟨_, y, m⟩
    cases m with
    | plus => simp [B] at hyB
    | minus =>
      change (y : ℝ) ≤ Real.log 2 ∨ Sign.minus = Sign.plus at hyA
      change Real.log 2 < (y : ℝ) ∧ Sign.minus = Sign.minus at hyB
      rcases hyA with hySize | hyMark
      · exact (not_lt_of_ge hySize) hyB.1
      · cases hyMark
  have hmeasT : MeasurableSet T := by
    dsimp [T, B]
    measurability
  have hsplit : {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
      z.1 ≤ u ∧ z.2 ∈ Set.univ} = S ∪ T := by
    ext z
    constructor
    · intro hz
      have hmem : z.2 ∈ A ∨ z.2 ∈ B := hcover z.2
      rcases hmem with hA | hB
      · exact Or.inl ⟨hz.1, hA⟩
      · exact Or.inr ⟨hz.1, hB⟩
    · intro hz
      rcases hz with ⟨hz, _⟩ | ⟨hz, _⟩ <;> exact ⟨hz, Set.mem_univ _⟩
  unfold markedJumpSum
  rw [hsplit, MeasureTheory.lintegral_union hmeasT hdisj,
    MeasureTheory.setLIntegral_measure_zero _ _ hzero, add_zero]

/-- A positive time strictly before a first marked time has zero killed mass up to that time. -/
theorem markedPrefix_measure_eq_zero_before_firstTime
    (N : Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign))
    (B : Set (Set.Ioi (0 : ℝ) × Sign)) (u : ℝ≥0)
    (hbefore : (u : ℝ≥0∞) < markedFirstTime N B) :
    N {z | z.1 ≤ u ∧ z.2 ∈ B} = 0 := by
  by_cases hzero : N {z | z.1 ≤ u ∧ z.2 ∈ B} = 0
  · exact hzero
  · have hle : markedFirstTime N B ≤ (u : ℝ≥0∞) := by
      unfold markedFirstTime
      exact iInf₂_le u hzero
    exact False.elim ((not_lt_of_ge hle) hbefore)

/-- Before the first killed jump the full jump sum is the selected jump sum. -/
theorem markedJumpSum_univ_eq_selected_before_firstTime
    (N : Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign)) (u : ℝ≥0)
    (hbefore : (u : ℝ≥0∞) < markedFirstTime N
      {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}) :
    markedJumpSum N Set.univ u =
      markedJumpSum N {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u := by
  apply markedJumpSum_univ_eq_selected_of_killing_zero
  exact markedPrefix_measure_eq_zero_before_firstTime N _ u hbefore

/-- T120's jump-sum representation agrees with the selected process before killing. -/
theorem taggedXi_toReal_eq_selected_before_firstTime
    (e : C(I, ℝ)) (t : I) (u : ℝ≥0)
    (N : Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign))
    (hXiMarked : taggedLampertiXi e t u =
      (markedJumpSum N Set.univ u : ℝ≥0∞))
    (hbefore : (u : ℝ≥0∞) < markedFirstTime N
      {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}) :
    (taggedLampertiXi e t u).toReal =
      (markedJumpSum N {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal := by
  calc
    (taggedLampertiXi e t u).toReal =
        ((markedJumpSum N Set.univ u : ℝ≥0∞) : EReal).toReal := by rw [hXiMarked]
    _ = (markedJumpSum N Set.univ u).toReal := EReal.toReal_coe_ennreal
    _ = (markedJumpSum N
        {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal := by
      rw [markedJumpSum_univ_eq_selected_before_firstTime N u hbefore]

/-- If fragment lengths become arbitrarily small below the endpoint, then the inverse
Lamperti time at the endpoint is infinite. -/
theorem taggedEndpoint_timeChange_eq_top_of_small_fragments
    (e : C(I, ℝ)) (t : I) (hEndpoint : 0 ≤ e t)
    (hξmono : Monotone (fun u => (taggedLampertiXi e t u).toReal))
    (hSmall : ∀ ε : Set.Ioi (0 : ℝ),
      ∃ h : ℝ, 0 < h ∧ h < e t ∧ taggedFragmentLength e t h < (ε : ℝ))
    (hFragment : ∀ h (hh : 0 < h), h < e t →
      taggedFragmentLength e t h = Real.exp (-
        (taggedLampertiXi e t
          (lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal)
            ⟨h, hh.le⟩).toNNReal).toReal)) :
    lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal)
      ⟨e t, hEndpoint⟩ = ⊤ := by
  let ξ : ℝ≥0 → ℝ := fun u => (taggedLampertiXi e t u).toReal
  let τH : ℝ≥0∞ := lampertiTimeChange ξ ⟨e t, hEndpoint⟩
  by_contra hτH
  have hτHlt : τH < ⊤ := lt_top_iff_ne_top.mpr hτH
  have hcrossSet : ∃ u : ℝ≥0, 0 < u ∧
      ENNReal.ofReal (e t) <
        ∫⁻ r in Set.Ioc (0 : ℝ) u,
          ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2)) := by
    unfold τH lampertiTimeChange at hτHlt
    rw [iInf_lt_iff] at hτHlt
    rcases hτHlt with ⟨u, hτU⟩
    rw [iInf_lt_iff] at hτU
    rcases hτU with ⟨hu, hτU⟩
    exact ⟨u, hu.1, hu.2⟩
  obtain ⟨u, hu⟩ := hcrossSet
  have hτHleU : τH ≤ (u : ℝ≥0∞) := by
    dsimp [τH]
    unfold lampertiTimeChange
    exact iInf₂_le u hu
  obtain ⟨h, hhpos, hhH, hsmall⟩ := hSmall ⟨Real.exp (-ξ u), Real.exp_pos _⟩
  let τh : ℝ≥0∞ := lampertiTimeChange ξ ⟨h, hhpos.le⟩
  have hτhLe : τh ≤ τH := by
    dsimp [τh, τH]
    apply lampertiTimeChange_mono_height
    exact_mod_cast hhH.le
  have hτhleU : τh ≤ (u : ℝ≥0∞) := le_trans hτhLe hτHleU
  have hτhfinite : τh ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hτhleU ENNReal.coe_lt_top)
  have hτhNN : τh.toNNReal ≤ u := by
    have hcoe : (τh.toNNReal : ℝ≥0∞) ≤ (u : ℝ≥0∞) := by
      rw [ENNReal.coe_toNNReal hτhfinite]
      exact hτhleU
    exact_mod_cast hcoe
  have hξle : ξ τh.toNNReal ≤ ξ u := hξmono hτhNN
  have hfragEq := hFragment h hhpos hhH
  have hfragLower : Real.exp (-ξ u) ≤ taggedFragmentLength e t h := by
    rw [hfragEq]
    apply Real.exp_le_exp.mpr
    exact neg_le_neg hξle
  exact (not_lt_of_ge hfragLower) hsmall

/-- At a regular positive tag, arbitrarily small fragments occur below the tagged endpoint. -/
theorem taggedFragmentLength_small_below_endpoint_of_regular
    (e : C(I, ℝ)) (t : I) (hreg : IsRegularPoint e t) (hpos : 0 < e t)
    (ε : Set.Ioi (0 : ℝ)) :
    ∃ h : ℝ, 0 < h ∧ h < e t ∧ taggedFragmentLength e t h < (ε : ℝ) := by
  let S : Set ℝ := {h | 0 < h ∧ taggedFragmentLength e t h < (ε : ℝ)}
  have hSnon : S.Nonempty := by
    simpa [S, taggedHittingTime] using (taggedHittingTime_set_nonempty e t ε).1
  have hhit := FragmentCells.taggedHittingTime_lt_of_isRegularPoint hreg hpos ε
  have hInfLt : sInf S < e t := by
    simpa [S, taggedHittingTime] using hhit.1
  obtain ⟨h, hhS, hhH⟩ := exists_lt_of_csInf_lt hSnon hInfLt
  exact ⟨h, hhS.1, hhH, hhS.2⟩

/-- Increasing the fragment threshold can only decrease its first hitting height. -/
theorem taggedHittingTime_mono_threshold (e : C(I, ℝ)) (t : I)
    {ε₁ ε₂ : Set.Ioi (0 : ℝ)} (hε : (ε₁ : ℝ) ≤ (ε₂ : ℝ)) :
    taggedHittingTime e t ε₂ ≤ taggedHittingTime e t ε₁ := by
  let S₁ : Set ℝ := {h | 0 < h ∧ taggedFragmentLength e t h < (ε₁ : ℝ)}
  let S₂ : Set ℝ := {h | 0 < h ∧ taggedFragmentLength e t h < (ε₂ : ℝ)}
  have hS₁ : S₁.Nonempty := by
    simpa [S₁, taggedHittingTime] using (taggedHittingTime_set_nonempty e t ε₁).1
  have hS₂ : S₂.Nonempty := by
    simpa [S₂, taggedHittingTime] using (taggedHittingTime_set_nonempty e t ε₂).1
  have hS₂below : BddBelow S₂ := ⟨0, fun _ hh => hh.1.le⟩
  have hle : sInf S₂ ≤ sInf S₁ := by
    apply le_csInf hS₁
    intro h hh
    apply csInf_le hS₂below
    exact ⟨hh.1, lt_of_lt_of_le hh.2 hε⟩
  simpa [taggedHittingTime, S₁, S₂] using hle

/-- A selected-process crossing before the first killed mark gives a physical fragment below
the threshold, provided the Lamperti area stays within the tagged endpoint. -/
theorem selectedPassage_implies_taggedSurvival_of_area_bound
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I) (ε : Set.Ioi (0 : ℝ))
    (N : Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign))
    (hPass : firstPassageTime
      (fun u => (markedJumpSum N
        {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal)
      (-Real.log (ε : ℝ)) <
        markedFirstTime N {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus})
    (hXiMarked : ∀ u, taggedLampertiXi e t u =
      (markedJumpSum N Set.univ u : ℝ≥0∞))
    (hEndpoint : 0 ≤ e t)
    (hξmono : Monotone (fun u => (taggedLampertiXi e t u).toReal))
    (hξnonneg : ∀ u, 0 ≤ (taggedLampertiXi e t u).toReal)
    (hreg : IsRegularPoint e t) (hEndpointPos : 0 < e t)
    (hFragment : ∀ h (hh0 : 0 < h), h < e t →
      taggedFragmentLength e t h = Real.exp (-
        (taggedLampertiXi e t
          (lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal)
            ⟨h, le_of_lt hh0⟩).toNNReal).toReal))
    (hKill : ∀ h (hh : 0 ≤ h), h < e t →
      ((h : EReal) < taggedKillingHeight e s t ↔
        lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal)
          ⟨h, hh⟩ < markedFirstTime N
            {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus})) :
    (taggedHittingTime e t ε : EReal) < taggedKillingHeight e s t := by
  have hEndpointTimeTop := taggedEndpoint_timeChange_eq_top_of_small_fragments
    e t hEndpoint hξmono
    (taggedFragmentLength_small_below_endpoint_of_regular e t hreg hEndpointPos)
    hFragment
  have hArea := lampertiArea_le_height_of_timeChange_eq_top
    (fun u => (taggedLampertiXi e t u).toReal) ⟨e t, hEndpoint⟩ hEndpointTimeTop
  obtain ⟨v, hv0, hvx, hvKill⟩ :=
    (firstPassageTime_lt_iff_exists_crossing _ _ _).mp hPass
  have hXiV := taggedXi_toReal_eq_selected_before_firstTime e t v N
    (hXiMarked v) hvKill
  have hFullCross : -Real.log (ε : ℝ) < (taggedLampertiXi e t v).toReal := by
    rw [hXiV]
    exact hvx
  obtain ⟨w, hvw, hwKill⟩ := exists_between hvKill
  have hwfinite : w ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hwKill le_top)
  let u : ℝ≥0 := w.toNNReal
  have hvu : v < u := by
    have : (v : ℝ≥0∞) < (u : ℝ≥0∞) := by
      dsimp [u]
      rw [ENNReal.coe_toNNReal hwfinite]
      exact hvw
    exact_mod_cast this
  have huKill : (u : ℝ≥0∞) <
      markedFirstTime N {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} := by
    dsimp [u]
    rw [ENNReal.coe_toNNReal hwfinite]
    exact hwKill
  obtain ⟨h, hhEnd, hClock, hXiCross⟩ :=
    exists_physical_height_for_lamperti_crossing
      (fun u => (taggedLampertiXi e t u).toReal) (-Real.log (ε : ℝ)) (e t)
      hv0 hvu hFullCross hξmono hξnonneg (hArea u) hEndpoint
  let τ : ℝ≥0∞ := lampertiTimeChange
    (fun u => (taggedLampertiXi e t u).toReal) ⟨h, le_of_lt h.2⟩
  have hτKill : τ < markedFirstTime N
      {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} := by
    dsimp [τ]
    simpa [τ] using lt_of_le_of_lt hClock huKill
  have hτfinite : τ ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hτKill le_top)
  have hτcoerce : (τ.toNNReal : ℝ≥0∞) = τ := ENNReal.coe_toNNReal hτfinite
  have hXiCross' : -Real.log (ε : ℝ) <
      (taggedLampertiXi e t τ.toNNReal).toReal := by
    simpa [τ, hτcoerce] using hXiCross
  have hFragSmall : taggedFragmentLength e t h < (ε : ℝ) := by
    rw [hFragment h h.2 hhEnd]
    apply (exp_neg_lt_iff_neg_log_lt ε.2).2
    exact hXiCross'
  have hHitLe : taggedHittingTime e t ε ≤ h := by
    unfold taggedHittingTime
    apply csInf_le
    · exact ⟨0, fun y hy => hy.1.le⟩
    · exact ⟨h.2, hFragSmall⟩
  have hhKill : (h : EReal) < taggedKillingHeight e s t := by
    apply (hKill h h.2.le hhEnd).mpr
    simpa [τ] using hτKill
  exact lt_of_le_of_lt (by exact_mod_cast hHitLe) hhKill

/-- A passage of the tagged path before killing is a passage of its selected jump process. -/
theorem taggedXi_passage_implies_selected_passage
    (e : C(I, ℝ)) (t : I) (N : Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign))
    (x : ℝ)
    (hXiMarked : ∀ u, taggedLampertiXi e t u =
      (markedJumpSum N Set.univ u : ℝ≥0∞))
    (hPass : firstPassageTime (fun u => (taggedLampertiXi e t u).toReal) x <
      markedFirstTime N {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}) :
    firstPassageTime
      (fun u => (markedJumpSum N
        {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal) x <
      markedFirstTime N {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} := by
  apply firstPassageTime_mono_before_killing
    (fun u => (taggedLampertiXi e t u).toReal)
    (fun u => (markedJumpSum N
      {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal)
    x (markedFirstTime N {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus})
  · intro u hu huK
    exact taggedXi_toReal_eq_selected_before_firstTime e t u N (hXiMarked u) huK
  · exact hPass

/-- Pathwise T153 transfer from survival to first passage of the selected jump process. -/
theorem taggedSurvival_implies_selectedPassage
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I) (ε : Set.Ioi (0 : ℝ))
    (N : Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign))
    (hSurvive : (taggedHittingTime e t ε : EReal) < taggedKillingHeight e s t)
    (hreg : IsRegularPoint e t) (hpos : 0 < e t)
    (hXiMarked : ∀ u, taggedLampertiXi e t u =
      (markedJumpSum N Set.univ u : ℝ≥0∞))
    (hFragment : ∀ h (hh0 : 0 < h), h < e t →
      taggedFragmentLength e t h = Real.exp (-
        (taggedLampertiXi e t
          (lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal)
            ⟨h, le_of_lt hh0⟩).toNNReal).toReal))
    (hClockFinite : ∀ h (hh : 0 ≤ h), h < e t →
      lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal) ⟨h, hh⟩ ≠ ⊤)
    (hKill : ∀ h (hh : 0 ≤ h), h < e t →
      ((h : EReal) < taggedKillingHeight e s t ↔
        lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal) ⟨h, hh⟩ <
          markedFirstTime N {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus})) :
    firstPassageTime (fun u =>
      (markedJumpSum N {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal)
      (-Real.log ε) <
        markedFirstTime N {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} := by
  have hFull := taggedSurvival_implies_taggedXi_passage e s t ε _ hSurvive hreg hpos
    hFragment hClockFinite hKill
  exact taggedXi_passage_implies_selected_passage e t N (-Real.log ε) hXiMarked hFull
theorem measure_ne_zero_of_integral_ne_zero
    {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : α → ℝ) (c : ℝ)
    (hval : ∫ x, f x ∂ν = c) (hc : c ≠ 0) : ν ≠ 0 := by
  intro hν
  subst ν
  simp at hval
  exact hc hval.symm

theorem integrable_exp_sub_one_of_integral_one_sub_exp_ne_zero
    {α : Type*} [MeasurableSpace α] (ν : Measure α) (X : α → ℝ) (a c : ℝ)
    (hval : ∫ x, (1 - Real.exp (a * X x)) ∂ν = -c) (hc : c ≠ 0) :
    Integrable (fun x => Real.exp (a * X x) - 1) ν := by
  have hbase : Integrable (fun x => 1 - Real.exp (a * X x)) ν := by
    by_contra hnot
    rw [integral_undef hnot] at hval
    exact hc (by linarith)
  exact hbase.neg.congr (Filter.Eventually.of_forall fun x => by
    change -(1 - Real.exp (a * X x)) = Real.exp (a * X x) - 1
    ring)

theorem selected_killing_exponent
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (h115 : GateStatements.phiS_eq_levyMeasureSelected) :
    let ν : Measure (Set.Ioi (0 : ℝ)) := levyMeasureSelected ⟨p, hp0, hp1⟩
    let lam : ℝ := 2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)
    let lamStar : ℝ := lambdaLower ⟨p, hp0, hp1⟩
    ν ≠ 0 ∧
      (∫ x, (1 - Real.exp (lamStar * (x : ℝ))) ∂ν = -lam) ∧
      Integrable (fun x : Set.Ioi (0 : ℝ) =>
        Real.exp (lamStar * (x : ℝ)) - 1) ν := by
  dsimp
  let p' : Set.Ioo (0 : ℝ) 1 := ⟨p, hp0, hp1⟩
  let lam : ℝ := 2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)
  let lamStar : ℝ := lambdaLower p'
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hspec' := (lambdaLower_spec p').choose_spec
  have hhalf : lamStar < 1 / 2 := by
    dsimp [lamStar]
    exact (lambdaLower_spec p').choose.2
  let q : Set.Ioi (-(1 / 2 : ℝ)) := ⟨-lamStar, by simpa using neg_lt_neg hhalf⟩
  have hPhi := h115 p' q
  have hval : ∫ x, (1 - Real.exp (lamStar * (x : ℝ))) ∂
      levyMeasureSelected p' = -lam := by
    calc
      _ = PhiS p' q := by simpa [q, lamStar] using hPhi.symm
      _ = -lam := by simpa [q, lam, lamStar] using hspec'
  have hν : levyMeasureSelected p' ≠ 0 :=
    measure_ne_zero_of_integral_ne_zero _ _ (-lam) hval (by linarith)
  have hext : Integrable (fun x : Set.Ioi (0 : ℝ) =>
      Real.exp (lamStar * (x : ℝ)) - 1) (levyMeasureSelected p') :=
    integrable_exp_sub_one_of_integral_one_sub_exp_ne_zero _ _ lamStar lam hval (by linarith)
  exact ⟨hν, hval, hext⟩
private theorem levyDensity_le_near_zero {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) ≤
      (2 * Real.exp 1 / Real.sqrt (2 * Real.pi)) / (x * Real.sqrt x) := by
  have hex : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have hpow : x ^ 3 ≤ (Real.exp x - 1) ^ 3 :=
    pow_le_pow_left₀ (by linarith) hex 3
  have hden : 2 * Real.pi * x ^ 3 ≤ 2 * Real.pi * (Real.exp x - 1) ^ 3 :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  have hxroot : Real.sqrt (x ^ 3) = x * Real.sqrt x := by
    rw [show x ^ 3 = x ^ 2 * x by ring, Real.sqrt_mul (sq_nonneg x),
      Real.sqrt_sq_eq_abs, abs_of_pos hx]
  have hroot : Real.sqrt (2 * Real.pi) * (x * Real.sqrt x) ≤
      Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) := by
    calc
      _ = Real.sqrt (2 * Real.pi) * Real.sqrt (x ^ 3) := by rw [hxroot]
      _ = Real.sqrt (2 * Real.pi * x ^ 3) :=
        (Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) (x ^ 3)).symm
      _ ≤ Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) := Real.sqrt_le_sqrt hden
  have hbase : 0 < Real.exp x - 1 := lt_of_lt_of_le hx hex
  have hdenpos : 0 < Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) := by positivity
  have hsmallpos : 0 < Real.sqrt (2 * Real.pi) * (x * Real.sqrt x) := by positivity
  have hnum : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hx1
  have hfrac : (2 * Real.exp x) / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) ≤
      (2 * Real.exp 1) / (Real.sqrt (2 * Real.pi) * (x * Real.sqrt x)) :=
    div_le_div₀ (by positivity) (by nlinarith) hsmallpos hroot
  calc
    _ ≤ (2 * Real.exp 1) / (Real.sqrt (2 * Real.pi) * (x * Real.sqrt x)) := hfrac
    _ = (2 * Real.exp 1 / Real.sqrt (2 * Real.pi)) / (x * Real.sqrt x) := by field_simp

private theorem levyDensity_le_tail {x : ℝ} (hx : 1 ≤ x) :
    2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) ≤
      (2 / Real.sqrt (2 * Real.pi * (1 - Real.exp (-1)) ^ 3)) * Real.exp (-x / 2) := by
  let c : ℝ := 1 - Real.exp (-1)
  have hc : 0 < c := by
    dsimp [c]
    have h := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)
    linarith
  have hratio : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hkernel : c * Real.exp x ≤ Real.exp x - 1 := by
    dsimp [c]
    have hmul := mul_le_mul_of_nonneg_right (sub_le_sub_left hratio 1)
      (le_of_lt (Real.exp_pos x))
    have hexpid : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [hmul]
  have hpow : (c * Real.exp x) ^ 3 ≤ (Real.exp x - 1) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hkernel 3
  have hden : 2 * Real.pi * (c * Real.exp x) ^ 3 ≤
      2 * Real.pi * (Real.exp x - 1) ^ 3 := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hsmall : Real.sqrt (2 * Real.pi * c ^ 3) * Real.exp (3 * x / 2) =
      Real.sqrt (2 * Real.pi * (c * Real.exp x) ^ 3) := by
    have harg : 2 * Real.pi * c ^ 3 * Real.exp (3 * x) =
        2 * Real.pi * (c * Real.exp x) ^ 3 := by
      rw [show Real.exp (3 * x) = Real.exp x * Real.exp x * Real.exp x by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring]
      ring
    calc
      _ = Real.sqrt (2 * Real.pi * c ^ 3) * Real.sqrt (Real.exp (3 * x)) := by
        rw [Real.exp_half]
      _ = Real.sqrt (2 * Real.pi * c ^ 3 * Real.exp (3 * x)) :=
        (Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * c ^ 3) _).symm
      _ = _ := by rw [harg]
  have hroot : Real.sqrt (2 * Real.pi * c ^ 3) * Real.exp (3 * x / 2) ≤
      Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) := by
    rw [hsmall]
    exact Real.sqrt_le_sqrt hden
  have hdenpos : 0 < Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) := by
    have : 0 < Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
    positivity
  have hsmallpos : 0 < Real.sqrt (2 * Real.pi * c ^ 3) * Real.exp (3 * x / 2) := by
    positivity
  have hfrac : (2 * Real.exp x) / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) ≤
      (2 * Real.exp x) / (Real.sqrt (2 * Real.pi * c ^ 3) * Real.exp (3 * x / 2)) :=
    div_le_div₀ (by positivity) le_rfl hsmallpos hroot
  calc
    _ ≤ (2 * Real.exp x) / (Real.sqrt (2 * Real.pi * c ^ 3) * Real.exp (3 * x / 2)) := hfrac
    _ = (2 / Real.sqrt (2 * Real.pi * c ^ 3)) * Real.exp (-x / 2) := by
      field_simp
      rw [← Real.exp_add]
      congr 1
      ring

theorem levy_density_first_exponential_moment_integrable
    (a : ℝ) (ha : 0 < a) (haHalf : a < 1 / 2) :
    IntegrableOn (fun x : ℝ => x * Real.exp (a * x) *
      (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3))) (Set.Ioi 0) := by
  let d : ℝ → ℝ := fun x => 2 * Real.exp x /
    Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)
  let g : ℝ → ℝ := fun x => x * Real.exp (a * x) * d x
  have hmeas : Measurable g := by
    dsimp [g, d]
    fun_prop
  have hnearInv : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) := by
    have hpow : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 1) := by
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos]
      norm_num
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hpow
  have hnear : IntegrableOn g (Set.Ioc 0 1) := by
    let C : ℝ := (2 * Real.exp 1 / Real.sqrt (2 * Real.pi)) * Real.exp a
    have hmaj : IntegrableOn (fun x : ℝ => C * x ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) :=
      hnearInv.const_mul C
    apply hmaj.mono' hmeas.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have hden := levyDensity_le_near_zero hx0 hx.2
    have hexp : Real.exp (a * x) ≤ Real.exp a :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right ha.le hx.2)
    have hdpos : 0 ≤ d x := by dsimp [d]; positivity
    have hxpow : x ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hx0.le]
      norm_num [one_div]
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [g]; positivity)]
    rw [hxpow]
    dsimp [g, d]
    have hden' : 2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3) ≤
        (2 * Real.exp 1 / Real.sqrt (2 * Real.pi)) / (x * Real.sqrt x) := hden
    have hmul : x * Real.exp (a * x) * d x ≤
        (2 * Real.exp 1 / Real.sqrt (2 * Real.pi)) * Real.exp a / Real.sqrt x := by
      calc
        _ ≤ x * Real.exp a * ((2 * Real.exp 1 / Real.sqrt (2 * Real.pi)) /
            (x * Real.sqrt x)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hden'
            (by positivity) (by positivity)
        _ = (2 * Real.exp 1 / Real.sqrt (2 * Real.pi)) * Real.exp a / Real.sqrt x := by
          field_simp
    simpa [C, d, hxpow, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul
  have htailBase : IntegrableOn (fun x : ℝ => x * Real.exp (-(1 / 2 - a) * x))
      (Set.Ioi 1) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1) (s := 1) (b := 1 / 2 - a) (by norm_num) one_pos (by linarith)
    simpa [Real.rpow_one] using
      h.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  have htail : IntegrableOn g (Set.Ioi 1) := by
    let C : ℝ := 2 / Real.sqrt (2 * Real.pi * (1 - Real.exp (-1)) ^ 3)
    have hmaj : IntegrableOn (fun x : ℝ => C * (x * Real.exp (-(1 / 2 - a) * x)))
        (Set.Ioi 1) := htailBase.const_mul C
    apply hmaj.mono' hmeas.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := by linarith
    have hd := levyDensity_le_tail hx.le
    have hg0 : 0 ≤ g x := by
      dsimp [g, d]
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hg0]
    dsimp [g, d, C]
    have heq : Real.exp (a * x) * Real.exp (-x / 2) =
        Real.exp (-(1 / 2 - a) * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      x * Real.exp (a * x) * (2 * Real.exp x /
          Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)) ≤
          x * Real.exp (a * x) * ((2 / Real.sqrt (2 * Real.pi *
            (1 - Real.exp (-1)) ^ 3)) * Real.exp (-x / 2)) := by
        exact mul_le_mul_of_nonneg_left hd (by positivity)
      _ = (2 / Real.sqrt (2 * Real.pi * (1 - Real.exp (-1)) ^ 3)) *
          (x * Real.exp (-(1 / 2 - a) * x)) := by
        calc
          _ = x * (2 / Real.sqrt (2 * Real.pi * (1 - Real.exp (-1)) ^ 3)) *
              (Real.exp (a * x) * Real.exp (-x / 2)) := by ring
          _ = _ := by rw [heq]; ring
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
  rw [hsplit, integrableOn_union]
  exact ⟨hnear, htail⟩

theorem selected_levy_derivative_integrable
    (p : Set.Ioo (0 : ℝ) 1) (a : ℝ) (ha : 0 < a) (haHalf : a < 1 / 2) :
    Integrable (fun x : Set.Ioi (0 : ℝ) => (x : ℝ) * Real.exp (a * x))
      (levyMeasureSelected p) := by
  let d : Set.Ioi (0 : ℝ) → ℝ := fun x =>
    2 * Real.exp (x : ℝ) / Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3)
  let f : Set.Ioi (0 : ℝ) → ℝ := fun x => (x : ℝ) * Real.exp (a * x)
  let μbase : Measure (Set.Ioi (0 : ℝ)) :=
    Measure.comap (fun x : Set.Ioi (0 : ℝ) => (x : ℝ)) (volume : Measure ℝ)
  have hdMeas : Measurable (fun x : Set.Ioi (0 : ℝ) =>
      ENNReal.ofReal (2 * Real.exp (x : ℝ) /
        Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3))) := by
    fun_prop
  have hdFinite : ∀ᵐ x : Set.Ioi (0 : ℝ) ∂μbase,
      ENNReal.ofReal (2 * Real.exp (x : ℝ) /
        Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3)) < ⊤ := by
    apply ae_of_all
    intro x
    exact ENNReal.ofReal_lt_top
  have hbaseReal := levy_density_first_exponential_moment_integrable a ha haHalf
  have hbase : Integrable (fun x : Set.Ioi (0 : ℝ) =>
      f x * (2 * Real.exp (x : ℝ) /
        Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3)))
      μbase := by
    have h := (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).1 hbaseReal
    change Integrable (fun x : Set.Ioi (0 : ℝ) =>
      (x : ℝ) * Real.exp (a * (x : ℝ)) *
        (2 * Real.exp (x : ℝ) /
          Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3)))
      (Measure.comap (fun x : Set.Ioi (0 : ℝ) => (x : ℝ)) (volume : Measure ℝ)) at h
    simpa [f, μbase] using h
  have htagged : Integrable f levyMeasureTagged := by
    rw [levyMeasureTagged, integrable_withDensity_iff hdMeas hdFinite]
    convert hbase using 1
    · ext x
      simp only [f, ENNReal.toReal_ofReal (by positivity :
        0 ≤ 2 * Real.exp (x : ℝ) /
          Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3))]
  have hlow : Integrable f (levyMeasureTagged.restrict {x | (x : ℝ) ≤ Real.log 2}) :=
    htagged.mono_measure Measure.restrict_le_self
  have hhigh : Integrable f (levyMeasureTagged.restrict {x | Real.log 2 < (x : ℝ)}) :=
    htagged.mono_measure Measure.restrict_le_self
  have hhigh' : Integrable f
      (Real.toNNReal (p : ℝ) • levyMeasureTagged.restrict {x | Real.log 2 < (x : ℝ)}) :=
    hhigh.smul_measure_nnreal
  simpa [f, levyMeasureSelected] using hlow.add_measure hhigh'

end LISPowerLaw.Proofs.KillingEstimates

end
