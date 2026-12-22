module

public import Mathlib
public import LISPowerLaw.Proofs.GateStatements.INT
public import LISPowerLaw.Proofs.KillingEstimates.ExponentIntegrability

/-! Measurability of first passage for a.e. monotone processes. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open LISPowerLaw
open scoped ENNReal NNReal

namespace LISPowerLaw.Proofs.KillingEstimates

/-- The measurable rational-time representative of first passage. -/
noncomputable def rationalFirstPassageTime (ξ : ℝ≥0 → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨅ q : ℚ, if 0 < q ∧ x < ξ (q : ℝ).toNNReal then
    ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤

theorem measurable_rationalFirstPassageTime (x : ℝ) :
    Measurable (fun ξ : ℝ≥0 → ℝ => rationalFirstPassageTime ξ x) := by
  unfold rationalFirstPassageTime
  apply Measurable.iInf
  intro q
  have hev : Measurable (fun ξ : ℝ≥0 → ℝ => ξ (q : ℝ).toNNReal) := measurable_pi_apply _
  by_cases hq : 0 < q
  · simpa [hq] using (Measurable.ite
      (measurableSet_lt measurable_const hev) measurable_const measurable_const)
  · simp [hq]

/-- A monotone process has the same first-passage time as the infimum over rational times. -/
theorem firstPassageTime_eq_ratInf_of_monotone
    (ξ : ℝ≥0 → ℝ) (x : ℝ) (hξ : Monotone ξ) :
    firstPassageTime ξ x =
      ⨅ q : ℚ, if 0 < q ∧ x < ξ (q : ℝ).toNNReal then
        ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤ := by
  let A : ℚ → ℝ≥0∞ := fun q =>
    if 0 < q ∧ x < ξ (q : ℝ).toNNReal then ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤
  change firstPassageTime ξ x = ⨅ q, A q
  apply le_antisymm
  · unfold firstPassageTime
    apply le_iInf
    intro q
    by_cases hcond : 0 < q ∧ x < ξ (q : ℝ).toNNReal
    · have hqpos : 0 < (q : ℝ).toNNReal := Real.toNNReal_pos.mpr (by exact_mod_cast hcond.1)
      have hmem : (q : ℝ).toNNReal ∈ {t : ℝ≥0 | 0 < t ∧ x < ξ t} := ⟨hqpos, hcond.2⟩
      calc
        (⨅ s, ⨅ (_ : 0 < s ∧ x < ξ s), (s : ℝ≥0∞)) ≤ (q : ℝ).toNNReal := iInf₂_le _ hmem
        _ = A q := by simp [A, hcond]
    · simp [A, hcond]
  · unfold firstPassageTime
    apply le_iInf
    intro s
    apply le_iInf
    intro hs
    have hYle : (⨅ q : ℚ, A q) ≤ (s : ℝ≥0∞) := by
      by_contra hnot
      have hsY : (s : ℝ≥0∞) < ⨅ q : ℚ, A q := lt_of_not_ge hnot
      by_cases htop : (⨅ q : ℚ, A q) = ⊤
      · obtain ⟨q, hq⟩ := exists_rat_gt (s : ℝ)
        have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs.1
        have hqR : (0 : ℝ) < q := lt_trans hsR hq
        have hqQ : (0 : ℚ) < q := by exact_mod_cast hqR
        have hqpos : 0 < (q : ℝ).toNNReal := Real.toNNReal_pos.mpr hqR
        have hsqR : (s : ℝ) < ((q : ℝ).toNNReal : ℝ) := by
          rw [Real.coe_toNNReal (q : ℝ) (le_of_lt hqR)]
          exact hq
        have hsq : s < (q : ℝ).toNNReal := NNReal.coe_lt_coe.mpr hsqR
        have hqcross : x < ξ (q : ℝ).toNNReal := lt_of_lt_of_le hs.2 (hξ hsq.le)
        have hA : A q = ((q : ℝ).toNNReal : ℝ≥0∞) := by simp [A, hqQ, hqcross]
        have hle := iInf_le (fun q : ℚ => A q) q
        rw [htop, hA] at hle
        simp at hle
      · have hsY' : s < (⨅ q : ℚ, A q).toNNReal := by
          have hcoe := ENNReal.coe_toNNReal htop
          exact ENNReal.coe_lt_coe.mp (by rw [hcoe]; exact hsY)
        obtain ⟨q, hq0, hsq, hqY⟩ := NNReal.lt_iff_exists_rat_btwn s
          (⨅ q : ℚ, A q).toNNReal |>.mp hsY'
        have hqpos : 0 < (q : ℝ).toNNReal := lt_trans hs.1 hsq
        have hqR : (0 : ℝ) < q := Real.toNNReal_pos.mp hqpos
        have hqcross : x < ξ (q : ℝ).toNNReal := lt_of_lt_of_le hs.2 (hξ (le_of_lt hsq))
        have hqQ : (0 : ℚ) < q := by exact_mod_cast hqR
        have hA : A q = ((q : ℝ).toNNReal : ℝ≥0∞) := by simp [A, hqQ, hqcross]
        have hle := iInf_le (fun q : ℚ => A q) q
        have hqYLE : A q < ⨅ q : ℚ, A q := by
          rw [hA]
          have hcoe := ENNReal.coe_toNNReal htop
          calc
            ((q : ℝ).toNNReal : ℝ≥0∞) < ((⨅ q : ℚ, A q).toNNReal : ℝ≥0∞) :=
              ENNReal.coe_lt_coe.mpr hqY
            _ = ⨅ q : ℚ, A q := hcoe
        exact (not_lt_of_ge hle) hqYLE
    exact hYle

/-- Raising the target level cannot make its first-passage time earlier. -/
theorem firstPassageTime_mono_level
    (ξ : ℝ≥0 → ℝ) {x y : ℝ} (hxy : x ≤ y) :
    firstPassageTime ξ x ≤ firstPassageTime ξ y := by
  unfold firstPassageTime
  apply le_iInf
  intro t
  apply le_iInf
  intro ht
  exact iInf₂_le _ ⟨ht.1, lt_of_le_of_lt hxy ht.2⟩

/-- Right continuity prevents a first-passage infimum from lying before a time whose
process value is strictly below the target. -/
theorem firstPassageTime_le_time_imp_level_le_value_of_rightContinuous
    (ξ : ℝ≥0 → ℝ) (x : ℝ) (t : ℝ≥0)
    (hmono : Monotone ξ)
    (hrc : ContinuousWithinAt ξ (Set.Ici t) t)
    (hpass : firstPassageTime ξ x ≤ (t : ℝ≥0∞)) :
    x ≤ ξ t := by
  by_contra hnot
  have hξt : ξ t < x := lt_of_not_ge hnot
  have hnear : {s : ℝ≥0 | ξ s < x} ∈ 𝓝[Set.Ici t] t :=
    hrc.eventually (isOpen_Iio.mem_nhds hξt)
  obtain ⟨V, hV, hVsub⟩ :=
    (mem_nhdsWithin_iff_exists_mem_nhds_inter).mp hnear
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
  let r : ℝ≥0 := Real.toNNReal δ / 2
  have hrpos : 0 < r := by
    dsimp [r]
    apply div_pos
    · exact Real.toNNReal_pos.mpr hδ
    · norm_num
  have hrlt : (r : ℝ) < δ := by
    have hcoe : (r : ℝ) = δ / 2 := by
      simp [r, Real.coe_toNNReal δ hδ.le]
    rw [hcoe]
    linarith
  have hty : (t : ℝ≥0∞) < ((t + r : ℝ≥0) : ℝ≥0∞) := by
    exact ENNReal.coe_lt_coe.mpr (by exact_mod_cast lt_add_of_pos_right t hrpos)
  have hpass' : firstPassageTime ξ x < ((t + r : ℝ≥0) : ℝ≥0∞) :=
    lt_of_le_of_lt hpass hty
  obtain ⟨s, hspos, hcross, hslt⟩ :=
    (firstPassageTime_lt_iff_exists_crossing ξ x _).mp hpass'
  by_cases hst : s ≤ t
  · have hle := hmono hst
    exact (not_lt_of_ge hle) (lt_trans hξt hcross)
  · have hts : t < s := lt_of_not_ge hst
    have hsd : dist (s : ℝ) (t : ℝ) < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (by exact_mod_cast hts))]
      have hsltNN : s < t + r := by exact_mod_cast hslt
      have hslt' : (s : ℝ) < (t : ℝ) + (r : ℝ) := by exact_mod_cast hsltNN
      linarith
    have hsV : (s : ℝ≥0) ∈ V := hball hsd
    have hsIci : (s : ℝ≥0) ∈ Set.Ici t := hts.le
    exact (not_lt_of_ge (le_of_lt (hVsub ⟨hsV, hsIci⟩))) hcross

/-- A strict crossing at a positive finite time bounds the passage infimum from above. -/
theorem firstPassageTime_le_of_crossing_at_time
    (ξ : ℝ≥0 → ℝ) (x : ℝ) (τ : ℝ≥0∞)
    (hτfinite : τ ≠ ⊤) (hτ : 0 < τ) (hcross : x < ξ τ.toNNReal) :
    firstPassageTime ξ x ≤ τ := by
  have hτcoe : (τ.toNNReal : ℝ≥0∞) = τ := ENNReal.coe_toNNReal hτfinite
  unfold firstPassageTime
  calc
    (⨅ t : ℝ≥0, ⨅ (_ : 0 < t ∧ x < ξ t), (t : ℝ≥0∞)) ≤ τ.toNNReal :=
      iInf₂_le τ.toNNReal ⟨ENNReal.toNNReal_pos (ne_of_gt hτ) hτfinite, hcross⟩
    _ = τ := hτcoe

/-- A process starting below its target and right-continuous at zero has positive
first-passage time. -/
theorem firstPassageTime_pos_of_rightContinuous_start
    (ξ : ℝ≥0 → ℝ) (x : ℝ) (hstart : ξ 0 < x)
    (hrc : ContinuousWithinAt ξ (Set.Ici (0 : ℝ≥0)) 0) :
    0 < firstPassageTime ξ x := by
  have hnear : {s : ℝ≥0 | ξ s < x} ∈ 𝓝[Set.Ici (0 : ℝ≥0)] 0 :=
    hrc.eventually (isOpen_Iio.mem_nhds hstart)
  obtain ⟨V, hV, hVsub⟩ :=
    (mem_nhdsWithin_iff_exists_mem_nhds_inter).mp hnear
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
  let r : ℝ≥0 := Real.toNNReal δ
  have hrpos : 0 < r := Real.toNNReal_pos.mpr hδ
  have hrco : (r : ℝ) = δ := Real.coe_toNNReal δ hδ.le
  have hbound : ∀ s : ℝ≥0, 0 < s → x < ξ s → r ≤ s := by
    intro s hs hcross
    by_contra hnot
    have hsle : s < r := lt_of_not_ge hnot
    have hdist : dist (s : ℝ) (0 : ℝ) < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg s)]
      calc
        (s : ℝ) < (r : ℝ) := NNReal.coe_lt_coe.mpr hsle
        _ = δ := hrco
    have hsV : s ∈ V := hball hdist
    have hsIci : s ∈ Set.Ici (0 : ℝ≥0) := by change (0 : ℝ≥0) ≤ s; exact bot_le
    exact (not_lt_of_ge (le_of_lt (hVsub ⟨hsV, hsIci⟩))) hcross
  unfold firstPassageTime
  have hle : (r : ℝ≥0∞) ≤
      ⨅ s : ℝ≥0, ⨅ (_ : 0 < s ∧ x < ξ s), (s : ℝ≥0∞) := by
    apply le_iInf
    intro s
    apply le_iInf
    intro hs
    exact ENNReal.coe_le_coe.mpr (hbound s hs.1 hs.2)
  exact lt_of_lt_of_le (ENNReal.coe_pos.mpr hrpos) hle

/-- A.e. monotonicity and a.e. measurability at each fixed time imply a.e. measurability
of the first-passage time. -/
theorem aemeasurable_firstPassageTime
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℝ≥0 → Ω → ℝ) (x : ℝ)
    (hmono : ∀ᵐ ω ∂P, Monotone (fun t => ξ t ω))
    (hξ : ∀ t, AEMeasurable (fun ω => ξ t ω) P) :
    AEMeasurable (fun ω => firstPassageTime (fun t => ξ t ω) x) P := by
  let A : ℚ → Ω → ℝ≥0∞ := fun q ω =>
    if 0 < q ∧ x < ξ (q : ℝ).toNNReal ω then ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤
  have hA : ∀ q : ℚ, AEMeasurable (A q) P := by
    intro q
    have hmeas : Measurable (fun y : ℝ =>
        if 0 < q ∧ x < y then ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤) := by
      by_cases hq : 0 < q
      · simpa [hq] using (Measurable.ite
          (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)
      · simp [hq]
    exact hmeas.comp_aemeasurable (hξ (q : ℝ).toNNReal)
  have hY : AEMeasurable (fun ω => ⨅ q : ℚ, A q ω) P := AEMeasurable.iInf hA
  have hEq : (fun ω => firstPassageTime (fun t => ξ t ω) x) =ᵐ[ P ]
      (fun ω => ⨅ q : ℚ, A q ω) := by
    filter_upwards [hmono] with ω hω
    simpa [A] using firstPassageTime_eq_ratInf_of_monotone
      (fun t => ξ t ω) x hω
  exact hY.congr hEq.symm

/-- The subordinator axioms supply the hypotheses of the rational-time measurability lemma. -/
theorem aemeasurable_firstPassageTime_of_subordinator
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ))) (x : ℝ)
    (hξ : IsSubordinatorWithLevyMeasure ξ P ν) :
    AEMeasurable (fun ω => firstPassageTime (fun t => ξ t ω) x) P := by
  apply aemeasurable_firstPassageTime P ξ x
  · exact hξ.2.1.mono fun ω hω => hω.2.1
  · intro t
    have hinc : HasLaw (fun ω => ξ (0 + t) ω - ξ 0 ω) (P.map (ξ t)) P :=
      hξ.2.2.1 0 t
    have hdiff : AEMeasurable (fun ω => ξ (0 + t) ω - ξ 0 ω) P :=
      hinc.aemeasurable
    have hEq : (fun ω => ξ (0 + t) ω - ξ 0 ω) =ᵐ[ P ] fun ω => ξ t ω := by
      filter_upwards [hξ.2.1] with ω hω
      simp [hω.1]
    exact hdiff.congr hEq

/-- An independent killing time remains independent of the first passage of a monotone path. -/
theorem indepFun_firstPassageTime_of_monotone
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (T : Ω → ℝ≥0∞) (ξ : ℝ≥0 → Ω → ℝ) (x : ℝ)
    (hInd : IndepFun T (fun ω t => ξ t ω) P)
    (hmono : ∀ᵐ ω ∂P, Monotone (fun t => ξ t ω)) :
    IndepFun T (fun ω => firstPassageTime (fun t => ξ t ω) x) P := by
  let F : (ℝ≥0 → ℝ) → ℝ≥0∞ := fun f => rationalFirstPassageTime f x
  have hF : Measurable F := measurable_rationalFirstPassageTime x
  have hcomp := hInd.comp measurable_id hF
  have hEq : (fun ω => F (fun t => ξ t ω)) =ᵐ[ P ]
      fun ω => firstPassageTime (fun t => ξ t ω) x := by
    filter_upwards [hmono] with ω hω
    symm
    exact firstPassageTime_eq_ratInf_of_monotone (fun t => ξ t ω) x hω
  apply hcomp.congr'
  · filter_upwards with a
    rfl
  · filter_upwards with a
    exact hEq

end LISPowerLaw.Proofs.KillingEstimates

end
