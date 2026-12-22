module

public import Mathlib
public import LISPowerLaw.Proofs.GateStatements.INT

/-! Measurability of a marked first time from its count process. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open LISPowerLaw
open scoped ENNReal NNReal

namespace LISPowerLaw.Proofs.KillingEstimates

private noncomputable def rationalMarkedFirstTime
    (N : Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign))
    (B : Set (Set.Ioi (0 : ℝ) × Sign)) : ℝ≥0∞ :=
  ⨅ q : ℚ, if 0 < q ∧ N {z | z.1 ≤ (q : ℝ).toNNReal ∧ z.2 ∈ B} ≠ 0 then
    ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤

/-- The infimum defining marked first time can be restricted to rational times. -/
private theorem markedFirstTime_eq_rationalInf
    (N : Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign))
    (B : Set (Set.Ioi (0 : ℝ) × Sign)) :
    markedFirstTime N B = rationalMarkedFirstTime N B := by
  classical
  let A : ℚ → ℝ≥0∞ := fun q =>
    if 0 < q ∧ N {z | z.1 ≤ (q : ℝ).toNNReal ∧ z.2 ∈ B} ≠ 0 then
      ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤
  change markedFirstTime N B = ⨅ q : ℚ, A q
  apply le_antisymm
  · unfold markedFirstTime
    apply le_iInf
    intro q
    by_cases hcond : 0 < q ∧ N {z | z.1 ≤ (q : ℝ).toNNReal ∧ z.2 ∈ B} ≠ 0
    · have hqpos : 0 < (q : ℝ).toNNReal := Real.toNNReal_pos.mpr (by exact_mod_cast hcond.1)
      have hmem : (q : ℝ).toNNReal ∈
          {u : ℝ≥0 | N {z | z.1 ≤ u ∧ z.2 ∈ B} ≠ 0} := by
        simpa using hcond.2
      calc
        (⨅ u, ⨅ (_ : N {z | z.1 ≤ u ∧ z.2 ∈ B} ≠ 0), (u : ℝ≥0∞)) ≤
            (q : ℝ).toNNReal := iInf₂_le _ hmem
        _ = A q := by simp [A, hcond]
    · simp [A, hcond]
  · unfold markedFirstTime
    apply le_iInf
    intro s
    apply le_iInf
    intro hs
    have hYle : (⨅ q : ℚ, A q) ≤ (s : ℝ≥0∞) := by
      by_contra hnot
      have hsY : (s : ℝ≥0∞) < ⨅ q : ℚ, A q := lt_of_not_ge hnot
      by_cases htop : (⨅ q : ℚ, A q) = ⊤
      · obtain ⟨q, hq⟩ := exists_rat_gt (s : ℝ)
        have hsR : (0 : ℝ) ≤ (s : ℝ) := by positivity
        have hqR : (0 : ℝ) < q := lt_of_le_of_lt hsR hq
        have hqQ : (0 : ℚ) < q := by exact_mod_cast hqR
        have hqpos : 0 < (q : ℝ).toNNReal := Real.toNNReal_pos.mpr hqR
        have hsqR : (s : ℝ) < ((q : ℝ).toNNReal : ℝ) := by
          rw [Real.coe_toNNReal (q : ℝ) (le_of_lt hqR)]
          exact hq
        have hsq : s < (q : ℝ).toNNReal := NNReal.coe_lt_coe.mpr hsqR
        have hset : {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign | z.1 ≤ s ∧ z.2 ∈ B} ⊆
            {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
              z.1 ≤ (q : ℝ).toNNReal ∧ z.2 ∈ B} := by
          intro z hz
          exact ⟨le_trans hz.1 hsq.le, hz.2⟩
        have hcross : N {z | z.1 ≤ (q : ℝ).toNNReal ∧ z.2 ∈ B} ≠ 0 := by
          intro hz
          have hle : N {z | z.1 ≤ s ∧ z.2 ∈ B} ≤ 0 := by
            calc
              _ ≤ N {z | z.1 ≤ (q : ℝ).toNNReal ∧ z.2 ∈ B} := measure_mono hset
              _ = 0 := hz
          exact hs (le_antisymm hle bot_le)
        have hA : A q = ((q : ℝ).toNNReal : ℝ≥0∞) := by simp [A, hqQ, hcross]
        have hle := iInf_le (fun q : ℚ => A q) q
        rw [htop, hA] at hle
        simp at hle
      · have hsY' : s < (⨅ q : ℚ, A q).toNNReal := by
          have hcoe := ENNReal.coe_toNNReal htop
          exact ENNReal.coe_lt_coe.mp (by rw [hcoe]; exact hsY)
        obtain ⟨q, hq0, hsq, hqY⟩ := NNReal.lt_iff_exists_rat_btwn s
          (⨅ q : ℚ, A q).toNNReal |>.mp hsY'
        have hqpos : 0 < (q : ℝ).toNNReal :=
          lt_of_le_of_lt (show (0 : ℝ≥0) ≤ s from bot_le) hsq
        have hqR : (0 : ℝ) < q := Real.toNNReal_pos.mp hqpos
        have hset : {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign | z.1 ≤ s ∧ z.2 ∈ B} ⊆
            {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
              z.1 ≤ (q : ℝ).toNNReal ∧ z.2 ∈ B} := by
          intro z hz
          exact ⟨le_trans hz.1 hsq.le, hz.2⟩
        have hcross : N {z | z.1 ≤ (q : ℝ).toNNReal ∧ z.2 ∈ B} ≠ 0 := by
          intro hz
          have hle : N {z | z.1 ≤ s ∧ z.2 ∈ B} ≤ 0 := by
            calc
              _ ≤ N {z | z.1 ≤ (q : ℝ).toNNReal ∧ z.2 ∈ B} := measure_mono hset
              _ = 0 := hz
          exact hs (le_antisymm hle bot_le)
        have hqQ : (0 : ℚ) < q := by exact_mod_cast hqR
        have hA : A q = ((q : ℝ).toNNReal : ℝ≥0∞) := by simp [A, hqQ, hcross]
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

/-- If every fixed-time marked count is a.e. measurable, the marked first time is a.e.
measurable. -/
theorem aemeasurable_markedFirstTime_of_counts
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign))
    (B : Set (Set.Ioi (0 : ℝ) × Sign))
    (hcount : ∀ t : ℝ≥0,
      AEMeasurable (fun ω => N ω {z | z.1 ≤ t ∧ z.2 ∈ B}) P) :
    AEMeasurable (fun ω => markedFirstTime (N ω) B) P := by
  classical
  let A : ℚ → Ω → ℝ≥0∞ := fun q ω =>
    if 0 < q ∧ N ω {z | z.1 ≤ (q : ℝ).toNNReal ∧ z.2 ∈ B} ≠ 0 then
      ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤
  have hA : ∀ q : ℚ, AEMeasurable (A q) P := by
    intro q
    have hqcount := hcount (q : ℝ).toNNReal
    have hm : Measurable (fun y : ℝ≥0∞ =>
        if 0 < q ∧ y ≠ 0 then ((q : ℝ).toNNReal : ℝ≥0∞) else ⊤) := by
      by_cases hq : 0 < q
      · have hm' : Measurable (fun y : ℝ≥0∞ =>
            if y = 0 then (⊤ : ℝ≥0∞) else ((q : ℝ).toNNReal : ℝ≥0∞)) :=
          Measurable.ite (measurableSet_singleton (0 : ℝ≥0∞))
            measurable_const measurable_const
        simpa [hq, eq_comm] using hm'
      · simp [hq]
    exact hm.comp_aemeasurable hqcount
  have hY : AEMeasurable (fun ω => ⨅ q : ℚ, A q ω) P := AEMeasurable.iInf hA
  have hEq : (fun ω => markedFirstTime (N ω) B) =ᵐ[P]
      (fun ω => ⨅ q : ℚ, A q ω) := by
    filter_upwards with ω
    simpa [A, rationalMarkedFirstTime] using markedFirstTime_eq_rationalInf (N ω) B
  exact hY.congr hEq.symm

end LISPowerLaw.Proofs.KillingEstimates

end
