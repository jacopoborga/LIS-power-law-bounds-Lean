module

public import LISPowerLaw.Proofs.TaggedPRM.FirstKillingAtom
public import LISPowerLaw.Proofs.TaggedPRM.KillingFirstTimeHeights

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal
/-- The same survival bridge works for any random measure; it uses only the infimum definition
of the first marked time, monotonicity of counts, and the shrinking-slab limit. -/
theorem markedFirstTime_survival_eq_zeroCount_of_shrinking_counts
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign))
    (K : Set (Set.Ioi (0 : ℝ) × Sign))
    (t : ℝ≥0)
    (hsmall : Tendsto
      (fun n : ℕ => P {ω | N ω
        {z | t < z.1 ∧ z.1 ≤ t + ((n + 1 : ℝ≥0)⁻¹) ∧ z.2 ∈ K} ≠ 0})
      atTop (𝓝 0))
    {ρ : ℝ≥0∞}
    (hzero : P {ω | N ω {z | z.1 ≤ t ∧ z.2 ∈ K} = 0} = ρ) :
    P {ω | (t : ℝ≥0∞) < markedFirstTime (N ω) K} = ρ := by
  let A : Set Ω := {ω | (t : ℝ≥0∞) < markedFirstTime (N ω) K}
  let Z : Set Ω := {ω | N ω {z | z.1 ≤ t ∧ z.2 ∈ K} = 0}
  let J : ℕ → Set Ω := fun n => {ω | N ω
    {z | t < z.1 ∧ z.1 ≤ t + ((n + 1 : ℝ≥0)⁻¹) ∧ z.2 ∈ K} ≠ 0}
  have hA_sub_Z : A ⊆ Z := by
    intro ω hA
    by_contra hZ
    have hcount : N ω {z | z.1 ≤ t ∧ z.2 ∈ K} ≠ 0 := by
      change ¬ N ω {z | z.1 ≤ t ∧ z.2 ∈ K} = 0 at hZ
      exact hZ
    have hfirst : (t : ℝ≥0∞) < markedFirstTime (N ω) K := hA
    have hmember : t ∈ {u : ℝ≥0 | N ω {z | z.1 ≤ u ∧ z.2 ∈ K} ≠ 0} := hcount
    have hle : markedFirstTime (N ω) K ≤ (t : ℝ≥0∞) := by
      rw [show markedFirstTime (N ω) K =
        ⨅ u ∈ {u : ℝ≥0 | N ω {z | z.1 ≤ u ∧ z.2 ∈ K} ≠ 0}, (u : ℝ≥0∞) by rfl]
      exact iInf_le_of_le t (iInf_le _ hmember)
    exact (not_lt_of_ge hle) hfirst
  have hZ_sub : ∀ n, Z ⊆ A ∪ J n := by
    intro n ω hZ
    change N ω {z | z.1 ≤ t ∧ z.2 ∈ K} = 0 at hZ
    by_cases hA : ω ∈ A
    · exact Or.inl hA
    · right
      have hlefirst : markedFirstTime (N ω) K ≤ (t : ℝ≥0∞) :=
        le_of_not_gt (by simpa [A] using hA)
      have hexists : ∃ u : ℝ≥0,
          N ω {z | z.1 ≤ u ∧ z.2 ∈ K} ≠ 0 ∧
            (u : ℝ≥0∞) ≤ (t + ((n + 1 : ℝ≥0)⁻¹) : ℝ≥0∞) := by
        by_contra hnone
        have hbound : (t + ((n + 1 : ℝ≥0)⁻¹) : ℝ≥0∞) ≤ markedFirstTime (N ω) K := by
          rw [show markedFirstTime (N ω) K =
            ⨅ u ∈ {u : ℝ≥0 | N ω {z | z.1 ≤ u ∧ z.2 ∈ K} ≠ 0}, (u : ℝ≥0∞) by rfl]
          apply le_iInf
          intro u
          apply le_iInf
          intro hu
          have hlt : (t + ((n + 1 : ℝ≥0)⁻¹) : ℝ≥0∞) < (u : ℝ≥0∞) := by
            by_contra hnot
            exact hnone ⟨u, hu, le_of_not_gt hnot⟩
          exact hlt.le
        have htend : (t : ℝ≥0∞) <
            (t + ((n + 1 : ℝ≥0)⁻¹) : ℝ≥0∞) :=
          ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right _ (by positivity))
        exact (not_lt_of_ge hlefirst) (lt_of_lt_of_le htend hbound)
      obtain ⟨u, huCount, huBound⟩ := hexists
      have huLower : t < u := by
        by_contra hnot
        have huLe : u ≤ t := le_of_not_gt hnot
        have hsub : {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign | z.1 ≤ u ∧ z.2 ∈ K} ⊆
            {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign | z.1 ≤ t ∧ z.2 ∈ K} := by
          intro z hz
          exact ⟨hz.1.trans huLe, hz.2⟩
        have : N ω {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
            z.1 ≤ u ∧ z.2 ∈ K} = 0 := le_antisymm
          (by
            have hmono : N ω {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
                z.1 ≤ u ∧ z.2 ∈ K} ≤
                N ω {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign | z.1 ≤ t ∧ z.2 ∈ K} :=
              measure_mono hsub
            rw [hZ] at hmono
            exact hmono) bot_le
        exact huCount this
      have hslab : N ω
          {z | t < z.1 ∧ z.1 ≤ t + ((n + 1 : ℝ≥0)⁻¹) ∧ z.2 ∈ K} ≠ 0 := by
        by_contra hslabZero
        have hsub : {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
              z.1 ≤ u ∧ z.2 ∈ K} ⊆
            ({z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign | z.1 ≤ t ∧ z.2 ∈ K} ∪
              {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
                t < z.1 ∧ z.1 ≤ t + ((n + 1 : ℝ≥0)⁻¹) ∧ z.2 ∈ K}) := by
          intro z hz
          by_cases hzt : z.1 ≤ t
          · exact Or.inl ⟨hzt, hz.2⟩
          · exact Or.inr ⟨lt_of_not_ge hzt,
              le_trans hz.1 (ENNReal.coe_le_coe.mp huBound), hz.2⟩
        have hmeasure : N ω {z | z.1 ≤ u ∧ z.2 ∈ K} ≤
            N ω {z | z.1 ≤ t ∧ z.2 ∈ K} + N ω
              {z | t < z.1 ∧ z.1 ≤ t + ((n + 1 : ℝ≥0)⁻¹) ∧ z.2 ∈ K} :=
          le_trans (measure_mono hsub) (measure_union_le _ _)
        rw [hZ, hslabZero, zero_add] at hmeasure
        exact huCount (le_antisymm hmeasure bot_le)
      exact hslab
  have hbound : ∀ n, P Z ≤ P A + P (J n) := by
    intro n
    calc
      P Z ≤ P (A ∪ J n) := measure_mono (hZ_sub n)
      _ ≤ P A + P (J n) := measure_union_le _ _
  have hlim : Tendsto (fun n : ℕ => P A + P (J n)) atTop (𝓝 (P A)) :=
    by simpa [J] using tendsto_const_nhds.add hsmall
  have hZleA : P Z ≤ P A :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbound
  have hAleZ : P A ≤ P Z := measure_mono hA_sub_Z
  have hEq : P A = P Z := le_antisymm hAleZ hZleA
  simpa [A, Z] using hEq.trans hzero

end LISPowerLaw.Proofs.TaggedPRM

end
