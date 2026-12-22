module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign
public import LISPowerLaw.Frozen.D04_permLIS
public import LISPowerLaw.Frozen.D05_inducedPerm
public import LISPowerLaw.Frozen.D06_IsPermuton
public import LISPowerLaw.Frozen.D07_IsCondIIDSample
public import LISPowerLaw.Frozen.D08_bridgePath
public import LISPowerLaw.Frozen.D09_firstArgmin
public import LISPowerLaw.Frozen.D10_vervaat
public import LISPowerLaw.Frozen.D11_IsBrownianExcursion
public import LISPowerLaw.Frozen.D12_ratInterval
public import LISPowerLaw.Frozen.D13_IsUniqueMinOn
public import LISPowerLaw.Frozen.D14_MinSign
public import LISPowerLaw.Frozen.D15_MinBetween
public import LISPowerLaw.Frozen.D16_ExcPrec
public import LISPowerLaw.Frozen.D18_excPsi
public import LISPowerLaw.Frozen.D20_sepPermuton
public import LISPowerLaw.Frozen.D21_IsRegularPoint
public import LISPowerLaw.Frozen.D23_Graphon01
public import LISPowerLaw.Frozen.D24_cographonRel
public import LISPowerLaw.Frozen.D25_cographon
public import LISPowerLaw.Frozen.D26_sampledGraph
public import LISPowerLaw.Frozen.D27_homDensity
public import LISPowerLaw.Frozen.D28_instMeasurableSpaceGraphon01
public import LISPowerLaw.Frozen.D29_homogeneousNum
public import LISPowerLaw.Frozen.D30_PhiS
public import LISPowerLaw.Frozen.D32_PhiGamma
public import LISPowerLaw.Frozen.S17_ordConnected_minBetween_left
public import LISPowerLaw.Frozen.S19_measurable_excPsi_aux
public import LISPowerLaw.Frozen.S22_measurableSet_isRegularPoint
public import LISPowerLaw.Frozen.D37_lambdaLower
public import LISPowerLaw.Frozen.S38_lambdaLower_spec
public import LISPowerLaw.Frozen.D39_alphaStar
public import LISPowerLaw.Frozen.D40_kappaStar
public import LISPowerLaw.Frozen.S41_kappaStar_spec
public import LISPowerLaw.Frozen.D42_expNeg
public import LISPowerLaw.Frozen.D43_lambdaUpper
public import LISPowerLaw.Frozen.S44_lambdaUpper_inner_bddAbove
public import LISPowerLaw.Frozen.D45_betaStar
public import LISPowerLaw.Frozen.S38_lambdaLower_spec
public import LISPowerLaw.Proofs.Assembly.ProbabilityBounds

/-! Provider of `LISPowerLaw.Gates.cor14_max_parameter_assembly` (frozen in `LISPowerLaw/Frozen/T60_cor14_max_parameter_assembly.lean`). Proof work goes here; this module must
never import the frozen anchor. -/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval
open LISPowerLaw

private theorem homogeneousNum_eq_max {n : ℕ} (G : SimpleGraph (Fin n)) :
    homogeneousNum G = max G.cliqueNum G.indepNum := by
  let C : Set ℕ := {k | ∃ t : Finset (Fin n), G.IsNClique k t}
  let J : Set ℕ := {k | ∃ t : Finset (Fin n), G.IsNIndepSet k t}
  have hC : BddAbove C := by
    refine ⟨n, ?_⟩
    rintro k ⟨t, ht⟩
    rw [← ht.card_eq]
    simpa using Finset.card_le_univ t
  have hJ : BddAbove J := by
    refine ⟨n, ?_⟩
    rintro k ⟨t, ht⟩
    rw [← ht.card_eq]
    simpa using Finset.card_le_univ t
  have hCn : C.Nonempty := by
    refine ⟨0, ?_⟩
    change ∃ t : Finset (Fin n), G.IsNClique 0 t
    exact ⟨∅, ⟨by intro x hx; simp at hx, rfl⟩⟩
  have hJn : J.Nonempty := by
    refine ⟨0, ?_⟩
    change ∃ t : Finset (Fin n), G.IsNIndepSet 0 t
    exact ⟨∅, ⟨by intro x hx; simp at hx, rfl⟩⟩
  have hset : {k | ∃ t : Finset (Fin n), G.IsNClique k t ∨ G.IsNIndepSet k t} = C ∪ J := by
    ext k
    change (∃ t : Finset (Fin n), G.IsNClique k t ∨ G.IsNIndepSet k t) ↔
      (∃ t : Finset (Fin n), G.IsNClique k t) ∨ ∃ t : Finset (Fin n), G.IsNIndepSet k t
    constructor
    · rintro ⟨t, ht | ht⟩
      · exact Or.inl ⟨t, ht⟩
      · exact Or.inr ⟨t, ht⟩
    · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
      · exact ⟨t, Or.inl ht⟩
      · exact ⟨t, Or.inr ht⟩
  rw [homogeneousNum, SimpleGraph.cliqueNum, SimpleGraph.indepNum, hset,
    csSup_union hC hCn hJ hJn]

private theorem alphaStar_pos (q : I) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    0 < alphaStar ⟨q, hq0, hq1⟩ := by
  have hs := lambdaLower_spec ⟨q, hq0, hq1⟩
  dsimp [alphaStar]
  linarith [hs.choose.2]

private theorem tendsto_max_pair {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : ℕ → Ω → ℝ) (α β : ℝ)
    (hA : Tendsto (fun n : ℕ => P {ω | ¬ ((n : ℝ) ^ α ≤ A n ω ∧ A n ω ≤ (n : ℝ) ^ β)})
      atTop (𝓝 0))
    (hB : Tendsto (fun n : ℕ => P {ω | ¬ ((n : ℝ) ^ (0 : ℝ) ≤ B n ω ∧ B n ω ≤ (n : ℝ) ^ β)})
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => P {ω | ¬ ((n : ℝ) ^ α ≤ max (A n ω) (B n ω) ∧
      max (A n ω) (B n ω) ≤ (n : ℝ) ^ β)}) atTop (𝓝 0) := by
  let badA : ℕ → Set Ω := fun n =>
    {ω | ¬ ((n : ℝ) ^ α ≤ A n ω ∧ A n ω ≤ (n : ℝ) ^ β)}
  let badB : ℕ → Set Ω := fun n =>
    {ω | ¬ ((n : ℝ) ^ (0 : ℝ) ≤ B n ω ∧ B n ω ≤ (n : ℝ) ^ β)}
  let badMax : ℕ → Set Ω := fun n =>
    {ω | ¬ ((n : ℝ) ^ α ≤ max (A n ω) (B n ω) ∧
      max (A n ω) (B n ω) ≤ (n : ℝ) ^ β)}
  have hUnion := LISPowerLaw.Proofs.Assembly.tendsto_measure_union_zero P badA badB
    (by simpa only [badA] using hA) (by simpa only [badB] using hB)
  have hsubset : ∀ n, badMax n ⊆ badA n ∪ badB n := by
    intro n ω hω
    by_contra hnot
    simp only [badA, badB, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    rcases hnot with ⟨⟨hAL, hAU⟩, ⟨_hBL, hBU⟩⟩
    apply hω
    exact ⟨hAL.trans (le_max_left _ _), max_le hAU hBU⟩
  have hle : ∀ n, P (badMax n) ≤ P (badA n ∪ badB n) :=
    fun n => measure_mono (hsubset n)
  simpa only [badMax] using
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUnion
      (fun _ => bot_le) (fun n => hle n))

theorem cor14_max_parameter_assembly (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (hBetaP : betaStar ⟨p, hp0, hp1⟩ ≤
      betaStar ⟨max (p : ℝ) (1 - p), lt_max_of_lt_left hp0, max_lt hp1 (sub_lt_self 1 hp0)⟩)
    (hBetaFlip : betaStar ⟨1 - (p : ℝ), sub_pos.mpr hp1, sub_lt_self 1 hp0⟩ ≤
      betaStar ⟨max (p : ℝ) (1 - p), lt_max_of_lt_left hp0, max_lt hp1 (sub_lt_self 1 hp0)⟩)
    (hGraph :
      (∀ α < alphaStar ⟨p, hp0, hp1⟩, ∀ β > betaStar ⟨p, hp0, hp1⟩,
        Tendsto (fun n : ℕ => P {ω |
          ¬ ((n : ℝ) ^ α ≤
                ((sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω).cliqueNum : ℝ) ∧
              ((sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω).cliqueNum : ℝ) ≤
                (n : ℝ) ^ β)}) atTop (𝓝 0)) ∧
      (∀ α < alphaStar ⟨1 - (p : ℝ), sub_pos.mpr hp1, sub_lt_self 1 hp0⟩,
        ∀ β > betaStar ⟨1 - (p : ℝ), sub_pos.mpr hp1, sub_lt_self 1 hp0⟩,
        Tendsto (fun n : ℕ => P {ω |
          ¬ ((n : ℝ) ^ α ≤
                ((sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω).indepNum : ℝ) ∧
              ((sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω).indepNum : ℝ) ≤
                (n : ℝ) ^ β)}) atTop (𝓝 0))) :
    ∀ α < alphaStar ⟨max (p : ℝ) (1 - p), lt_max_of_lt_left hp0, max_lt hp1 (sub_lt_self 1 hp0)⟩,
    ∀ β > betaStar ⟨max (p : ℝ) (1 - p), lt_max_of_lt_left hp0, max_lt hp1 (sub_lt_self 1 hp0)⟩,
      Tendsto (fun n : ℕ => P {ω |
        ¬ ((n : ℝ) ^ α ≤
              (homogeneousNum (sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω) : ℝ) ∧
            (homogeneousNum (sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω) : ℝ) ≤
              (n : ℝ) ^ β)}) atTop (𝓝 0) := by
  let pt : Set.Ioo (0 : ℝ) 1 := ⟨p, hp0, hp1⟩
  let pf : Set.Ioo (0 : ℝ) 1 := ⟨1 - (p : ℝ), sub_pos.mpr hp1, sub_lt_self 1 hp0⟩
  let pm : Set.Ioo (0 : ℝ) 1 :=
    ⟨max (p : ℝ) (1 - p), lt_max_of_lt_left hp0, max_lt hp1 (sub_lt_self 1 hp0)⟩
  intro α hα β hβ
  let C : ℕ → Ω → ℝ := fun n ω =>
    ((sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω).cliqueNum : ℝ)
  let J : ℕ → Ω → ℝ := fun n ω =>
    ((sampledGraph (cographon (e ω) (s ω)) fun i : Fin n => U i ω).indepNum : ℝ)
  have hαm : α < alphaStar pm := hα
  have hβp : betaStar pt < β := lt_of_le_of_lt hBetaP hβ
  have hβf : betaStar pf < β := lt_of_le_of_lt hBetaFlip hβ
  have hzeroP : (0 : ℝ) < alphaStar pt := alphaStar_pos p hp0 hp1
  have hzeroF : (0 : ℝ) < alphaStar pf :=
    alphaStar_pos ⟨1 - (p : ℝ), sub_nonneg.mpr hp1.le, sub_le_self 1 hp0.le⟩
      (sub_pos.mpr hp1) (sub_lt_self 1 hp0)
  by_cases hhalf : (1 / 2 : ℝ) ≤ (p : ℝ)
  · have hr : pm = pt := by
      apply Subtype.ext
      dsimp [pm, pt]
      rw [max_eq_left (by linarith : (p : ℝ) ≥ 1 - p)]
    have hαp : α < alphaStar pt := by simpa [hr] using hαm
    have hA := hGraph.1 α hαp β hβp
    have hB := hGraph.2 0 hzeroF β hβf
    have hA' : Tendsto (fun n : ℕ => P {ω | ¬ ((n : ℝ) ^ α ≤ C n ω ∧
        C n ω ≤ (n : ℝ) ^ β)}) atTop (𝓝 0) := by simpa only [C] using hA
    have hB' : Tendsto (fun n : ℕ => P {ω | ¬ ((n : ℝ) ^ (0 : ℝ) ≤ J n ω ∧
        J n ω ≤ (n : ℝ) ^ β)}) atTop (𝓝 0) := by simpa only [J] using hB
    have hT := tendsto_max_pair P C J α β hA' hB'
    have hEq : ∀ n ω,
        (homogeneousNum (sampledGraph (cographon (e ω) (s ω))
          (fun i : Fin n => U i ω)) : ℝ) = max (C n ω) (J n ω) := by
      intro n ω
      rw [homogeneousNum_eq_max]
      simp [C, J]
    simpa only [hEq] using hT
  · have hr : pm = pf := by
      apply Subtype.ext
      dsimp [pm, pf]
      rw [max_eq_right (by linarith : (p : ℝ) ≤ 1 - p)]
    have hαf : α < alphaStar pf := by simpa [hr] using hαm
    have hA := hGraph.2 α hαf β hβf
    have hB := hGraph.1 0 hzeroP β hβp
    have hA' : Tendsto (fun n : ℕ => P {ω | ¬ ((n : ℝ) ^ α ≤ J n ω ∧
        J n ω ≤ (n : ℝ) ^ β)}) atTop (𝓝 0) := by simpa only [J] using hA
    have hB' : Tendsto (fun n : ℕ => P {ω | ¬ ((n : ℝ) ^ (0 : ℝ) ≤ C n ω ∧
        C n ω ≤ (n : ℝ) ^ β)}) atTop (𝓝 0) := by simpa only [C] using hB
    have hT := tendsto_max_pair P J C α β hA' hB'
    have hEq : ∀ n ω,
        (homogeneousNum (sampledGraph (cographon (e ω) (s ω))
          (fun i : Fin n => U i ω)) : ℝ) = max (J n ω) (C n ω) := by
      intro n ω
      rw [homogeneousNum_eq_max]
      simp [C, J, max_comm]
    simpa only [hEq, max_comm] using hT

end LISPowerLaw.Impl

end
