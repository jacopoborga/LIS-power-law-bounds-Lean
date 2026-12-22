module

public import Mathlib
public import LISPowerLaw.Frozen.T173_clm4_child_occupancy

/-! Lemma 4.5: normalize T173's multiplied occupancy estimate on its positive event. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Literal

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

set_option linter.style.haveILetI false in
private theorem cond_toReal_lower_of_bad_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A B G : Set Ω) (v : ℝ)
    (hv : 0 ≤ v) (hPA : 0 < P A)
    (hcover : A ⊆ (A ∩ B) ∪ (A ∩ G))
    (hbad : P (A ∩ B) ≤ ENNReal.ofReal v * P A) :
    1 - v ≤ (ProbabilityTheory.cond P A G).toReal := by
  have hgoodRestr : P (A ∩ G) ≤ (P.restrict A) G := by
    simpa [Set.inter_comm] using (Measure.le_restrict_apply (μ := P) A G)
  have hsum : P A ≤ ENNReal.ofReal v * P A + (P.restrict A) G := by
    calc
      P A ≤ P ((A ∩ B) ∪ (A ∩ G)) := measure_mono hcover
      _ ≤ P (A ∩ B) + P (A ∩ G) := measure_union_le _ _
      _ ≤ ENNReal.ofReal v * P A + (P.restrict A) G := add_le_add hbad hgoodRestr
  have hPAne : P A ≠ 0 := ne_of_gt hPA
  have hPAtop : P A ≠ ∞ := measure_ne_top P A
  have hinv : (P A)⁻¹ * P A = 1 := ENNReal.inv_mul_cancel hPAne hPAtop
  have hcond : ProbabilityTheory.cond P A G = (P A)⁻¹ * (P.restrict A) G := by
    simp [ProbabilityTheory.cond, smul_eq_mul]
  have hnorm : 1 ≤ ENNReal.ofReal v + ProbabilityTheory.cond P A G := by
    calc
      1 = (P A)⁻¹ * P A := hinv.symm
      _ ≤ (P A)⁻¹ * (ENNReal.ofReal v * P A + (P.restrict A) G) := by
        gcongr
      _ = ENNReal.ofReal v + ProbabilityTheory.cond P A G := by
        rw [mul_add]
        calc
          (P A)⁻¹ * (ENNReal.ofReal v * P A) + (P A)⁻¹ * (P.restrict A) G
              = ENNReal.ofReal v * ((P A)⁻¹ * P A) + (P A)⁻¹ * (P.restrict A) G := by ac_rfl
          _ = ENNReal.ofReal v + ProbabilityTheory.cond P A G := by rw [hinv, mul_one, ← hcond]
  haveI : IsProbabilityMeasure (ProbabilityTheory.cond P A) :=
    ProbabilityTheory.cond_isProbabilityMeasure hPAne
  have hGtop : ProbabilityTheory.cond P A G ≠ ∞ := measure_ne_top _ _
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hGtop⟩) hnorm
  rw [ENNReal.toReal_one, ENNReal.toReal_add ENNReal.ofReal_ne_top hGtop,
    ENNReal.toReal_ofReal hv] at hreal
  linarith

theorem lem4_5_conditional (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (T : Ω → I) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hT : HasLaw T (volume : Measure I) P)
    (hTind : IndepFun T (fun ω => ((fun t => e ω t : I → ℝ), s ω)) P)
    (hV : HasLaw (fun ω i => V i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hTV : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω, T ω)) (fun ω i => V i ω) P) :
    ∀ δ : Set.Ioi (0 : ℝ),
      let A := {ω | positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤}
      0 < P A → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n →
        1 - c₁ * Real.exp (-c₂ * (n : ℝ)) ≤
          (ProbabilityTheory.cond P A {ω | (δ : ℝ) * (n : ℝ) / 3 ≤ min
            (Set.ncard {i : Fin n | V i ω ∈ positiveSplitTagPiece (e ω) (s ω) (T ω) δ} : ℝ)
            (Set.ncard {i : Fin n | V i ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ} :
              ℝ)}).toReal := by
  intro δ
  dsimp only
  intro hA
  obtain ⟨c₁, c₂, hc₁, hc₂, hbound⟩ :=
    LISPowerLaw.Gates.W2.clm4_child_occupancy p hp0 hp1 P e s T V
      he_meas he hs hes hT hTind hV hTV δ
  refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
  intro n hn
  let A : Set Ω := {ω | positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤}
  let B : Set Ω := {ω |
    (Set.ncard {i : Fin n | V i ω ∈ positiveSplitTagPiece (e ω) (s ω) (T ω) δ} : ℝ) <
        (δ : ℝ) * (n : ℝ) / 3 ∨
    (Set.ncard {i : Fin n | V i ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ} : ℝ) <
        (δ : ℝ) * (n : ℝ) / 3}
  let G : Set Ω := {ω |
    (δ : ℝ) * (n : ℝ) / 3 ≤ min
      (Set.ncard {i : Fin n | V i ω ∈ positiveSplitTagPiece (e ω) (s ω) (T ω) δ} : ℝ)
      (Set.ncard {i : Fin n | V i ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ} : ℝ)}
  have hcover : A ⊆ (A ∩ B) ∪ (A ∩ G) := by
    intro ω hω
    by_cases hG : ω ∈ G
    · exact Or.inr ⟨hω, hG⟩
    · left
      refine ⟨hω, ?_⟩
      dsimp [G] at hG
      have hlt : min
          (Set.ncard {i : Fin n | V i ω ∈ positiveSplitTagPiece (e ω) (s ω) (T ω) δ} : ℝ)
          (Set.ncard {i : Fin n | V i ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ} : ℝ) <
            (δ : ℝ) * (n : ℝ) / 3 := lt_of_not_ge hG
      rw [min_lt_iff] at hlt
      exact hlt
  have hbad := hbound n hn
  have hv : 0 ≤ c₁ * Real.exp (-c₂ * (n : ℝ)) := mul_nonneg hc₁.le (Real.exp_nonneg _)
  have hcond := cond_toReal_lower_of_bad_bound P A B G
    (c₁ * Real.exp (-c₂ * (n : ℝ))) hv hA hcover hbad
  simpa [A, G, B] using hcond

end LISPowerLaw.Proofs.Paper.Literal

end
