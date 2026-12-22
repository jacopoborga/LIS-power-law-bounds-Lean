module

public import Mathlib
public import LISPowerLaw.Proofs.GateStatements.W2
public import LISPowerLaw.Proofs.ChildLaw.T176
public import LISPowerLaw.Proofs.GateLemmas.AbstractW2

@[expose] public section

universe u

namespace LISPowerLaw.Proofs.ChildLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- Split the failure of occupancy according to whether the height was attained. -/
private theorem occupancy_exception {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (H : Ω → EReal) (a b : Ω → ℝ)
    (x ε r : ℝ) (hε : 0 < ε) (hr : r ≤ ε)
    (hH : P {ω | H ω = ⊤} ≤ ENNReal.ofReal ε)
    (hocc : P ({ω | H ω < ⊤} ∩ {ω | a ω < x ∨ b ω < x}) ≤
      ENNReal.ofReal r * P {ω | H ω < ⊤}) :
    P {ω | ¬ (H ω < ⊤ ∧ x ≤ a ω ∧ x ≤ b ω)} ≤ ENNReal.ofReal (2 * ε) := by
  have hsub : {ω | ¬ (H ω < ⊤ ∧ x ≤ a ω ∧ x ≤ b ω)} ⊆
      {ω | H ω = ⊤} ∪ ({ω | H ω < ⊤} ∩ {ω | a ω < x ∨ b ω < x}) := by
    intro ω hω
    by_cases he : H ω = ⊤
    · exact Or.inl he
    have ht := lt_top_iff_ne_top.mpr he
    refine Or.inr ⟨ht, ?_⟩
    by_cases ha : x ≤ a ω
    · exact Or.inr (lt_of_not_ge fun hb => hω ⟨ht, ha, hb⟩)
    · exact Or.inl (lt_of_not_ge ha)
  rw [two_mul, ENNReal.ofReal_add hε.le hε.le]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hH
    (hocc.trans ((mul_le_of_le_one_right' prob_le_one).trans (ENNReal.ofReal_le_ofReal hr)))))

private theorem eventual_occupancy_error (c₁ c₂ ε : ℝ) (hc₂ : 0 < c₂) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, c₁ * Real.exp (-c₂ * (n : ℝ)) ≤ ε := by
  have hlin : Tendsto (fun n : ℕ => c₂ * (n : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc₂).mpr tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => c₁ * Real.exp (-c₂ * (n : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul c₁
  exact eventually_atTop.mp (hlim.eventually (ge_mem_nhds hε))

/-- A singleton gives a uniform lower bound for every positive sample size. -/
private theorem sample_one_le {n : ℕ} (hn : 1 ≤ n) (z : Fin n → I × I) :
    (1 : ℝ) ≤ (permLIS (inducedPerm z) : ℝ) := by
  let i : Fin n := ⟨0, hn⟩
  have h := GateLemmas.card_le_permLIS_inducedPerm z {i} (by simp) (by simp)
  rw [Finset.card_singleton] at h
  exact_mod_cast h

theorem lwbound_high_probability_at_exponent_of_gates (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (T : Ω → I) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hT : HasLaw T (volume : Measure I) P)
    (hTind : IndepFun T (fun ω => ((fun t => e ω t : I → ℝ), s ω)) P)
    (hV : HasLaw (fun ω i => V i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hTV : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω, T ω)) (fun ω i => V i ω) P)
    (ζ : ℝ) (hζ0 : 0 < ζ) (hζ : ζ < alphaStar ⟨p, hp0, hp1⟩)
    (h171 : LISPowerLaw.Proofs.GateStatements.clm3_H_finite.{u})
    (h173 : LISPowerLaw.Proofs.GateStatements.clm4_child_occupancy.{u})
    (h174 : LISPowerLaw.Proofs.GateStatements.permLISOn_le_permLIS)
    (h176 : LISPowerLaw.Proofs.GateStatements.lwbound_two_child_boost.{u}) :
    ∀ c q : ℝ, 0 < c → 0 < q → q < 1 →
    (∀ n : ℕ, 1 ≤ n → P {ω | (permLIS (inducedPerm fun i : Fin n =>
        (V i ω, excPsi (e ω) (s ω) (V i ω))) : ℝ) <
      c * (n : ℝ) ^ (alphaStar ⟨p, hp0, hp1⟩ - ζ)} ≤ ENNReal.ofReal (1 - q)) →
    ∀ ε' : ℝ, 0 < ε' → ∃ c' : ℝ, 0 < c' ∧ ∀ n : ℕ, 1 ≤ n →
      P {ω | (permLIS (inducedPerm fun i : Fin n => (V i ω, excPsi (e ω) (s ω) (V i ω))) : ℝ) <
        c' * (n : ℝ) ^ (alphaStar ⟨p, hp0, hp1⟩ - ζ)} ≤ ENNReal.ofReal ((1 - q) ^ 2 + 2 * ε') := by
  intro c q hc hq hq1 htail ε hε
  obtain ⟨δ, hH⟩ := h171 p hp0 hp1 P e s T he_meas he hs hes hT hTind ε hε
  obtain ⟨c₁, c₂, _, hc₂, hocc⟩ :=
    h173 p hp0 hp1 P e s T V he_meas he hs hes hT hTind hV hTV δ
  obtain ⟨N, hN⟩ := eventual_occupancy_error c₁ c₂ ε hc₂ hε
  let r := alphaStar ⟨p, hp0, hp1⟩ - ζ
  let d := (δ : ℝ) / 3
  have hd : 0 < d := div_pos δ.property (by norm_num)
  let c' := min (c * d ^ r) (1 / ((N : ℝ) + 1) ^ r)
  have hc' : 0 < c' := by unfold c'; positivity
  refine ⟨c', hc', ?_⟩
  intro n hn
  let z := fun ω => fun i : Fin n => (V i ω, excPsi (e ω) (s ω) (V i ω))
  by_cases hlarge : N ≤ n
  · have hboost := h176 p hp0 hp1 P e s T V he_meas he hs hes hT hTind hV hTV
      ζ hζ0 hζ c q hc hq hq1 htail δ n hn
    have hbad := occupancy_exception P (fun ω => positiveSplitHeight (e ω) (s ω) (T ω) δ)
      (fun ω => (Set.ncard {i : Fin n | V i ω ∈ positiveSplitTagPiece (e ω) (s ω) (T ω) δ} : ℝ))
      (fun ω => (Set.ncard {i : Fin n | V i ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ} : ℝ))
      ((δ : ℝ) * n / 3) ε _ hε (hN n hlarge) hH (hocc n hn)
    have hscale : c' * (n : ℝ) ^ r ≤ c * ((δ : ℝ) * n / 3) ^ r := by
      calc
        _ ≤ c * d ^ r * (n : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = _ := by
          rw [mul_assoc, ← Real.mul_rpow hd.le (Nat.cast_nonneg n),
            show d * n = (δ : ℝ) * n / 3 by unfold d; ring]
    rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
    refine le_trans (measure_mono ?_) (hboost.trans (add_le_add le_rfl hbad))
    intro ω hω
    have hpiece (C : Set I) :
        (permLISOn (z ω) C : ℝ) < c * ((δ : ℝ) * n / 3) ^ r :=
      lt_of_le_of_lt (Nat.cast_le.mpr (h174 (z ω) C)) (lt_of_lt_of_le hω hscale)
    exact ⟨hpiece _, hpiece _⟩
  · have hsmall : c' * (n : ℝ) ^ r ≤ 1 := by
      have hnN : (n : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (show n ≤ N + 1 by omega)
      calc
        _ ≤ c' * ((N : ℝ) + 1) ^ r :=
          child_power_threshold_mono (sub_nonneg.mpr hζ.le) hc'.le (Nat.cast_nonneg n) hnN
        _ ≤ 1 := (le_div_iff₀ (by positivity : 0 < ((N : ℝ) + 1) ^ r)).mp (min_le_right _ _)
    have hempty : {ω | (permLIS (inducedPerm (z ω)) : ℝ) < c' * (n : ℝ) ^ r} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω => not_lt_of_ge (hsmall.trans (sample_one_le hn (z ω)))
    change P {ω | (permLIS (inducedPerm (z ω)) : ℝ) < c' * (n : ℝ) ^ r} ≤ _
    rw [hempty, measure_empty]
    exact zero_le

end LISPowerLaw.Proofs.ChildLaw

end
