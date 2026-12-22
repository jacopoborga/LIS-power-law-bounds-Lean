module

public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LISPowerLaw.Proofs.GateLemmas

theorem step6_whp_combination {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (lam ζ : ℝ) (hlam : lam < 1) (hζ0 : 0 < ζ) (_hζ1 : ζ < 1)
    (lis nJ nShort len nCells : ℕ → Ω → ℝ) (occ : ℕ → ℕ → Ω → ℝ)
    (h1 : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂P, lis n ω ≤ nJ n ω)
    (h2 : Tendsto (fun n : ℕ => P {ω | (n : ℝ) ^ (1 - lam + ζ) < nShort n ω}) atTop (𝓝 0))
    (h3 : Tendsto (fun n : ℕ => P {ω | ((n : ℝ) ^ (-1 + ζ)) ^ (lam - ζ) < len n ω}) atTop
      (𝓝 0))
    (h4 : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂P,
      nCells n ω ≤ 2 * nShort n ω + 3 * len n ω / (n : ℝ) ^ (-1 + ζ))
    (h5 : Tendsto (fun n : ℕ => P {ω | ∃ k : ℕ, (n : ℝ) ^ (2 * ζ) ≤ occ n k ω}) atTop (𝓝 0))
    (h6 : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂P,
      (∀ k : ℕ, occ n k ω < (n : ℝ) ^ (2 * ζ)) → nJ n ω ≤ nCells n ω * (n : ℝ) ^ (2 * ζ)) :
    Tendsto (fun n : ℕ => P {ω | ¬ (lis n ω ≤ 5 * (n : ℝ) ^ (1 - lam + 3 * ζ))}) atTop
      (𝓝 0) := by
  let bad2 : ℕ → Set Ω := fun n => {ω | (n : ℝ) ^ (1 - lam + ζ) < nShort n ω}
  let bad3 : ℕ → Set Ω := fun n => {ω | ((n : ℝ) ^ (-1 + ζ)) ^ (lam - ζ) < len n ω}
  let bad5 : ℕ → Set Ω := fun n => {ω | ∃ k : ℕ, (n : ℝ) ^ (2 * ζ) ≤ occ n k ω}
  let bad : ℕ → Set Ω := fun n => {ω | ¬ (lis n ω ≤ 5 * (n : ℝ) ^ (1 - lam + 3 * ζ))}
  have hindex : ∀ᶠ n : ℕ in atTop,
      (∀ᵐ ω ∂P, lis n ω ≤ nJ n ω) ∧
      (∀ᵐ ω ∂P, nCells n ω ≤ 2 * nShort n ω + 3 * len n ω / (n : ℝ) ^ (-1 + ζ)) ∧
      (∀ᵐ ω ∂P, (∀ k : ℕ, occ n k ω < (n : ℝ) ^ (2 * ζ)) →
        nJ n ω ≤ nCells n ω * (n : ℝ) ^ (2 * ζ)) ∧ 1 ≤ n := by
    filter_upwards [h1, h4, h6, eventually_ge_atTop (1 : ℕ)] with n h1n h4n h6n hn
    exact ⟨h1n, h4n, h6n, hn⟩
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have h2ε : ∀ᶠ n : ℕ in atTop, P (bad2 n) ≤ ε / 3 :=
    (ENNReal.tendsto_nhds_zero.1 h2) (ε / 3) (ENNReal.div_pos hε.ne' (by norm_num))
  have h3ε : ∀ᶠ n : ℕ in atTop, P (bad3 n) ≤ ε / 3 :=
    (ENNReal.tendsto_nhds_zero.1 h3) (ε / 3) (ENNReal.div_pos hε.ne' (by norm_num))
  have h5ε : ∀ᶠ n : ℕ in atTop, P (bad5 n) ≤ ε / 3 :=
    (ENNReal.tendsto_nhds_zero.1 h5) (ε / 3) (ENNReal.div_pos hε.ne' (by norm_num))
  filter_upwards [hindex, h2ε, h3ε, h5ε] with n hn h2n h3n h5n
  rcases hn with ⟨h1n, h4n, h6n, hn⟩
  have hAE : ∀ᵐ ω ∂P,
      lis n ω ≤ nJ n ω ∧
      nCells n ω ≤ 2 * nShort n ω + 3 * len n ω / (n : ℝ) ^ (-1 + ζ) ∧
      ((∀ k : ℕ, occ n k ω < (n : ℝ) ^ (2 * ζ)) →
        nJ n ω ≤ nCells n ω * (n : ℝ) ^ (2 * ζ)) :=
    h1n.and (h4n.and h6n)
  have hset : ∀ᵐ ω ∂P, ω ∈ bad n → ω ∈ bad2 n ∪ bad3 n ∪ bad5 n := by
    filter_upwards [hAE] with ω hω hbad
    by_contra hnot
    simp only [bad2, bad3, bad5, Set.mem_ofPred_eq, Set.mem_union, not_or] at hnot
    have h2good : nShort n ω ≤ (n : ℝ) ^ (1 - lam + ζ) := by
      exact le_of_not_gt hnot.1.1
    have h3good : len n ω ≤ ((n : ℝ) ^ (-1 + ζ)) ^ (lam - ζ) := by
      exact le_of_not_gt hnot.1.2
    have h5good : ∀ k : ℕ, occ n k ω < (n : ℝ) ^ (2 * ζ) := by
      intro k
      apply lt_of_not_ge
      intro hk
      exact hnot.2 ⟨k, hk⟩
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hbpos : 0 < (n : ℝ) ^ (-1 + ζ) := Real.rpow_pos_of_pos hnpos _
    have he : (-1 + ζ) * (lam - ζ) - (-1 + ζ) + 2 * ζ ≤ 1 - lam + 3 * ζ := by
      nlinarith [mul_pos hζ0 (by linarith : 1 - lam + ζ > 0)]
    have hterm : (((n : ℝ) ^ (-1 + ζ)) ^ (lam - ζ) /
        (n : ℝ) ^ (-1 + ζ)) * (n : ℝ) ^ (2 * ζ) ≤ (n : ℝ) ^ (1 - lam + 3 * ζ) := by
      have hpow : ((n : ℝ) ^ (-1 + ζ)) ^ (lam - ζ) =
          (n : ℝ) ^ ((-1 + ζ) * (lam - ζ)) := by
        exact (Real.rpow_mul hn0 _ _).symm
      rw [hpow, ← Real.rpow_sub hnpos, ← Real.rpow_add hnpos]
      exact Real.rpow_le_rpow_of_exponent_le hn1 he
    have hmain : nJ n ω ≤ 5 * (n : ℝ) ^ (1 - lam + 3 * ζ) := by
      calc
        nJ n ω ≤ nCells n ω * (n : ℝ) ^ (2 * ζ) := hω.2.2 h5good
        _ ≤ (2 * nShort n ω + 3 * len n ω / (n : ℝ) ^ (-1 + ζ)) *
            (n : ℝ) ^ (2 * ζ) := by
          exact mul_le_mul_of_nonneg_right hω.2.1 (Real.rpow_nonneg hn0 _)
        _ ≤ 5 * (n : ℝ) ^ (1 - lam + 3 * ζ) := by
          have hfirst : (n : ℝ) ^ (1 - lam + ζ) * (n : ℝ) ^ (2 * ζ) =
              (n : ℝ) ^ (1 - lam + 3 * ζ) := by
            rw [← Real.rpow_add hnpos]
            congr 1
            ring
          have hdiv : (len n ω / (n : ℝ) ^ (-1 + ζ)) * (n : ℝ) ^ (2 * ζ) ≤
              (((n : ℝ) ^ (-1 + ζ)) ^ (lam - ζ) /
                (n : ℝ) ^ (-1 + ζ)) * (n : ℝ) ^ (2 * ζ) := by
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right h3good (le_of_lt hbpos)) (Real.rpow_nonneg hn0 _)
          have hfirstBound : (2 * nShort n ω) * (n : ℝ) ^ (2 * ζ) ≤
              2 * (n : ℝ) ^ (1 - lam + 3 * ζ) := by
            calc
              (2 * nShort n ω) * (n : ℝ) ^ (2 * ζ) =
                  2 * (nShort n ω * (n : ℝ) ^ (2 * ζ)) := by ring
              _ ≤ 2 * ((n : ℝ) ^ (1 - lam + ζ) * (n : ℝ) ^ (2 * ζ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right h2good (Real.rpow_nonneg hn0 _)) (by norm_num)
              _ = 2 * (n : ℝ) ^ (1 - lam + 3 * ζ) := by rw [hfirst]
          have hsecondBound : (3 * (len n ω / (n : ℝ) ^ (-1 + ζ))) *
              (n : ℝ) ^ (2 * ζ) ≤ 3 * (n : ℝ) ^ (1 - lam + 3 * ζ) := by
            calc
              (3 * (len n ω / (n : ℝ) ^ (-1 + ζ))) * (n : ℝ) ^ (2 * ζ) =
                  3 * ((len n ω / (n : ℝ) ^ (-1 + ζ)) * (n : ℝ) ^ (2 * ζ)) := by ring
              _ ≤ 3 * (((n : ℝ) ^ (-1 + ζ)) ^ (lam - ζ) /
                  (n : ℝ) ^ (-1 + ζ) * (n : ℝ) ^ (2 * ζ)) :=
                mul_le_mul_of_nonneg_left hdiv (by norm_num)
              _ ≤ 3 * (n : ℝ) ^ (1 - lam + 3 * ζ) := mul_le_mul_of_nonneg_left hterm (by norm_num)
          calc
            (2 * nShort n ω + 3 * len n ω / (n : ℝ) ^ (-1 + ζ)) * (n : ℝ) ^ (2 * ζ) =
                (2 * nShort n ω) * (n : ℝ) ^ (2 * ζ) +
                (3 * (len n ω / (n : ℝ) ^ (-1 + ζ))) * (n : ℝ) ^ (2 * ζ) := by ring
            _ ≤ 2 * (n : ℝ) ^ (1 - lam + 3 * ζ) +
                3 * (n : ℝ) ^ (1 - lam + 3 * ζ) := add_le_add hfirstBound hsecondBound
            _ = 5 * (n : ℝ) ^ (1 - lam + 3 * ζ) := by ring
    change ¬ (lis n ω ≤ 5 * (n : ℝ) ^ (1 - lam + 3 * ζ)) at hbad
    exact hbad (hω.1.trans hmain)
  have hmeasure : P (bad n) ≤ P (bad2 n) + P (bad3 n) + P (bad5 n) := by
    calc
      P (bad n) ≤ P (bad2 n ∪ bad3 n ∪ bad5 n) := measure_mono_ae hset
      _ ≤ P (bad2 n) + P (bad3 n) + P (bad5 n) := by
        calc
          P (bad2 n ∪ bad3 n ∪ bad5 n) ≤ P (bad2 n ∪ bad3 n) + P (bad5 n) := measure_union_le _ _
          _ ≤ P (bad2 n) + P (bad3 n) + P (bad5 n) := by
            gcongr
            exact measure_union_le _ _
  calc
    P (bad n) ≤ P (bad2 n) + P (bad3 n) + P (bad5 n) := hmeasure
    _ ≤ ε := by
      calc
        P (bad2 n) + P (bad3 n) + P (bad5 n) ≤ ε / 3 + ε / 3 + ε / 3 := by gcongr
        _ = ε := by
          calc
            ε / 3 + ε / 3 + ε / 3 = ε * (3⁻¹ + 3⁻¹ + 3⁻¹) := by
              simp [div_eq_mul_inv, mul_add]
            _ = ε := by
              rw [ENNReal.inv_three_add_inv_three, mul_one]

theorem limit_closure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (C b β : ℝ) (_hC : 0 < C) (hbβ : b < β)
    (h : Tendsto (fun n : ℕ => P {ω | ¬ (X n ω ≤ C * (n : ℝ) ^ b)}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => P {ω | ¬ (X n ω ≤ (n : ℝ) ^ β)}) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (β - b)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hbβ)).comp tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ (β - b) :=
    hpow.eventually (eventually_ge_atTop C)
  have hsubset : ∀ᶠ n : ℕ in atTop,
      {ω | ¬ (X n ω ≤ (n : ℝ) ^ β)} ⊆ {ω | ¬ (X n ω ≤ C * (n : ℝ) ^ b)} := by
    filter_upwards [hevent, eventually_ge_atTop (1 : ℕ)] with n hn hn1 ω hω
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
    have hnb : 0 ≤ (n : ℝ) ^ b := Real.rpow_nonneg hn0 _
    have hpowmul : (n : ℝ) ^ β = (n : ℝ) ^ b * (n : ℝ) ^ (β - b) := by
      rw [← Real.rpow_add hnpos]
      congr 1
      ring
    intro hX
    have hbound : X n ω ≤ (n : ℝ) ^ β := by
      calc
      X n ω ≤ C * (n : ℝ) ^ b := hX
      _ ≤ (n : ℝ) ^ b * (n : ℝ) ^ (β - b) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hn hnb
      _ = (n : ℝ) ^ β := hpowmul.symm
    exact hω hbound
  -- The bad events are eventually nested, so monotonicity of measure transfers convergence.
  refine ENNReal.tendsto_nhds_zero.2 ?_
  intro ε hε
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 h) ε hε, hsubset] with n hn hsub
  exact (measure_mono hsub).trans hn

end LISPowerLaw.Proofs.GateLemmas

end
