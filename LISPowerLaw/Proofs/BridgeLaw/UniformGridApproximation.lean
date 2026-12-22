module

public import LISPowerLaw.Proofs.BridgeLaw.GridFirstCrossingMeasure

/-! Uniform-grid approximation of maxima of continuous paths and Brownian reflection bounds. -/

@[expose] public section

open MeasureTheory
open ProbabilityTheory
open Filter Topology
open scoped NNReal

namespace LISPowerLaw.Proofs.BridgeLaw

/-- The uniform partition with `n + 1` time steps, including both endpoints. -/
noncomputable def uniformUnitGrid (n : ℕ) (i : Fin (n + 2)) : ℝ≥0 :=
  Real.toNNReal ((i.val : ℝ) / (n + 1))

/-- Real-coordinate formula for a uniform grid point. -/
theorem uniformUnitGrid_val (n : ℕ) (i : Fin (n + 2)) :
    (uniformUnitGrid n i).val = (i.val : ℝ) / (n + 1) := by
  dsimp [uniformUnitGrid]
  exact max_eq_left (by positivity)

/-- The uniform unit grid starts at zero. -/
theorem uniformUnitGrid_zero (n : ℕ) : uniformUnitGrid n 0 = 0 := by
  apply NNReal.coe_injective
  change (uniformUnitGrid n 0).val = (0 : ℝ≥0).val
  rw [uniformUnitGrid_val]
  simp

/-- The uniform unit grid ends at one. -/
theorem uniformUnitGrid_last (n : ℕ) :
    uniformUnitGrid n (Fin.last (n + 1)) = 1 := by
  apply NNReal.coe_injective
  change (uniformUnitGrid n (Fin.last (n + 1))).val = (1 : ℝ≥0).val
  rw [uniformUnitGrid_val]
  simp only [Fin.val_last]
  push_cast
  exact div_self (show (n + 1 : ℝ) ≠ 0 by positivity)

/-- The uniform unit grid is monotone. -/
theorem monotone_uniformUnitGrid (n : ℕ) : Monotone (uniformUnitGrid n) := by
  intro i j hij
  change (uniformUnitGrid n i).val ≤ (uniformUnitGrid n j).val
  rw [uniformUnitGrid_val, uniformUnitGrid_val]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast Fin.le_iff_val_le_val.mp hij) (by positivity)

/-- Every adjacent interval of the uniform unit grid has the same length. -/
theorem nnDist_uniformUnitGrid_adjacent (n : ℕ) (i : Fin (n + 1)) :
    nnDist (uniformUnitGrid n i.succ).val
      (uniformUnitGrid n i.castSucc).val = (1 : ℝ≥0) / (n + 1) := by
  have hdiff : (uniformUnitGrid n i.succ).val -
      (uniformUnitGrid n i.castSucc).val = (1 : ℝ) / (n + 1) := by
    rw [uniformUnitGrid_val, uniformUnitGrid_val]
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast
    field_simp
    ring
  rw [Real.nnDist_eq, hdiff]
  apply NNReal.coe_injective
  rw [Real.coe_nnabs, abs_of_pos]
  · simp
  · positivity

/-- Every point of the unit interval is within one mesh length of a point of the uniform grid. -/
theorem exists_uniformUnitGrid_near (n : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    ∃ i : Fin (n + 2),
      |(uniformUnitGrid n i).val - (t : ℝ)| ≤ 1 / (n + 1 : ℝ) := by
  let N : ℝ := n + 1
  let k : ℕ := ⌊N * (t : ℝ)⌋₊
  have hN : 0 < N := by dsimp [N]; positivity
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have harg0 : 0 ≤ N * (t : ℝ) := mul_nonneg hN.le ht0
  have hk_le : (k : ℝ) ≤ N * (t : ℝ) := by
    exact Nat.floor_le harg0
  have harglt : N * (t : ℝ) < (k : ℝ) + 1 := by
    exact Nat.lt_floor_add_one _
  have hkN : k ≤ n + 1 := by
    have hKNreal : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      calc
        (k : ℝ) ≤ N * (t : ℝ) := hk_le
        _ ≤ N := by simpa using mul_le_mul_of_nonneg_left ht1 hN.le
        _ = ((n + 1 : ℕ) : ℝ) := by simp [N]
    exact_mod_cast hKNreal
  let i : Fin (n + 2) := ⟨k, by omega⟩
  refine ⟨i, ?_⟩
  rw [uniformUnitGrid_val]
  have hleft : (k : ℝ) / N ≤ (t : ℝ) := by
    rw [div_le_iff₀ hN]
    nlinarith [hk_le]
  have hright : (t : ℝ) < ((k : ℝ) + 1) / N := by
    rw [lt_div_iff₀ hN]
    nlinarith [harglt]
  have hmesh : ((k : ℝ) + 1) / N - (k : ℝ) / N = 1 / N := by
    field_simp
    ring
  rw [abs_of_nonpos (sub_nonpos.mpr hleft)]
  dsimp [N] at hright hmesh ⊢
  linarith

/-- Samples from every sufficiently fine uniform grid approximate each value of a continuous
unit-interval path from below. -/
theorem eventually_exists_uniformUnitGrid_value_close (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : Set.Icc (0 : ℝ) 1,
      ∃ i : Fin (n + 2), ∃ s : Set.Icc (0 : ℝ) 1,
        (s : ℝ) = (uniformUnitGrid n i).val ∧ f t - ε < f s := by
  obtain ⟨δ, hδ, hcont⟩ := f.uniform_continuity (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, ?_⟩
  intro n hn t
  have hNle : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hNmul : 1 < δ * (N : ℝ) := by
    rw [div_lt_iff₀ hδ] at hN
    nlinarith [hN]
  have hmul : δ * (N : ℝ) ≤ δ * (n : ℝ) :=
    mul_le_mul_of_nonneg_left hNle hδ.le
  have hmul' : 1 < δ * ((n + 1 : ℕ) : ℝ) := by
    have hNn : 1 < δ * (n : ℝ) := lt_of_lt_of_le hNmul hmul
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
    rw [hcast]
    nlinarith [hNn, hδ]
  have hmesh : 1 / (n + 1 : ℝ) < δ := by
    rw [div_lt_iff₀ (by positivity : (n + 1 : ℝ) > 0)]
    nlinarith [hmul']
  obtain ⟨i, hi⟩ := exists_uniformUnitGrid_near n t
  let s : Set.Icc (0 : ℝ) 1 := ⟨(uniformUnitGrid n i).val,
    ⟨(uniformUnitGrid n i).val_nonneg, by
      have his : i ≤ Fin.last (n + 1) := Fin.le_last _
      have hmono := monotone_uniformUnitGrid n his
      rw [uniformUnitGrid_last] at hmono
      exact_mod_cast hmono⟩⟩
  have hdist : dist t s < δ := by
    change dist (t : ℝ) (s : ℝ) < δ
    rw [Real.dist_eq]
    have hdist' : |(t : ℝ) - (s : ℝ)| =
        |(uniformUnitGrid n i).val - (t : ℝ)| := by
      dsimp [s]
      rw [abs_sub_comm]
    rw [hdist']
    exact lt_of_le_of_lt hi hmesh
  have hval := hcont hdist
  refine ⟨i, s, rfl, ?_⟩
  have habs : |f t - f s| < ε / 2 := by simpa [Real.dist_eq] using hval
  have hright := (abs_lt.mp habs).2
  linarith [hε]

/-- Values on every sufficiently fine uniform grid approximate the maximum of a continuous path
from below. -/
theorem eventually_exists_uniformUnitGrid_value_close_to_max
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ i : Fin (n + 2), ∃ s : Set.Icc (0 : ℝ) 1,
      (s : ℝ) = (uniformUnitGrid n i).val ∧ pathMaximum f - ε < f s := by
  obtain ⟨N, hN⟩ := eventually_exists_uniformUnitGrid_value_close f hε
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨i, s, hs, hval⟩ := hN n hn (pathMaximumPoint f)
  exact ⟨i, s, hs, by simpa [pathMaximum] using hval⟩

/-- If a continuous path reaches `x`, every sufficiently fine uniform grid reaches any fixed
strictly smaller level. -/
theorem eventually_uniformUnitGrid_crosses_below_level
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) {x ε : ℝ}
    (hx : x ≤ pathMaximum f) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ i : Fin (n + 2), ∃ s : Set.Icc (0 : ℝ) 1,
      (s : ℝ) = (uniformUnitGrid n i).val ∧ x - ε < f s := by
  obtain ⟨N, hN⟩ := eventually_exists_uniformUnitGrid_value_close_to_max f hε
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨i, s, hs, hvalue⟩ := hN n hn
  refine ⟨i, s, hs, ?_⟩
  linarith

/-- The lower reflection estimate on the uniform unit grid, with its error written as one repeated
Gaussian bound. -/
theorem gaussian_tail_le_brownian_uniform_grid_max_lower_add_exp_error
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (n : ℕ)
    (x y ε : ℝ) (hx : 0 ≤ x) (hy : y ≤ x) (hε : 0 ≤ ε) :
    gaussianReal 0 1 (Set.Ici (2 * x + 2 * ε - y)) ≤
      P {ω | (∃ k : Fin (n + 2),
          x ≤ W (uniformUnitGrid n k) ω - W (uniformUnitGrid n 0) ω) ∧
          W (uniformUnitGrid n (Fin.last (n + 1))) ω -
            W (uniformUnitGrid n 0) ω ≤ y} +
      (n + 1) • ENNReal.ofReal
        (2 * Real.exp (-ε ^ 2 /
          (2 * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))))) := by
  have h := gaussian_tail_le_brownian_grid_max_lower_add_exp_errors
    hW (n + 1) (uniformUnitGrid n) (monotone_uniformUnitGrid n)
    (uniformUnitGrid_zero n) (uniformUnitGrid_last n) x y ε hx hy hε
  have hsum : (∑ i : Fin (n + 1), ENNReal.ofReal
      (2 * Real.exp (-ε ^ 2 /
        (2 * (nnDist (uniformUnitGrid n i.succ).val
          (uniformUnitGrid n i.castSucc).val : ℝ))))) =
      (n + 1) • ENNReal.ofReal
        (2 * Real.exp (-ε ^ 2 /
          (2 * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))))) := by
    calc
      _ = ∑ i : Fin (n + 1), ENNReal.ofReal
          (2 * Real.exp (-ε ^ 2 /
            (2 * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))))) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [nnDist_uniformUnitGrid_adjacent]
        simp only [NNReal.coe_div, Nat.cast_add, Nat.cast_one]
        push_cast
        rfl
      _ = (n + 1) • ENNReal.ofReal
          (2 * Real.exp (-ε ^ 2 /
            (2 * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))))) := by simp
  rw [hsum] at h
  simpa [uniformUnitGrid] using h

/-- The corresponding upper reflection estimate on the uniform unit grid. -/
theorem measure_brownian_uniform_grid_max_lower_le_gaussian_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (n : ℕ)
    (x y : ℝ) :
    P {ω | (∃ k : Fin (n + 2),
        x ≤ W (uniformUnitGrid n k) ω - W (uniformUnitGrid n 0) ω) ∧
        W (uniformUnitGrid n (Fin.last (n + 1))) ω -
          W (uniformUnitGrid n 0) ω ≤ y} ≤
      gaussianReal 0 1 (Set.Ici (2 * x - y)) := by
  have h := measure_brownian_grid_max_lower_le_gaussian_tail hW (n + 1)
    (uniformUnitGrid n) (monotone_uniformUnitGrid n)
    (uniformUnitGrid_zero n) (uniformUnitGrid_last n) x y
  simpa [uniformUnitGrid] using h
end LISPowerLaw.Proofs.BridgeLaw

end
