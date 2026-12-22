module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

open Filter Topology
open scoped NNReal

namespace LISPowerLaw.Proofs.Brownian

/-- The `k`th point of the dyadic grid at level `n`. -/
noncomputable def dyadicPoint (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (2 ^ n : ℝ≥0)

/-- The increment threshold at dyadic level `n`. -/
noncomputable def dyadicIncrementThreshold (γ : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(γ * (n : ℝ)))

/-- A dyadic point has the same value when its numerator and denominator are refined together. -/
theorem dyadicPoint_lift (n k r : ℕ) :
    dyadicPoint n k = dyadicPoint (n + r) (k * 2 ^ r) := by
  simp only [dyadicPoint, pow_add, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

/-- Consecutive points in one dyadic level are separated by exactly one mesh width. -/
theorem dyadicPoint_succ_edist (n k : ℕ) :
    edist (dyadicPoint n (k + 1)) (dyadicPoint n k) =
      ENNReal.ofNNReal (1 / (2 ^ n : ℝ≥0)) := by
  rw [eDist_nnDist, NNReal.nnDist_eq]
  have hstep : (↑(k + 1) : ℝ≥0) / (2 ^ n : ℝ≥0) =
      (k : ℝ≥0) / (2 ^ n : ℝ≥0) + 1 / (2 ^ n : ℝ≥0) := by
    rw [Nat.cast_add, add_div]
    simp
  have hdiff : (↑(k + 1) : ℝ≥0) / (2 ^ n : ℝ≥0) -
      (k : ℝ≥0) / (2 ^ n : ℝ≥0) = 1 / (2 ^ n : ℝ≥0) := by
    rw [hstep]
    exact add_tsub_cancel_left _ _
  have hle : (k : ℝ≥0) / (2 ^ n : ℝ≥0) ≤
      (↑(k + 1) : ℝ≥0) / (2 ^ n : ℝ≥0) := by
    rw [hstep]
    exact le_add_of_nonneg_right (by positivity)
  simp only [dyadicPoint, hdiff, tsub_eq_zero_of_le hle, max_zero]

/-- The level union of the dyadic grids on the interval `[0, N]`. -/
def dyadicGrid (N : ℕ) : Set ℝ≥0 :=
  {x | ∃ n k : ℕ, k ≤ N * 2 ^ n ∧ x = (k : ℝ≥0) / (2 ^ n : ℝ≥0)}

/-- Increasing the integer horizon preserves all points of its dyadic grid. -/
theorem dyadicGrid_mono {N M : ℕ} (hNM : N ≤ M) : dyadicGrid N ⊆ dyadicGrid M := by
  rintro x ⟨n, k, hk, rfl⟩
  exact ⟨n, k, hk.trans (Nat.mul_le_mul_right (2 ^ n) hNM), rfl⟩

/-- The bounded dyadic points, viewed as a subset of the horizon interval. -/
def dyadicHorizonGrid (N : ℕ) : Set (Set.Icc (0 : ℝ≥0) N) :=
  {x | (x : ℝ≥0) ∈ dyadicGrid N}
/-- Dyadic grid points approximate every point of `[0, N]` arbitrarily closely. -/
theorem dyadicGrid_dense (N : ℕ) :
    ∀ x : ℝ≥0, x ≤ N → ∀ ε : ℝ≥0, 0 < ε →
      ∃ d ∈ dyadicGrid N, d ≤ x ∧ x - d < ε := by
  intro x hx ε hε
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (ε⁻¹ : ℝ≥0) (y := (2 : ℝ≥0)) (by norm_num)
  let k : ℕ := ⌊x * (2 : ℝ≥0) ^ n⌋₊
  let d : ℝ≥0 := (k : ℝ≥0) / (2 : ℝ≥0) ^ n
  have hden : 0 < (2 : ℝ≥0) ^ n := by positivity
  have hpow : (1 : ℝ≥0) / (2 : ℝ≥0) ^ n < ε := by
    apply (div_lt_iff₀ hden).2
    have hmul := mul_lt_mul_of_pos_left hn hε
    simpa [hε.ne'] using hmul
  have hkfloor : (k : ℝ≥0) ≤ x * (2 : ℝ≥0) ^ n := by
    exact Nat.floor_le (by positivity)
  have hxlt : x * (2 : ℝ≥0) ^ n < (k : ℝ≥0) + 1 :=
    Nat.lt_floor_add_one _
  have hscaled : x * (2 : ℝ≥0) ^ n ≤ (N : ℝ≥0) * (2 : ℝ≥0) ^ n :=
    mul_le_mul_of_nonneg_right hx (by positivity)
  have hbound : k ≤ N * 2 ^ n := by
    have hklt : k < N * 2 ^ n + 1 := by
      apply (Nat.floor_lt (by positivity)).2
      calc
        x * (2 : ℝ≥0) ^ n ≤ (N : ℝ≥0) * (2 : ℝ≥0) ^ n := hscaled
        _ < (N * 2 ^ n + 1 : ℕ) := by norm_cast; omega
    omega
  have hdx : d ≤ x := by
    dsimp [d]
    rw [div_le_iff₀ hden]
    exact hkfloor
  have hsum : x < d + (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := by
    calc
      x < ((k : ℝ≥0) + 1) / (2 : ℝ≥0) ^ n :=
        (lt_div_iff₀ hden).2 (by simpa [k, mul_comm] using hxlt)
      _ = d + (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := by simp [d, add_div]
  have hgap : x - d < (1 : ℝ≥0) / (2 : ℝ≥0) ^ n :=
    (tsub_lt_iff_right hdx).2 (by simpa [add_comm] using hsum)
  refine ⟨d, ?_, hdx, ?_⟩
  · exact ⟨n, k, hbound, rfl⟩
  · exact lt_trans hgap hpow

/-- Dyadic points are dense in the compact interval from zero to an integer horizon. -/
theorem dyadicHorizonGrid_dense (N : ℕ) : Dense (dyadicHorizonGrid N) := by
  rw [Metric.dense_iff]
  intro x ε hε
  let εNN : ℝ≥0 := ⟨ε, hε.le⟩
  have hεNN : 0 < εNN := hε
  obtain ⟨d, hd, hdx, hgap⟩ := dyadicGrid_dense N x.1 x.2.2 εNN hεNN
  have hdN : d ≤ (N : ℝ≥0) := le_trans hdx x.2.2
  have hreal : (x.1 : ℝ) - d < (ε : ℝ) := by exact_mod_cast hgap
  have hdIcc : d ∈ Set.Icc (0 : ℝ≥0) N := by
    simp only [Set.mem_Icc]
    exact ⟨by positivity, hdN⟩
  refine ⟨⟨d, hdIcc⟩, ?_⟩
  constructor
  · change dist d x.1 < ε
    have hdxR : (d : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hdx
    rw [NNReal.dist_eq, abs_of_nonpos (by linarith)]
    linarith [hreal]
  · exact hd

/-- Every point of a bounded horizon is the limit of a sequence of dyadic grid points. -/
theorem exists_dyadicHorizonGrid_seq_tendsto (N : ℕ)
    (x : Set.Icc (0 : ℝ≥0) N) :
    ∃ d : ℕ → dyadicHorizonGrid N,
      (∀ n, dist (d n : Set.Icc (0 : ℝ≥0) N) x < 1 / (n + 1 : ℝ)) ∧
      Tendsto (fun n => (d n : Set.Icc (0 : ℝ≥0) N)) atTop (𝓝 x) := by
  classical
  let hpick (n : ℕ) := (Metric.dense_iff.mp (dyadicHorizonGrid_dense N)) x
    (1 / (n + 1 : ℝ)) (by positivity)
  let point (n : ℕ) : Set.Icc (0 : ℝ≥0) N := Classical.choose (hpick n)
  have hpoint (n : ℕ) : point n ∈ Metric.ball x (1 / (n + 1 : ℝ)) ∩
      dyadicHorizonGrid N := Classical.choose_spec (hpick n)
  let d : ℕ → dyadicHorizonGrid N := fun n => ⟨point n, (hpoint n).2⟩
  have hdist (n : ℕ) : dist (d n : Set.Icc (0 : ℝ≥0) N) x <
      1 / (n + 1 : ℝ) := by
    simpa [Metric.mem_ball, dist_comm] using (hpoint n).1
  refine ⟨d, hdist, Metric.tendsto_nhds.2 ?_⟩
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (ε⁻¹)
  have hmInv : 1 / ε < (m : ℝ) := by simpa using hm
  have hsmall : 1 / (m + 1 : ℝ) < ε := by
    apply (div_lt_iff₀ (by positivity : 0 < (m + 1 : ℝ))).2
    have hm' : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).1 hmInv
    nlinarith
  have hev : ∀ᶠ n : ℕ in atTop, 1 / (n + 1 : ℝ) < ε :=
    Filter.eventually_atTop.2 ⟨m, by
      intro n hmn
      have hle : 1 / (n + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) := by
        gcongr
      exact lt_of_le_of_lt hle hsmall⟩
  filter_upwards [hev] with n hn
  exact lt_trans (hdist n) hn

/-- The same approximating sequence has the explicit extended-distance rate used in K7. -/
theorem dyadicHorizonGrid_seq_edist_bound {N : ℕ}
    {x : Set.Icc (0 : ℝ≥0) N} {d : ℕ → dyadicHorizonGrid N}
    (hdist : ∀ n, dist (d n : Set.Icc (0 : ℝ≥0) N) x < 1 / (n + 1 : ℝ)) :
    ∀ n, edist ((d n).1.1) x.1 ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
  intro n
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  exact (show dist (d n : Set.Icc (0 : ℝ≥0) N) x ≤ 1 / (n + 1 : ℝ) from (hdist n).le)

end LISPowerLaw.Proofs.Brownian

end
