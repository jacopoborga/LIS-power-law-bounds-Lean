module

public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import LISPowerLaw.Proofs.Brownian.KCGrid
public import LISPowerLaw.Proofs.Brownian.KCSeries

@[expose] public section

open Filter Topology
open scoped NNReal

namespace LISPowerLaw.Proofs.Brownian
/-- The lower dyadic numerator of a point at a given resolution. -/
noncomputable def dyadicFloorIndex (x : ℝ≥0) (n : ℕ) : ℕ := ⌊x * (2 : ℝ≥0) ^ n⌋₊

/-- The dyadic approximation from below, defined at every nonnegative real. -/
noncomputable def dyadicFloorPoint (x : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  dyadicPoint n (dyadicFloorIndex x n)

/-- A lower dyadic numerator remains within the bounded horizon. -/
theorem dyadicFloorIndex_le_horizon {N : ℕ} {x : ℝ≥0} (hx : x ≤ N) (n : ℕ) :
    dyadicFloorIndex x n ≤ N * 2 ^ n := by
  apply Nat.floor_le_of_le
  calc
    x * (2 : ℝ≥0) ^ n ≤ (N : ℝ≥0) * (2 : ℝ≥0) ^ n :=
      mul_le_mul_of_nonneg_right hx (by positivity)
    _ = (N * 2 ^ n : ℕ) := by norm_cast

/-- Passing to the next resolution either keeps the same point or advances one fine cell. -/
theorem dyadicFloorIndex_succ {x : ℝ≥0} (n : ℕ) :
    dyadicFloorIndex x (n + 1) = 2 * dyadicFloorIndex x n ∨
      dyadicFloorIndex x (n + 1) = 2 * dyadicFloorIndex x n + 1 := by
  let k := dyadicFloorIndex x n
  let l := dyadicFloorIndex x (n + 1)
  have hklo : (k : ℝ≥0) ≤ x * (2 : ℝ≥0) ^ n := by
    exact Nat.floor_le (by positivity)
  have hkhi : x * (2 : ℝ≥0) ^ n < (k : ℝ≥0) + 1 := Nat.lt_floor_add_one _
  have hscale : x * (2 : ℝ≥0) ^ (n + 1) =
      2 * (x * (2 : ℝ≥0) ^ n) := by
    rw [pow_succ]
    ring
  have hlo : (2 * k : ℕ) ≤ l := by
    apply Nat.le_floor
    rw [hscale]
    exact_mod_cast (mul_le_mul_of_nonneg_left hklo (show (0 : ℝ≥0) ≤ 2 by norm_num))
  have hhi : l < 2 * k + 2 := by
    apply (Nat.floor_lt (by positivity)).2
    rw [hscale]
    calc
      2 * (x * (2 : ℝ≥0) ^ n) < 2 * ((k : ℝ≥0) + 1) :=
        mul_lt_mul_of_pos_left hkhi (by norm_num)
      _ = ((2 * k + 2 : ℕ) : ℝ≥0) := by norm_cast
  omega

/-- Consecutive lower dyadic approximants have either zero or one controlled increment. -/
theorem dyadicFloorPoint_succ_dist_le {N n₀ : ℕ} {γ : ℝ}
    {f : ℝ≥0 → ℝ}
    (hinc : ∀ n ≥ n₀, ∀ k < N * 2 ^ n,
      dist (f (dyadicPoint n (k + 1))) (f (dyadicPoint n k)) ≤
        dyadicIncrementThreshold γ n)
    {x : ℝ≥0} (hx : x ≤ N) {n : ℕ} (hn : n₀ ≤ n + 1) :
    dist (f (dyadicFloorPoint x (n + 1))) (f (dyadicFloorPoint x n)) ≤
      dyadicIncrementThreshold γ (n + 1) := by
  let k := dyadicFloorIndex x n
  let l := dyadicFloorIndex x (n + 1)
  have hkN : k ≤ N * 2 ^ n := dyadicFloorIndex_le_horizon hx n
  have hlN : l ≤ N * 2 ^ (n + 1) := dyadicFloorIndex_le_horizon hx (n + 1)
  have heq : dyadicPoint n k = dyadicPoint (n + 1) (2 * k) := by
    simpa [Nat.mul_comm] using (dyadicPoint_lift n k 1)
  rcases dyadicFloorIndex_succ (x := x) n with heven | hodd
  · rw [show dyadicFloorPoint x (n + 1) = dyadicPoint (n + 1) l by rfl,
      show dyadicFloorPoint x n = dyadicPoint n k by rfl]
    have heven' : l = 2 * k := by simpa [k, l] using heven
    rw [heven', heq]
    simp
    exact (Real.rpow_pos_of_pos (by norm_num) _).le
  · have hkfine : 2 * k < N * 2 ^ (n + 1) := by omega
    have hstep := hinc (n + 1) hn (2 * k) hkfine
    rw [show dyadicFloorPoint x (n + 1) = dyadicPoint (n + 1) l by rfl,
      show dyadicFloorPoint x n = dyadicPoint n k by rfl]
    have hodd' : l = 2 * k + 1 := by simpa [k, l] using hodd
    rw [hodd', heq]
    exact hstep

/-- A dyadic point is fixed by all sufficiently fine lower-grid approximations. -/
theorem dyadicFloorPoint_eventually_eq {N : ℕ} (x : dyadicHorizonGrid N) :
    ∀ᶠ n : ℕ in Filter.atTop, dyadicFloorPoint x.1 n = x.1 := by
  obtain ⟨L, k, hk, hx⟩ := x.2
  apply Filter.eventually_atTop.2
  refine ⟨L, ?_⟩
  intro n hLn
  have hscale : x.1 * (2 : ℝ≥0) ^ n =
      (k * 2 ^ (n - L) : ℕ) := by
    rw [hx, div_eq_mul_inv]
    have hpow : (2 : ℝ≥0) ^ n = (2 : ℝ≥0) ^ L * (2 : ℝ≥0) ^ (n - L) := by
      rw [← pow_add, Nat.add_sub_of_le hLn]
    rw [hpow]
    field_simp
    norm_cast
  rw [show dyadicFloorPoint x.1 n =
      dyadicPoint n (dyadicFloorIndex x.1 n) by rfl,
    show dyadicFloorIndex x.1 n = k * 2 ^ (n - L) by
      rw [dyadicFloorIndex, hscale, Nat.floor_natCast]]
  calc
    dyadicPoint n (k * 2 ^ (n - L)) =
        dyadicPoint (L + (n - L)) (k * 2 ^ (n - L)) := by
      rw [Nat.add_sub_of_le hLn]
    _ = dyadicPoint L k := (dyadicPoint_lift L k (n - L)).symm
    _ = x.1 := hx.symm

/-- Points less than one mesh apart have floor numerators differing by at most one. -/
theorem dyadicFloorIndex_le_succ_of_sub_lt_mesh {m : ℕ} {s t : ℝ≥0}
    (hst : s ≤ t) (hgap : t - s < 1 / (2 : ℝ≥0) ^ m) :
    dyadicFloorIndex t m ≤ dyadicFloorIndex s m + 1 := by
  let a := dyadicFloorIndex s m
  let b := dyadicFloorIndex t m
  have hscale : (t - s) * (2 : ℝ≥0) ^ m < 1 := by
    exact (lt_div_iff₀ (by positivity : (0 : ℝ≥0) < 2 ^ m)).1 hgap
  have ha : (a : ℝ≥0) ≤ s * (2 : ℝ≥0) ^ m := by
    exact Nat.floor_le (by positivity)
  have ha' : s * (2 : ℝ≥0) ^ m < (a : ℝ≥0) + 1 := Nat.lt_floor_add_one _
  have hbt : t * (2 : ℝ≥0) ^ m < (a : ℝ≥0) + 2 := by
    have hmul : t * (2 : ℝ≥0) ^ m < s * (2 : ℝ≥0) ^ m + 1 := by
      calc
        t * (2 : ℝ≥0) ^ m = (s + (t - s)) * (2 : ℝ≥0) ^ m := by
          rw [add_comm, tsub_add_cancel_of_le hst]
        _ = s * (2 : ℝ≥0) ^ m + (t - s) * (2 : ℝ≥0) ^ m := by ring
        _ < s * (2 : ℝ≥0) ^ m + 1 := add_lt_add_right hscale (s * (2 : ℝ≥0) ^ m)
    calc
      t * (2 : ℝ≥0) ^ m < s * (2 : ℝ≥0) ^ m + 1 := hmul
      _ < (a : ℝ≥0) + 2 := by
        calc
          s * (2 : ℝ≥0) ^ m + 1 < ((a : ℝ≥0) + 1) + 1 :=
            add_lt_add_left ha' 1
          _ = (a : ℝ≥0) + 2 := by ring
  have hb : b < a + 2 := by
    apply (Nat.floor_lt (by positivity)).2
    exact_mod_cast hbt
  dsimp [a, b] at hb ⊢
  omega

/-- The lower-grid approximants of two points less than one mesh apart are equal or adjacent. -/
theorem dyadicFloorIndex_adjacent_of_dist_lt_mesh {m : ℕ} {s t : ℝ≥0}
    (hd : dist s t < 1 / (2 : ℝ≥0) ^ m) :
    dyadicFloorIndex s m ≤ dyadicFloorIndex t m + 1 ∧
      dyadicFloorIndex t m ≤ dyadicFloorIndex s m + 1 := by
  have hst := le_total s t
  rcases hst with hst | hts
  · constructor
    · exact Nat.le_succ_of_le (Nat.floor_mono
        (mul_le_mul_of_nonneg_right hst (by positivity)))
    · apply dyadicFloorIndex_le_succ_of_sub_lt_mesh hst
      have hdR : (t : ℝ) - s < 1 / (2 : ℝ) ^ m := by
        have h := hd
        rw [NNReal.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ t by exact_mod_cast hst))] at h
        rw [show ((2 : ℝ≥0) : ℝ) = (2 : ℝ) by norm_num] at h
        simpa only [neg_sub] using h
      have hcast : ((t - s : ℝ≥0) : ℝ) <
          ((1 / (2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_sub hst]
        exact hdR
      exact NNReal.coe_lt_coe.mpr hcast
  · constructor
    · apply dyadicFloorIndex_le_succ_of_sub_lt_mesh hts
      have hdR : (s : ℝ) - t < 1 / (2 : ℝ) ^ m := by
        have h := hd
        rw [dist_comm, NNReal.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr (show (t : ℝ) ≤ s by exact_mod_cast hts))] at h
        rw [show ((2 : ℝ≥0) : ℝ) = (2 : ℝ) by norm_num] at h
        simpa only [neg_sub] using h
      have hcast : ((s - t : ℝ≥0) : ℝ) <
          ((1 / (2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_sub hts]
        exact hdR
      exact NNReal.coe_lt_coe.mpr hcast
    · exact Nat.le_succ_of_le (Nat.floor_mono
        (mul_le_mul_of_nonneg_right hts (by positivity)))

/-- The adjacent dyadic thresholds form a summable real series. -/
theorem summable_dyadicIncrementThreshold {γ : ℝ} (hγ : 0 < γ) :
    Summable (dyadicIncrementThreshold γ) := by
  have heq (n : ℕ) : dyadicIncrementThreshold γ n =
      (2 : ℝ) ^ (-(n : ℝ) * γ) := by
    rw [dyadicIncrementThreshold]
    congr 1
    ring
  change Summable (fun n : ℕ => dyadicIncrementThreshold γ n)
  rw [show (fun n : ℕ => dyadicIncrementThreshold γ n) =
      (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ) * γ)) from funext heq]
  exact summable_dyadic_decay hγ

/-- The tail of the geometric increment thresholds beginning at level `m`. -/
noncomputable def dyadicIncrementTail (γ : ℝ) (m : ℕ) : ℝ :=
  ∑' k : ℕ, dyadicIncrementThreshold γ (m + k)

/-- These tails tend to zero as the initial level tends to infinity. -/
theorem tendsto_dyadicIncrementTail_zero {γ : ℝ} :
    Tendsto (dyadicIncrementTail γ) atTop (𝓝 0) := by
  have h := tendsto_sum_nat_add (dyadicIncrementThreshold γ)
  change Tendsto (fun m => ∑' k : ℕ, dyadicIncrementThreshold γ (m + k))
    atTop (𝓝 0)
  simpa only [Nat.add_comm] using h

/-- Chaining the fine-grid lower approximants controls the value at a dyadic endpoint. -/
theorem dist_f_dyadicFloorPoint_le_tail {N n₀ m : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {f : ℝ≥0 → ℝ}
    (hinc : ∀ n ≥ n₀, ∀ k < N * 2 ^ n,
      dist (f (dyadicPoint n (k + 1))) (f (dyadicPoint n k)) ≤
        dyadicIncrementThreshold γ n)
    (hm : n₀ ≤ m) (x : dyadicHorizonGrid N) :
    dist (f (dyadicFloorPoint x.1 m)) (f x.1.1) ≤
      ∑' j : ℕ, dyadicIncrementThreshold γ (m + 1 + j) := by
  let d : ℕ → ℝ := fun j => dyadicIncrementThreshold γ (m + 1 + j)
  have hds : Summable d := by
    dsimp [d]
    rw [show (fun j : ℕ => dyadicIncrementThreshold γ (m + 1 + j)) =
      (fun j => dyadicIncrementThreshold γ (j + (m + 1))) from by
        funext j
        congr 1
        omega]
    exact (summable_nat_add_iff (f := dyadicIncrementThreshold γ) (m + 1)).2
      (summable_dyadicIncrementThreshold hγ)
  let u : ℕ → ℝ := fun j => f (dyadicFloorPoint x.1 (m + j))
  have hu : ∀ j, dist (u j) (u j.succ) ≤ d j := by
    intro j
    have hstep := dyadicFloorPoint_succ_dist_le hinc
      (show x.1.1 ≤ N from x.1.2.2) (n := m + j) (by omega)
    simpa [u, d, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, dist_comm] using hstep
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.1 (dyadicFloorPoint_eventually_eq x)
  have huLim : Tendsto u atTop (𝓝 (f x.1.1)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_atTop.2 ⟨L, fun j hj => hj⟩] with j hj
    have hmj : L ≤ m + j := by omega
    exact (congrArg f (hL (m + j) hmj)).symm
  simpa [u, d] using dist_le_tsum_of_dist_le_of_tendsto₀ d hu hds huLim

/-- Close points have lower-grid function values separated by at most one level increment. -/
theorem dist_f_dyadicFloorPoint_pair_le {N n₀ m : ℕ} {γ : ℝ} {f : ℝ≥0 → ℝ}
    (hinc : ∀ n ≥ n₀, ∀ k < N * 2 ^ n,
      dist (f (dyadicPoint n (k + 1))) (f (dyadicPoint n k)) ≤
        dyadicIncrementThreshold γ n)
    (hm : n₀ ≤ m) {s t : ℝ≥0} (hs : s ≤ N) (ht : t ≤ N)
    (hd : dist s t < 1 / (2 : ℝ≥0) ^ m) :
    dist (f (dyadicFloorPoint s m)) (f (dyadicFloorPoint t m)) ≤
      dyadicIncrementThreshold γ m := by
  let a := dyadicFloorIndex s m
  let b := dyadicFloorIndex t m
  have hab := dyadicFloorIndex_adjacent_of_dist_lt_mesh hd
  have haN : a ≤ N * 2 ^ m := dyadicFloorIndex_le_horizon hs m
  have hbN : b ≤ N * 2 ^ m := dyadicFloorIndex_le_horizon ht m
  by_cases habEq : a = b
  · rw [show dyadicFloorPoint s m = dyadicPoint m a by rfl,
      show dyadicFloorPoint t m = dyadicPoint m b by rfl, habEq]
    simp
    exact (Real.rpow_pos_of_pos (by norm_num) _).le
  · by_cases habLt : a < b
    · have habSucc : a + 1 = b := by omega
      have hak : a < N * 2 ^ m := by omega
      have hstep := hinc m hm a hak
      rw [show dyadicFloorPoint s m = dyadicPoint m a by rfl,
        show dyadicFloorPoint t m = dyadicPoint m b by rfl, ← habSucc]
      simpa [dist_comm] using hstep
    · have hbaLt : b < a := by omega
      have hbaSucc : b + 1 = a := by omega
      have hbk : b < N * 2 ^ m := by omega
      have hstep := hinc m hm b hbk
      rw [show dyadicFloorPoint s m = dyadicPoint m a by rfl,
        show dyadicFloorPoint t m = dyadicPoint m b by rfl, ← hbaSucc]
      exact hstep

/-- Eventual dyadic increment control yields uniform continuity on a bounded dyadic horizon.

The proof is the binary chaining step: approximate each endpoint from below at each finer
dyadic level, telescope the resulting increments, and sum the geometric threshold tail. -/
theorem dyadic_uniformContinuous_of_increment_control {N n₀ : ℕ} {γ : ℝ}
    (hγ : 0 < γ) {f : ℝ≥0 → ℝ}
    (hinc : ∀ n ≥ n₀, ∀ k < N * 2 ^ n,
      dist (f (dyadicPoint n (k + 1))) (f (dyadicPoint n k)) ≤
        dyadicIncrementThreshold γ n) :
    UniformContinuous (fun x : dyadicHorizonGrid N => f x.1) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have htail : ∀ᶠ m : ℕ in atTop,
      dyadicIncrementTail γ m < ε / 3 :=
    (tendsto_dyadicIncrementTail_zero (γ := γ)).eventually
      (Iio_mem_nhds hε3)
  have htailNext : ∀ᶠ m : ℕ in atTop,
      dyadicIncrementTail γ (m + 1) < ε / 3 := by
    have hconv := (tendsto_dyadicIncrementTail_zero (γ := γ)).comp
      (tendsto_add_atTop_nat 1)
    exact hconv.eventually (Iio_mem_nhds hε3)
  have hevent : ∀ᶠ m : ℕ in atTop,
      n₀ ≤ m ∧ dyadicIncrementTail γ m < ε / 3 ∧
        dyadicIncrementTail γ (m + 1) < ε / 3 := by
    filter_upwards [eventually_atTop.2 ⟨n₀, fun m hm => hm⟩, htail, htailNext]
      with m hm hhm hhn
    exact ⟨hm, hhm, hhn⟩
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 hevent
  have hmprop := hm₀ m₀ le_rfl
  let m := m₀
  have hm : n₀ ≤ m := hmprop.1
  have htailm : dyadicIncrementTail γ m < ε / 3 := hmprop.2.1
  have htailm1 : dyadicIncrementTail γ (m + 1) < ε / 3 := hmprop.2.2
  have hbase : Summable (dyadicIncrementThreshold γ) :=
    summable_dyadicIncrementThreshold hγ
  have hshift : Summable (fun k : ℕ => dyadicIncrementThreshold γ (k + m)) :=
    (summable_nat_add_iff (f := dyadicIncrementThreshold γ) m).2 hbase
  have hfirst : dyadicIncrementThreshold γ m ≤ dyadicIncrementTail γ m := by
    have h := hshift.le_tsum 0 (fun _ _ =>
      (Real.rpow_pos_of_pos (by norm_num) _).le)
    simpa [dyadicIncrementTail, Nat.add_comm] using h
  let δNN : ℝ≥0 := 1 / (2 : ℝ≥0) ^ m
  refine ⟨(δNN : ℝ), by positivity, ?_⟩
  intro x y hxy
  change dist x.1.1 y.1.1 < (δNN : ℝ) at hxy
  have hmid := dist_f_dyadicFloorPoint_pair_le hinc hm
    x.1.2.2 y.1.2.2 hxy
  have hleft := dist_f_dyadicFloorPoint_le_tail hγ hinc hm x
  have hright := dist_f_dyadicFloorPoint_le_tail hγ hinc hm y
  have hleft' : dist (f x.1.1) (f (dyadicFloorPoint x.1.1 m)) ≤
      dyadicIncrementTail γ (m + 1) := by
    simpa [dyadicIncrementTail, dist_comm] using hleft
  have hright' : dist (f (dyadicFloorPoint y.1.1 m)) (f y.1.1) ≤
      dyadicIncrementTail γ (m + 1) := by
    simpa [dyadicIncrementTail] using hright
  calc
    dist (f x.1.1) (f y.1.1) ≤
        dist (f x.1.1) (f (dyadicFloorPoint x.1.1 m)) +
          dist (f (dyadicFloorPoint x.1.1 m)) (f y.1.1) := dist_triangle _ _ _
    _ ≤ dyadicIncrementTail γ (m + 1) +
        (dist (f (dyadicFloorPoint x.1.1 m))
          (f (dyadicFloorPoint y.1.1 m)) +
          dist (f (dyadicFloorPoint y.1.1 m)) (f y.1.1)) := by
      exact add_le_add hleft' (dist_triangle
        (f (dyadicFloorPoint x.1.1 m))
        (f (dyadicFloorPoint y.1.1 m)) (f y.1.1))
    _ ≤ dyadicIncrementTail γ (m + 1) +
        (dyadicIncrementThreshold γ m + dyadicIncrementTail γ (m + 1)) := by
      exact add_le_add le_rfl (add_le_add hmid hright')
    _ < ε := by linarith [hfirst, htailm, htailm1]

end LISPowerLaw.Proofs.Brownian

end
