module

public import LISPowerLaw.Proofs.Brownian.KCGrid
public import Mathlib.Probability.Process.Kolmogorov
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Instances.Real.Lemmas
public import LISPowerLaw.Proofs.Brownian.KCBorelCantelli
public import LISPowerLaw.Proofs.Brownian.KCMarkov

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace LISPowerLaw.Proofs.Brownian

/-- The event that some level-`n` increment on `[0, N]` exceeds the threshold. -/
noncomputable def dyadicLevelBadEvent {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (N : ℕ) (γ : ℝ) (n : ℕ) : Set Ω :=
  ⋃ k ∈ Finset.range (N * 2 ^ n),
    {ω | dyadicIncrementThreshold γ n ≤
      dist (X (dyadicPoint n (k + 1)) ω) (X (dyadicPoint n k) ω)}

/-- Paths whose dyadic increments on `[0, N]` are eventually below the prescribed thresholds. -/
noncomputable def goodHorizonSet {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (N : ℕ) (γ : ℝ) : Set Ω :=
  ⋃ n₀ : ℕ, ⋂ n : ℕ, ⋂ k : ℕ,
    if n₀ ≤ n ∧ k < N * 2 ^ n then
      {ω | dist (X (dyadicPoint n (k + 1)) ω) (X (dyadicPoint n k) ω) <
        dyadicIncrementThreshold γ n}
    else Set.univ

/-- The good-horizon condition says precisely that only finitely many level events occur. -/
theorem mem_goodHorizonSet_iff_eventually_not_bad {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (N : ℕ) (γ : ℝ) (ω : Ω) :
    ω ∈ goodHorizonSet X N γ ↔ ∀ᶠ n in Filter.atTop,
      ω ∉ dyadicLevelBadEvent X N γ n := by
  simp [goodHorizonSet, dyadicLevelBadEvent, Filter.eventually_atTop,
    Finset.mem_range, not_le, and_imp]
  constructor
  · rintro ⟨n₀, hn₀⟩
    refine ⟨n₀, ?_⟩
    intro n hn k hk
    exact hn₀ n k hn hk
  · rintro ⟨n₀, hn₀⟩
    refine ⟨n₀, ?_⟩
    intro n k hn hk
    exact hn₀ n hn k hk

/-- Paths satisfying the eventual dyadic increment condition on every integer horizon. -/
noncomputable def goodSet {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (γ : ℝ) : Set Ω :=
  ⋂ N : ℕ, goodHorizonSet X N γ

/-- The eventual dyadic increment condition is measurable. -/
theorem measurableSet_goodHorizonSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} {p q : ℝ} {M : ℝ≥0}
    (hX : IsKolmogorovProcess X P p q M) (N : ℕ) (γ : ℝ) :
    MeasurableSet (goodHorizonSet X N γ) := by
  classical
  unfold goodHorizonSet
  apply MeasurableSet.iUnion
  intro n₀
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iInter
  intro k
  by_cases hn : n₀ ≤ n
  · by_cases hk : k < N * 2 ^ n
    · simp only [hn, hk, and_self, ↓reduceIte]
      have hm : Measurable (fun ω =>
          dist (X (dyadicPoint n (k + 1)) ω) (X (dyadicPoint n k) ω)) :=
        continuous_dist.measurable.comp
          (Measurable.prodMk (hX.measurable (dyadicPoint n (k + 1)))
            (hX.measurable (dyadicPoint n k)))
      exact hm measurableSet_Iio
    · simp [hn, hk]
  · simp [hn]

/-- The simultaneous good-path event is measurable as a countable intersection. -/
theorem measurableSet_goodSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} {p q : ℝ} {M : ℝ≥0}
    (hX : IsKolmogorovProcess X P p q M) (γ : ℝ) :
    MeasurableSet (goodSet X γ) := by
  unfold goodSet
  exact MeasurableSet.iInter fun N => measurableSet_goodHorizonSet hX N γ

/-- Summable bad-level events give the simultaneous good-path condition on every horizon. -/
theorem ae_mem_goodSet_of_summable_bad_events {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (γ : ℝ)
    (hfinite : ∀ N, (∑' n, P (dyadicLevelBadEvent X N γ n)) ≠ ⊤) :
    ∀ᵐ ω ∂P, ω ∈ goodSet X γ := by
  have hbc : ∀ᵐ ω ∂P, ∀ N, ∀ᶠ n in Filter.atTop,
      ω ∉ dyadicLevelBadEvent X N γ n := by
    exact ae_forall_nat_eventually_not_mem P
      (fun N n => dyadicLevelBadEvent X N γ n) hfinite
  filter_upwards [hbc] with ω hω
  simp only [goodSet, Set.mem_iInter]
  intro N
  exact (mem_goodHorizonSet_iff_eventually_not_bad X N γ ω).2 (hω N)
/-- Summable union bounds for the individual dyadic increments imply summability of level events. -/
theorem summable_dyadicLevelBadEvents {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (N : ℕ) (γ : ℝ)
    (bound : ℕ → ℝ≥0∞)
    (hbound : ∀ n k, k < N * 2 ^ n →
      P {ω | dyadicIncrementThreshold γ n ≤
        dist (X (dyadicPoint n (k + 1)) ω) (X (dyadicPoint n k) ω)} ≤ bound n)
    (hsum : (∑' n, (N * 2 ^ n : ℝ≥0∞) * bound n) ≠ ⊤) :
    (∑' n, P (dyadicLevelBadEvent X N γ n)) ≠ ⊤ := by
  apply summable_finite_level_unions P N
    (fun n k => {ω | dyadicIncrementThreshold γ n ≤
      dist (X (dyadicPoint n (k + 1)) ω) (X (dyadicPoint n k) ω)}) bound hbound hsum

/-- The K2 Markov estimate at the threshold used to define a bad dyadic increment. -/
theorem dyadicLevelIncrement_probability_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {p q : ℝ} {M : ℝ≥0}
    (hX : IsKolmogorovProcess X P p q M) (γ : ℝ) (n k : ℕ) :
    P {ω | dyadicIncrementThreshold γ n ≤
      dist (X (dyadicPoint n (k + 1)) ω) (X (dyadicPoint n k) ω)} ≤
      (M * (ENNReal.ofNNReal (1 / (2 ^ n : ℝ≥0))) ^ q) /
        (ENNReal.ofReal (dyadicIncrementThreshold γ n)) ^ p := by
  let δ : ℝ≥0 := ⟨dyadicIncrementThreshold γ n, by
    dsimp [dyadicIncrementThreshold]
    positivity⟩
  have hδ : 0 < δ := by
    dsimp [δ, dyadicIncrementThreshold]
    exact Real.rpow_pos_of_pos (by norm_num) _
  convert dyadic_increment_tail_bound hX n k δ hδ using 1 <;> rfl

/-- K2 in its simplified geometric form before the union over grid points. -/
theorem dyadicLevelIncrement_geometric_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {p q : ℝ} {M : ℝ≥0}
    (hX : IsKolmogorovProcess X P p q M) (γ : ℝ) (n k : ℕ) :
    P {ω | dyadicIncrementThreshold γ n ≤
      dist (X (dyadicPoint n (k + 1)) ω) (X (dyadicPoint n k) ω)} ≤
      ENNReal.ofReal ((M : ℝ) *
        (2 : ℝ) ^ (-(n : ℝ) * (q - γ * p))) := by
  calc
    P {ω | dyadicIncrementThreshold γ n ≤
        dist (X (dyadicPoint n (k + 1)) ω) (X (dyadicPoint n k) ω)} ≤
      (M * (ENNReal.ofNNReal (1 / (2 ^ n : ℝ≥0))) ^ q) /
        (ENNReal.ofReal (dyadicIncrementThreshold γ n)) ^ p :=
      dyadicLevelIncrement_probability_bound hX γ n k
    _ = ENNReal.ofReal ((M : ℝ) *
        (2 : ℝ) ^ (-(n : ℝ) * (q - γ * p))) := by
      have hmesh : 0 < (2 : ℝ) ^ (-(n : ℝ)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have hthreshold : 0 < dyadicIncrementThreshold γ n := by
        dsimp [dyadicIncrementThreshold]
        exact Real.rpow_pos_of_pos (by norm_num) _
      rw [ennreal_dyadic_mesh, ← ENNReal.ofReal_coe_nnreal]
      rw [ENNReal.ofReal_rpow_of_nonneg hmesh.le hX.q_pos.le,
        ENNReal.ofReal_rpow_of_nonneg hthreshold.le hX.p_pos.le]
      rw [← ENNReal.ofReal_mul (show 0 ≤ (M : ℝ) by positivity)]
      rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hthreshold p)]
      congr 1
      rw [dyadicIncrementThreshold]
      calc
        (M : ℝ) * ((2 : ℝ) ^ (-(n : ℝ))) ^ q /
            ((2 : ℝ) ^ (-(γ * (n : ℝ)))) ^ p =
          (M : ℝ) * (((2 : ℝ) ^ (-(n : ℝ))) ^ q /
            ((2 : ℝ) ^ (-(γ * (n : ℝ)))) ^ p) := by ring
        _ = (M : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (q - γ * p)) := by
          rw [real_dyadic_markov_rate]
/-- The K2 increment bounds, when summable over levels and grid points, give the K3 good set. -/
theorem ae_mem_goodSet_of_summable_dyadic_increment_bounds {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (γ : ℝ) (bound : ℕ → ℕ → ℝ≥0∞)
    (hbound : ∀ N n k, k < N * 2 ^ n →
      P {ω | dyadicIncrementThreshold γ n ≤
        dist (X (dyadicPoint n (k + 1)) ω) (X (dyadicPoint n k) ω)} ≤ bound N n)
    (hsum : ∀ N : ℕ,
      (∑' n, ((N * 2 ^ n : ℕ) : ℝ≥0∞) * bound N n) ≠ ⊤) :
    ∀ᵐ ω ∂P, ω ∈ goodSet X γ := by
  apply ae_mem_goodSet_of_summable_bad_events γ
  intro N
  have hsum' : (∑' n, (N * 2 ^ n : ℝ≥0∞) * bound N n) ≠ ⊤ := by
    simpa [Nat.cast_mul, Nat.cast_pow] using hsum N
  exact summable_dyadicLevelBadEvents N γ (bound N) (hbound N) hsum'

/-- The Kolmogorov tail estimate makes the simultaneous dyadic good set conull. -/
theorem ae_mem_goodSet_of_kolmogorov_bounds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {p q : ℝ} {M : ℝ≥0}
    (hX : IsKolmogorovProcess X P p q M) (γ : ℝ)
    (hγq : γ < (q - 1) / p) : ∀ᵐ ω ∂P, ω ∈ goodSet X γ := by
  let α : ℝ := q - 1 - γ * p
  have hα : 0 < α := by
    dsimp [α]
    exact kolmogorov_grid_decay_exponent_pos hX.p_pos hγq
  let bound : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal ((M : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (q - γ * p)))
  have hbound : ∀ N n k, k < N * 2 ^ n →
      P {ω | dyadicIncrementThreshold γ n ≤
        dist (X (dyadicPoint n (k + 1)) ω) (X (dyadicPoint n k) ω)} ≤ bound n := by
    intro N n k hk
    exact dyadicLevelIncrement_geometric_bound hX γ n k
  have hsum : ∀ N : ℕ,
      (∑' n, ((N * 2 ^ n : ℕ) : ℝ≥0∞) * bound n) ≠ ⊤ := by
    intro N
    have hterm (n : ℕ) :
        ((N * 2 ^ n : ℕ) : ℝ≥0∞) * bound n =
          ENNReal.ofReal ((N : ℝ) * (M : ℝ) *
            (2 : ℝ) ^ (-(n : ℝ) * α)) := by
      rw [show ((N * 2 ^ n : ℕ) : ℝ≥0∞) =
        ENNReal.ofReal ((N * 2 ^ n : ℕ) : ℝ) by simp]
      rw [← ENNReal.ofReal_mul (show 0 ≤ ((N * 2 ^ n : ℕ) : ℝ) by positivity)]
      congr 1
      rw [Nat.cast_mul, Nat.cast_pow]
      calc
        (N : ℝ) * (2 : ℝ) ^ n *
            ((M : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (q - γ * p))) =
          (N : ℝ) * (M : ℝ) *
            ((2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (q - γ * p))) := by
              simp only [Real.rpow_natCast]
              ring
        _ = (N : ℝ) * (M : ℝ) *
            (2 : ℝ) ^ (-(n : ℝ) * (q - 1 - γ * p)) := by
              rw [real_dyadic_grid_rate]
        _ = (N : ℝ) * (M : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * α) := by
              rfl
    have hfinite : (∑' n : ℕ, ENNReal.ofReal ((N : ℝ) * (M : ℝ) *
        (2 : ℝ) ^ (-(n : ℝ) * α))) ≠ ⊤ :=
      ennreal_tsum_dyadic_decay_ne_top (C := (N : ℝ) * (M : ℝ)) hα
    rw [show (∑' n, ((N * 2 ^ n : ℕ) : ℝ≥0∞) * bound n) =
      ∑' n : ℕ, ENNReal.ofReal ((N : ℝ) * (M : ℝ) *
        (2 : ℝ) ^ (-(n : ℝ) * α)) by
        apply tsum_congr
        intro n
        exact hterm n]
    exact hfinite
  apply ae_mem_goodSet_of_summable_dyadic_increment_bounds γ
    (fun _ n => bound n) hbound
  intro N
  simpa [Nat.cast_mul, Nat.cast_pow] using hsum N

end LISPowerLaw.Proofs.Brownian

end
