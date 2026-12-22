module

public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Basic
public import LISPowerLaw.Proofs.Brownian.KCSeries

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace LISPowerLaw.Proofs.Brownian

/-- Summable event measures imply that almost every point belongs to only finitely many events. -/
theorem ae_eventually_not_mem_events {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (events : ℕ → Set Ω) (hfinite : (∑' n, P (events n)) ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ events n :=
  MeasureTheory.ae_eventually_notMem hfinite

/-- The Borel--Cantelli conclusion holds simultaneously for countably many event families. -/
theorem ae_forall_nat_eventually_not_mem {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (events : ℕ → ℕ → Set Ω)
    (hfinite : ∀ N, (∑' n, P (events N n)) ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ N, ∀ᶠ n in atTop, ω ∉ events N n := by
  rw [ae_all_iff]
  intro N
  exact ae_eventually_not_mem_events P (events N) (hfinite N)

/-- Finite unions at each dyadic level preserve a summable event bound. -/
theorem summable_finite_level_unions {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℕ) (events : ℕ → ℕ → Set Ω) (bound : ℕ → ℝ≥0∞)
    (hevent : ∀ n k, k < N * 2 ^ n → P (events n k) ≤ bound n)
    (hsum : (∑' n, (N * 2 ^ n : ℝ≥0∞) * bound n) ≠ ⊤) :
    (∑' n, P (⋃ k ∈ Finset.range (N * 2 ^ n), events n k)) ≠ ⊤ := by
  refine ne_top_of_le_ne_top hsum ?_
  apply tsum_le_tsum
  intro n
  calc
    P (⋃ k ∈ Finset.range (N * 2 ^ n), events n k) ≤
        ∑ k ∈ Finset.range (N * 2 ^ n), P (events n k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range (N * 2 ^ n), bound n := by
      apply Finset.sum_le_sum
      intro k hk
      exact hevent n k (Finset.mem_range.mp hk)
    _ = (N * 2 ^ n : ℝ≥0∞) * bound n := by simp [Finset.sum_const, nsmul_eq_mul]
end LISPowerLaw.Proofs.Brownian

end
