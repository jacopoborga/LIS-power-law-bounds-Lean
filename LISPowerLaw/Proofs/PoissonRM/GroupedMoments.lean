module

public import LISPowerLaw.Proofs.PoissonRM.GroupedLaplace

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {N : Ω → Measure α} {P : Measure Ω} {μ : Measure α} [SigmaFinite μ]

/-- Mixed exponential moments of finitely many counts factor by disjoint finite-mass blocks,
even when the queried sets overlap within a block. -/
theorem IsLaplacePRM.integral_mixed_exp_count_moment_blocks
    (hN : IsLaplacePRM N P μ) {m n : ℕ} (B : Fin m → Set α)
    (hB : ∀ i, MeasurableSet (B i)) (hdisj : Pairwise (Function.onFun Disjoint B))
    (hμB : ∀ i, μ (B i) < ∞) (C : Fin m → Fin n → Set α)
    (hC : ∀ i j, MeasurableSet (C i j)) (k : Fin m → Fin n → ℕ) :
    ∫ ω, ∏ i, ∏ j, (Real.exp (-((N ω (C i j ∩ B i)).toReal))) ^ k i j ∂P =
      ∏ i, Real.exp (-∫ x, 1 - Real.exp
        (-∑ j, (C i j ∩ B i).indicator (fun _ => (k i j : ℝ)) x) ∂μ) := by
  classical
  let D : Fin m → Fin n → Set α := fun i j => C i j ∩ B i
  let E : Fin m × Fin n → α → ℝ := fun p =>
    (D p.1 p.2).indicator (fun _ => (k p.1 p.2 : ℝ))
  let F : Fin m → α → ℝ := fun i x => ∑ j, E (i, j) x
  let G : α → ℝ := fun x => ∑ i, F i x
  have hD : ∀ i j, MeasurableSet (D i j) := fun i j => (hC i j).inter (hB i)
  have hμD : ∀ i j, μ (D i j) < ∞ := by
    intro i j
    exact (measure_mono Set.inter_subset_right).trans_lt (hμB i)
  have hEmeas : ∀ p, Measurable (E p) := by
    intro p
    exact measurable_const.indicator (hD p.1 p.2)
  have hEint : ∀ p, Integrable (E p) μ := by
    intro p
    dsimp [E, D]
    rw [integrable_indicator_iff (hD p.1 p.2), integrableOn_const_iff]
    exact Or.inr (hμD p.1 p.2)
  have hFmeas : ∀ i, Measurable (F i) := by
    intro i
    exact Finset.measurable_sum Finset.univ (by intro j hj; exact hEmeas (i, j))
  have hFzero : ∀ i x, 0 ≤ F i x := by
    intro i x
    dsimp [F]
    apply Finset.sum_nonneg
    intro j hj
    by_cases hx : x ∈ D i j <;> simp [E, hx]
  have hFint : ∀ i, Integrable (F i) μ := by
    intro i
    exact integrable_finsetSum Finset.univ (fun j hj => hEint (i, j))
  have hFsupport : ∀ i x, x ∉ B i → F i x = 0 := by
    intro i x hx
    apply Finset.sum_eq_zero
    intro j hj
    have hxD : x ∉ D i j := fun h => hx h.2
    simp [E, D, hxD]
  have hgroup := IsLaplacePRM.integral_exp_neg_sum_of_disjoint_supports
    hN B hB hdisj hμB F hFmeas hFzero hFsupport hFint
  have hEintAE : ∀ᵐ ω ∂P, ∀ p : Fin m × Fin n, Integrable (E p) (N ω) := by
    rw [ae_all_iff]
    intro p
    have hp := hN.2 (E p) (hEmeas p) (fun x => by
      by_cases hx : x ∈ D p.1 p.2 <;> simp [E, hx]) (hEint p)
    exact hp.1
  have hGcalc : ∀ᵐ ω ∂P,
      ∫ x, G x ∂N ω = ∑ i, ∑ j,
        (k i j : ℝ) * (N ω (D i j)).toReal := by
    filter_upwards [hEintAE] with ω hω
    have hFint' : ∀ i, Integrable (F i) (N ω) := by
      intro i
      exact integrable_finsetSum Finset.univ (fun j hj => hω (i, j))
    calc
      ∫ x, G x ∂N ω = ∑ i, ∑ j, ∫ x, E (i, j) x ∂N ω := by
        calc
          ∫ x, G x ∂N ω = ∑ i, ∫ x, F i x ∂N ω := by
            dsimp [G]
            exact integral_finsetSum Finset.univ (fun i hi => hFint' i)
          _ = ∑ i, ∑ j, ∫ x, E (i, j) x ∂N ω := by
            apply Finset.sum_congr rfl
            intro i hi
            dsimp [F]
            exact integral_finsetSum Finset.univ (fun j hj => hω (i, j))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [E, D]
        rw [integral_indicator_const _ (hD i j), smul_eq_mul, Measure.real_def]
        ring
  have hpoint : (fun ω => ∏ i, ∏ j,
      (Real.exp (-((N ω (D i j)).toReal))) ^ k i j) =ᵐ[P]
      fun ω => Real.exp (-∫ x, G x ∂N ω) := by
    filter_upwards [hGcalc] with ω hω
    rw [hω]
    simp_rw [← Real.exp_natCast_mul]
    calc
      ∏ i, ∏ j, Real.exp ((k i j : ℝ) * -((N ω (D i j)).toReal)) =
          ∏ i, ∏ j, Real.exp (-((k i j : ℝ) * (N ω (D i j)).toReal)) := by
        apply Finset.prod_congr rfl
        intro i hi
        apply Finset.prod_congr rfl
        intro j hj
        congr 1
        ring
      _ = Real.exp (∑ i, ∑ j, -((k i j : ℝ) * (N ω (D i j)).toReal)) := by
        simp_rw [Real.exp_sum]
      _ = Real.exp (-∑ i, ∑ j,
          (k i j : ℝ) * (N ω (D i j)).toReal) := by
        congr 1
        simp only [Finset.sum_neg_distrib]
  calc
    _ = ∫ ω, Real.exp (-∫ x, G x ∂N ω) ∂P := integral_congr_ae hpoint
    _ = _ := by
      simpa [G, F, E, D] using hgroup

end LISPowerLaw.Proofs.PoissonRM

end
