module

public import LISPowerLaw.Proofs.PoissonRM.Core
public import LISPowerLaw.Proofs.PoissonRM.CountLaw


@[expose] public section

namespace LISPowerLaw.Proofs.PoissonRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {N : Ω → Measure α} {P : Measure Ω} {μ : Measure α} [SigmaFinite μ]

/-- Laplace functionals factor across finitely many disjoint finite-mass blocks for tests
supported on their respective blocks. -/
theorem IsLaplacePRM.integral_exp_neg_sum_of_disjoint_supports
    (hN : IsLaplacePRM N P μ) {n : ℕ} (B : Fin n → Set α)
    (hB : ∀ i, MeasurableSet (B i)) (hdisj : Pairwise (Function.onFun Disjoint B))
    (hμB : ∀ i, μ (B i) < ∞) (f : Fin n → α → ℝ)
    (hf : ∀ i, Measurable (f i)) (hf0 : ∀ i x, 0 ≤ f i x)
    (hfsupport : ∀ i x, x ∉ B i → f i x = 0) (hfi : ∀ i, Integrable (f i) μ) :
    ∫ ω, Real.exp (-∫ x, ∑ i, f i x ∂N ω) ∂P =
      ∏ i, Real.exp (-∫ x, 1 - Real.exp (-f i x) ∂μ) := by
  classical
  let g : α → ℝ := fun x => ∑ i, f i x
  have hgm : Measurable g := by
    exact Finset.measurable_sum Finset.univ (by intro i hi; exact hf i)
  have hg0 : ∀ x, 0 ≤ g x := by
    intro x
    exact Finset.sum_nonneg fun i hi => hf0 i x
  have hgi : Integrable g μ := by
    exact integrable_finsetSum Finset.univ (fun i hi => hfi i)
  have hdefect (x : α) : 1 - Real.exp (-g x) = ∑ i, (1 - Real.exp (-f i x)) := by
    classical
    by_cases hx : ∃ i, x ∈ B i
    · let i : Fin n := Classical.choose hx
      have hi : x ∈ B i := Classical.choose_spec hx
      have hzero : ∀ j, j ≠ i → f j x = 0 := by
        intro j hji
        by_contra hj
        have hxj : x ∈ B j := by
          by_contra hxj
          exact hj (hfsupport j x hxj)
        exact (hdisj hji).le_bot ⟨hxj, hi⟩
      have hsum : ∑ j, f j x = f i x := by
        rw [Finset.sum_eq_single i]
        · intro j hj hji
          exact hzero j hji
        · intro hi'
          exact (hi' (Finset.mem_univ i)).elim
      have hsum' : ∑ j, (1 - Real.exp (-f j x)) = 1 - Real.exp (-f i x) := by
        rw [Finset.sum_eq_single i]
        · intro j hj hji
          simp [hzero j hji]
        · intro hi'
          exact (hi' (Finset.mem_univ i)).elim
      change 1 - Real.exp (-∑ j, f j x) = ∑ j, (1 - Real.exp (-f j x))
      rw [hsum, hsum']
    · have hzero : ∀ i, f i x = 0 := by
        intro i
        by_contra hi
        exact hx ⟨i, by_contra fun hnot => hi (hfsupport i x hnot)⟩
      simp [g, hzero]
  have hdefectInt : ∀ i, Integrable (fun x => 1 - Real.exp (-f i x)) μ := by
    intro i
    have hmajor : Integrable ((B i).indicator fun _ => (1 : ℝ)) μ := by
      rw [integrable_indicator_iff (hB i), integrableOn_const_iff]
      exact Or.inr (hμB i)
    have hmeas : AEStronglyMeasurable (fun x => 1 - Real.exp (-f i x)) μ :=
      ((measurable_const.sub (Real.continuous_exp.measurable.comp (measurable_neg.comp (hf i)))).aestronglyMeasurable)
    apply Integrable.mono hmajor hmeas
    filter_upwards with x
    by_cases hx : x ∈ B i
    · have hnonneg : 0 ≤ 1 - Real.exp (-f i x) := by
        rw [sub_nonneg, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (hf0 i x)
      have hle : 1 - Real.exp (-f i x) ≤ 1 := by
        linarith [Real.exp_pos (-(f i x))]
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      calc
        1 - Real.exp (-f i x) ≤ 1 := hle
        _ = ‖((B i).indicator (fun _ => (1 : ℝ))) x‖ := by simp [Set.indicator, hx]
    · have hfzero := hfsupport i x hx
      simp [Set.indicator, hx, hfzero]
  have hsumDefect : ∫ x, 1 - Real.exp (-g x) ∂μ =
      ∑ i, ∫ x, 1 - Real.exp (-f i x) ∂μ := by
    calc
      _ = ∫ x, ∑ i, (1 - Real.exp (-f i x)) ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hdefect
      _ = _ := by
        exact integral_finsetSum Finset.univ (fun i hi => hdefectInt i)
  have hLap := (hN.2 g hgm hg0 hgi).2.2
  calc
    _ = Real.exp (-∫ x, 1 - Real.exp (-g x) ∂μ) := hLap
    _ = ∏ i, Real.exp (-∫ x, 1 - Real.exp (-f i x) ∂μ) := by
      rw [hsumDefect, ← Finset.sum_neg_distrib, ← Real.exp_sum]

end LISPowerLaw.Proofs.PoissonRM

end
