module

public import LISPowerLaw.Proofs.Renewal.Harmonic

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace LISPowerLaw.Proofs.Renewal

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : ℝ≥0} {f : ℝ → ℝ} {c : ℝ}

theorem drift_bound (hf : LipschitzWith K f) (t y : ℝ) :
    ‖f t - f (t - y)‖ ≤ (K : ℝ) * ‖y‖ := by
  simpa only [dist_eq_norm, sub_sub_cancel] using hf.dist_le_mul t (t - y)

omit [IsProbabilityMeasure μ] in
theorem integrable_drift (hf : LipschitzWith K f) (hi : Integrable (fun y => y) μ) (t : ℝ) :
    Integrable (fun y => f t - f (t - y)) μ := by
  have := hf.continuous
  exact (hi.norm.const_mul (K : ℝ)).mono' (by fun_prop) (.of_forall (drift_bound hf t))

/-- Constant expected drift makes each spatial difference harmonic. -/
theorem additive_of_drift (hf : LipschitzWith K f) (hi : Integrable (fun y => y) μ)
    (hn : ∀ r : ℝ, 0 < r → μ {y | ∀ k : ℤ, y ≠ k * r} ≠ 0)
    (h0 : f 0 = 0) (he : ∀ t, (∫ y, f t - f (t - y) ∂μ) = c) (a t : ℝ) :
    f (a + t) = f a + f t := by
  let g := fun s => f (a + s) - f s
  have hg := (lipschitz_translate hf a).sub hf
  have hb (s : ℝ) : |g s| ≤ (K : ℝ) * |a| := by
    simpa only [g, Real.dist_eq, add_sub_cancel_right] using hf.dist_le_mul (a + s) s
  have hge (s : ℝ) : (∫ y, g (s - y) ∂μ) = g s := by
    have hz : (∫ y, g s - g (s - y) ∂μ) = 0 := by
      calc
        _ = ∫ y, (f (a + s) - f (a + s - y)) - (f s - f (s - y)) ∂μ := by
          apply integral_congr_ae
          filter_upwards with y
          dsimp [g]
          rw [← add_sub_assoc]
          ring
        _ = 0 := by
          rw [integral_sub (integrable_drift hf hi _) (integrable_drift hf hi _), he, he, sub_self]
    rw [integral_sub (integrable_const _) (integrable_bounded_shift hg.continuous hb s)] at hz
    simpa using (sub_eq_zero.mp hz).symm
  have h := harmonic_constant hg hb hge hn t
  simpa [g, h0, sub_eq_iff_eq_add] using h

/-- The normalization from the renewal equation fixes the linear slope. -/
theorem linear_of_drift (hf : LipschitzWith K f) (hi : Integrable (fun y => y) μ)
    (hm : 0 < ∫ y, y ∂μ) (hn : ∀ r : ℝ, 0 < r → μ {y | ∀ k : ℤ, y ≠ k * r} ≠ 0)
    (h0 : f 0 = 0) (he : ∀ t, (∫ y, f t - f (t - y) ∂μ) = c) (t : ℝ) :
    f t = t * (c / ∫ y, y ∂μ) := by
  let A : ℝ →+ ℝ := ⟨⟨f, h0⟩, additive_of_drift hf hi hn h0 he⟩
  have hlin (s : ℝ) : f s = s * f 1 := by
    have h := (A.toRealLinearMap hf.continuous).map_smul s (1 : ℝ)
    change f (s * 1) = s * f 1 at h
    rwa [mul_one] at h
  have h1 : f 1 = c / ∫ y, y ∂μ := by
    apply (eq_div_iff hm.ne').mpr
    rw [← he 0, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [h0, hlin (0 - y)]
    ring
  rw [hlin t, h1]

/-- Centered translates have pointwise convergent subsequences. -/
theorem centered_subseq (hf : LipschitzWith K f) (x : ℕ → ℝ) :
    ∃ (g : ℝ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ LipschitzWith K g ∧ g 0 = 0 ∧
      ∀ t, Tendsto (fun n => f (x (φ n) + t) - f (x (φ n))) atTop (𝓝 (g t)) := by
  let u := fun (n : ℕ) t => f (x n + t) - f (x n)
  have hu (n) : LipschitzWith K (u n) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [u, dist_sub_right] using (lipschitz_translate hf (x n)).dist_le_mul a b
  have hb (n t) : |u n t| ≤ (K : ℝ) * |t| := by
    simpa only [u, Real.dist_eq, add_sub_cancel_left] using hf.dist_le_mul (x n + t) (x n)
  obtain ⟨g, φ, hp, hg, ht⟩ := lipschitz_subseq u hu _ hb
  refine ⟨g, φ, hp, hg, ?_, ht⟩
  exact tendsto_nhds_unique (ht 0) (by simp [u])

/-- At infinity the constant drift equation passes to every centered limit.
Only the first moment is needed for domination. -/
theorem tendsto_increment_of_drift (hf : LipschitzWith K f) (hi : Integrable (fun y => y) μ)
    (hm : 0 < ∫ y, y ∂μ) (hn : ∀ r : ℝ, 0 < r → μ {y | ∀ k : ℤ, y ≠ k * r} ≠ 0)
    (he : ∀ᶠ t in atTop, (∫ y, f t - f (t - y) ∂μ) = c) (a : ℝ) :
    Tendsto (fun x => f (x + a) - f x) atTop (𝓝 (a * (c / ∫ y, y ∂μ))) := by
  apply tendsto_of_subseq_tendsto
  intro x hx
  obtain ⟨g, φ, hp, hg, h0, ht⟩ := centered_subseq hf x
  have hge (t : ℝ) : (∫ y, g t - g (t - y) ∂μ) = c := by
    let z := fun n => x (φ n) + t
    have hz : Tendsto z atTop atTop :=
      tendsto_atTop_add_const_right _ t (hx.comp hp.tendsto_atTop)
    have hl (y : ℝ) :
        Tendsto (fun n => f (z n) - f (z n - y)) atTop (𝓝 (g t - g (t - y))) := by
      simpa only [z, ← add_sub_assoc, sub_sub_sub_cancel_right] using (ht t).sub (ht (t - y))
    have hlim := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n y => f (z n) - f (z n - y)) (f := fun y => g t - g (t - y))
      (fun y => (K : ℝ) * ‖y‖) (fun n => (integrable_drift hf hi _).1)
      (hi.norm.const_mul _) (fun n => .of_forall (drift_bound hf _)) (.of_forall hl)
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (EventuallyEq.symm (hz.eventually he)))
  refine ⟨φ, ?_⟩
  rw [← linear_of_drift hg hi hm hn h0 hge a]
  exact ht a

end LISPowerLaw.Proofs.Renewal

end
