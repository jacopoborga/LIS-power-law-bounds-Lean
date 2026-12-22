module

public import LISPowerLaw.Proofs.Paper.Lemma25Exact.Telescope

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Lemma25Exact

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
  LISPowerLaw.Proofs.Lemma25
open scoped unitInterval ENNReal NNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {η : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))} {d : ℝ≥0}
  {a b x k : ℝ}

open Set

theorem grid_integral {f : ℝ → ℝ} (hm : Antitone f) (hn : ∀ x, 0 ≤ f x)
    (hi : IntegrableOn f (Ioi 0)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range (n*n), f (i / (n : ℝ)))
      atTop (𝓝 (∫ t in Ioi 0, f t)) := by
  have ht := intervalIntegral_tendsto_integral_Ioi (f := f) (μ := volume) 0 hi
    tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => (∫ t in (0 : ℝ)..n, f t) + (n : ℝ)⁻¹ * f 0)
      atTop (𝓝 (∫ t in Ioi 0, f t)) := by
    simpa using ht.add ((tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (f 0))
  have hb (n : ℕ) (hn' : 0 < n) :
      (∫ t in (0 : ℝ)..n, f t) ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range (n*n), f (i / (n : ℝ)) ∧
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range (n*n), f (i / (n : ℝ)) ≤
        (∫ t in (0 : ℝ)..n, f t) + (n : ℝ)⁻¹ * f 0 := by
    let g (t : ℝ) := f (t / n)
    have hg : AntitoneOn g (Icc 0 (0 + ((n*n : ℕ) : ℝ))) :=
      fun _ _ _ _ hab => hm (div_le_div_of_nonneg_right hab (by positivity))
    have hL := hg.integral_le_sum
    have hR := hg.sum_le_integral
    have heq : (n : ℝ)⁻¹ * (∫ t in (0 : ℝ)..↑(n*n : ℕ), g t) = ∫ t in (0 : ℝ)..n, f t := by
      simp [smul_eq_mul, Nat.ne_of_gt hn', g]
    simp only [zero_add] at hL hR
    rw [← heq]
    refine ⟨mul_le_mul_of_nonneg_left hL (by positivity), ?_⟩
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have htel := Finset.sum_range_sub (fun i : ℕ => g i) (n*n)
    rw [Finset.sum_sub_distrib, Nat.cast_zero] at htel
    change ∑ i ∈ Finset.range (n*n), g ↑i ≤ (∫ t in (0 : ℝ)..↑(n*n : ℕ), g t) + f 0
    have hz : g 0 = f 0 := by simp [g]
    have hpos : 0 ≤ g ↑(n*n : ℕ) := hn _
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht he
    ((eventually_gt_atTop 0).mono fun n hn => (hb n hn).1)
    ((eventually_gt_atTop 0).mono fun n hn => (hb n hn).2)

theorem exp_mesh (k : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - Real.exp (-k * (n : ℝ)⁻¹))) atTop (𝓝 k) := by
  have hd : HasDerivAt (fun t : ℝ => Real.exp (-k * t)) (-k) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (-k)).exp
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
      (eventually_gt_atTop 0).mono fun _ h => by exact inv_pos.mpr (by exact_mod_cast h)⟩
  simpa [Function.comp_def, smul_eq_mul, ← mul_neg, neg_sub]
    using (hd.tendsto_slope_zero_right.comp ht).neg

end

end LISPowerLaw.Proofs.Paper.Lemma25Exact

end

