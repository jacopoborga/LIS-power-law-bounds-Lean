module

public import LISPowerLaw.Proofs.Lemma25.PotentialConvolution
public import LISPowerLaw.Proofs.Lemma25.TiltTail

@[expose] public section

namespace LISPowerLaw.Proofs.Lemma25
open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal


/-- Each right-endpoint sample is bounded by the integral over the preceding
unit interval. These half-open intervals are disjoint. -/
theorem tsum_tail_le_integral (g : ℝ → ℝ≥0∞) (hg : Antitone g) (y : ℝ) :
    ∑' k : ℕ, g (y + k) ≤ ∫⁻ z in Set.Ioi (y - 1), g z ∂volume := by
  let cell (k : ℕ) := Set.Ioc (y + k - 1) (y + k)
  have hdis : Pairwise (Function.onFun Disjoint cell) := by
    have hlt (i j : ℕ) (h : i < j) : Disjoint (cell i) (cell j) := by
      apply Set.Ioc_disjoint_Ioc_of_le
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
      linarith
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm
  have hsub : (⋃ k, cell k) ⊆ Set.Ioi (y - 1) := by
    intro z hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    change y - 1 < z
    linarith [hk.1, Nat.cast_nonneg (α := ℝ) k]
  refine le_trans ?_ (lintegral_mono_set (μ := volume) (f := g) hsub)
  rw [lintegral_iUnion (fun _ => measurableSet_Ioc) hdis]
  apply tsum_le_tsum
  intro k
  calc
    g (y + k) = ∫⁻ _z in cell k, g (y + k) ∂volume := by
      rw [setLIntegral_const, Real.volume_Ioc, show y + (k : ℝ) - (y + k - 1) = 1 by ring]
      simp
    _ ≤ ∫⁻ z in cell k, g z ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet (cell k) from measurableSet_Ioc)]
        with z hz
      exact hg hz.2

/-- The closed blocks may overlap at endpoints. Subadditivity keeps the
estimate valid even if the potential charges those endpoints. -/
theorem overshoot_convolution_le (U : Measure ℝ) (μ : Measure (Set.Ioi (0 : ℝ)))
    (C : ℝ≥0∞) (hU : ∀ r : ℝ, U (Set.Icc r (r+1)) ≤ C) (x y : ℝ) :
    (∫⁻ u in Set.Icc (0 : ℝ) x, μ {z | x + y - u < (z : ℝ)} ∂U) ≤
      C * ∫⁻ v in Set.Ioi (y - 1), μ {z | v < (z : ℝ)} ∂volume := by
  let g (v : ℝ) := μ {z | v < (z : ℝ)}
  let B (k : ℕ) := Set.Icc (x - k - 1) (x - k)
  have hg : Antitone g := fun _ _ h => strict_mark_tail_antitone μ Subtype.val h
  have hsub : Set.Icc (0 : ℝ) x ⊆ ⋃ k, B k := by
    intro u hu
    refine Set.mem_iUnion.mpr ⟨⌊x-u⌋₊, ?_⟩
    exact ⟨by linarith [Nat.lt_floor_add_one (x-u)],
      by linarith [Nat.floor_le (sub_nonneg.mpr hu.2)]⟩
  refine (lintegral_mono_set hsub).trans ((lintegral_iUnion_le B _).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tsum_tail_le_integral g hg y) zero_le)
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro k
  have hB : U (B k) ≤ C := by
    simpa only [B, sub_add_cancel] using hU (x - k - 1)
  have h := lintegral_last_unit_block_tail_le_of_mass U μ Subtype.val
    (x - k) (y + k) C hB
  rw [show x - (k : ℝ) + (y + k) = x + y by ring] at h
  exact h

/-- Choose one cutoff for all levels, with the potential constant included. -/
theorem exists_uniform_overshoot_cutoff {ν : Measure (Set.Ioi (0 : ℝ))}
    (aStar C : ℝ) (hderiv : Integrable
      (fun z : Set.Ioi (0 : ℝ) => (z : ℝ) * Real.exp (aStar * z)) ν) :
    ∃ y : ℝ, 1 ≤ y ∧ ENNReal.ofReal C *
      (∫⁻ v in Set.Ioi (y - 1),
        (ν.withDensity (fun z => ENNReal.ofReal (Real.exp (aStar * (z : ℝ)))))
          {z | v < (z : ℝ)} ∂volume) ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
  have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C)
    (tilted_levy_tail_tail_tendsto_zero aStar hderiv) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds
    (show 0 < ENNReal.ofReal (1 / 2 : ℝ) by positivity))).exists
  refine ⟨(n : ℝ) + 1, by simp, ?_⟩
  rw [add_sub_cancel_right]
  exact hn.le

end LISPowerLaw.Proofs.Lemma25

end
