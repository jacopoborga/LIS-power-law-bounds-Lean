module

public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.TwoSidedFiniteGrid

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp

/-- The positive-gap cutoffs `1 / (n + 1)` increase to the full nonnegative integral whenever
the gap is positive almost everywhere. This is the monotone-convergence step that removes the
localization from the inverse-square-root weight. -/
theorem lintegral_posGap_cutoff_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (gap : Ω → ℝ) (hgap : Measurable gap)
    (F : Ω → ℝ≥0∞) (hF : Measurable F)
    (hpos : ∀ᵐ ω ∂μ, 0 < gap ω) :
    Tendsto (fun n : ℕ => ∫⁻ ω,
      (if (n + 1 : ℝ)⁻¹ < gap ω then F ω else 0) ∂μ)
      atTop (nhds (∫⁻ ω, F ω ∂μ)) := by
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    if (n + 1 : ℝ)⁻¹ < gap ω then F ω else 0
  have hf : ∀ n, AEMeasurable (f n) μ := by
    intro n
    apply (Measurable.ite (measurableSet_lt measurable_const hgap) hF
      measurable_const).aemeasurable
  have hmono : ∀ᵐ ω ∂μ, Monotone fun n => f n ω := by
    filter_upwards [] with ω
    intro n m hnm
    dsimp [f]
    have hden : (m + 1 : ℝ)⁻¹ ≤ (n + 1 : ℝ)⁻¹ := by
      exact (inv_le_inv₀ (by positivity) (by positivity)).2
        (by exact_mod_cast Nat.add_le_add_right hnm 1)
    by_cases hn : (n + 1 : ℝ)⁻¹ < gap ω
    · have hm : (m + 1 : ℝ)⁻¹ < gap ω := lt_of_le_of_lt hden hn
      simp [hn, hm]
    · by_cases hm : (m + 1 : ℝ)⁻¹ < gap ω
      · simp [hn, hm]
      · simp [hn, hm]
  have hden_tendsto : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹) atTop (nhds 0) := by
    have hshift : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp hshift)
  have hpoint : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (nhds (F ω)) := by
    filter_upwards [hpos] with ω hω
    have hevent : ∀ᶠ n : ℕ in atTop, (n + 1 : ℝ)⁻¹ < gap ω :=
      hden_tendsto.eventually (Iio_mem_nhds hω)
    have heq : (fun n : ℕ => f n ω) =ᶠ[atTop] fun _ => F ω := by
      filter_upwards [hevent] with n hn
      simp [f, hn]
    exact tendsto_const_nhds.congr' heq.symm
  simpa [f] using lintegral_tendsto_of_tendsto_of_monotone hf hmono hpoint
/-- Remove a positive-gap cutoff from a test supported on a measurable event. The gap only needs
to be positive almost everywhere on that event; outside it, both the cutoff and limiting tests
are zero. -/
theorem lintegral_event_posGap_cutoff_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Set Ω) [DecidablePred (fun ω : Ω => ω ∈ E)] (hE : MeasurableSet E)
    (gap : Ω → ℝ) (hgap : Measurable gap)
    (F : Ω → ℝ≥0∞) (hF : Measurable F)
    (hpos : ∀ᵐ ω ∂μ, ω ∈ E → 0 < gap ω) :
    Tendsto (fun n : ℕ => ∫⁻ ω,
      (if ω ∈ E ∧ (n + 1 : ℝ)⁻¹ < gap ω then F ω else 0) ∂μ)
      atTop (nhds (∫⁻ ω, (if ω ∈ E then F ω else 0) ∂μ)) := by
  classical
  let gap' : Ω → ℝ := fun ω => if ω ∈ E then gap ω else 1
  let F' : Ω → ℝ≥0∞ := fun ω => if ω ∈ E then F ω else 0
  have hgap' : Measurable gap' := by
    change Measurable (fun ω => if ω ∈ E then gap ω else 1)
    exact Measurable.ite hE hgap measurable_const
  have hF' : Measurable F' := by
    change Measurable (fun ω => if ω ∈ E then F ω else 0)
    exact Measurable.ite hE hF measurable_const
  have hpos' : ∀ᵐ ω ∂μ, 0 < gap' ω := by
    filter_upwards [hpos] with ω hω
    by_cases hωE : ω ∈ E
    · simp [gap', hωE]
      exact hω hωE
    · simp [gap', hωE]
  have hlim := lintegral_posGap_cutoff_tendsto μ gap' hgap' F' hF' hpos'
  apply hlim.congr'
  filter_upwards [] with n
  apply lintegral_congr
  intro ω
  by_cases hωE : ω ∈ E <;> simp [gap', F', hωE]

end LISPowerLaw.Proofs.BridgeDecomp

end
