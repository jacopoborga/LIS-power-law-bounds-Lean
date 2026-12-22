module

public import LISPowerLaw.Proofs.Lemma25.CompensationBound
public import LISPowerLaw.Proofs.Subordinator.JumpMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.Lemma25

/-- Every positive nonnegative time admits an increasing countable approach
from strictly below, with cofinality in the interval. -/
theorem exists_strictPast_approximating_sequence (s : ℝ≥0) (hs : 0 < s) :
    ∃ t : ℕ → ℝ≥0, StrictMono t ∧ (∀ n, 0 < t n ∧ t n < s) ∧
      Tendsto t atTop (𝓝[<] s) ∧
      ∀ u, u < s → ∃ n, u ≤ t n := by
  obtain ⟨t, htstrict, htin, htend⟩ :=
    exists_seq_strictMono_tendsto' (α := ℝ≥0) (y := 0) hs
  have htwithin : Tendsto t atTop (𝓝[<] s) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨htend, Filter.Eventually.of_forall fun n => (htin n).2⟩
  refine ⟨t, htstrict, fun n => ?_, htwithin, ?_⟩
  · exact ⟨(htin n).1, (htin n).2⟩
  · intro u hus
    have hconv := tendsto_nhds_of_tendsto_nhdsWithin htwithin
    obtain ⟨n, hn⟩ := ((tendsto_order.1 hconv).1 u hus).exists
    exact ⟨n, hn.le⟩

/-- The cumulative integral of a nonnegative mark measure has left limit equal
to its strict-past mass. The sequence assumptions expose the countable
approximation needed by monotone convergence. -/
theorem leftLim_cumulative_integral_eq_strictPast
    {E : Type*} [MeasurableSpace E]
    (μ : Measure (ℝ≥0 × E)) (f : ℝ≥0 × E → ℝ≥0∞)
    (hf : Measurable f) (x : ℝ≥0 → ℝ) (hx : Monotone x)
    (hxnonneg : ∀ t, 0 ≤ x t) (s : ℝ≥0)
    (t : ℕ → ℝ≥0) (htmono : Monotone t)
    (htlt : ∀ n, t n < s)
    (htcofinal : ∀ u, u < s → ∃ n, u ≤ t n)
    (htend : Tendsto t atTop (𝓝[<] s))
    (hcum : ∀ n, ENNReal.ofReal (x (t n)) =
      ∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ t n}, f z ∂μ)
    (hfinite : (∫⁻ z in {z : ℝ≥0 × E | z.1 < s}, f z ∂μ) ≠ ⊤) :
    Function.leftLim x s =
      (∫⁻ z in {z : ℝ≥0 × E | z.1 < s}, f z ∂μ).toReal := by
  let g : ℕ → (ℝ≥0 × E → ℝ≥0∞) := fun n =>
    {z : ℝ≥0 × E | z.1 ≤ t n}.indicator f
  have hsets (n : ℕ) : MeasurableSet {z : ℝ≥0 × E | z.1 ≤ t n} :=
    measurableSet_le measurable_fst measurable_const
  have hgmeas : ∀ n, Measurable (g n) := by
    intro n
    exact hf.indicator (hsets n)
  have hgmono : Monotone g := by
    intro n m hnm z
    by_cases hz : z.1 ≤ t n
    · have hzm : z.1 ≤ t m := hz.trans (htmono hnm)
      simp [g, hz, hzm]
    · simp [g, hz]
  have hpoint : ∀ z, (⨆ n, g n z) =
      {z : ℝ≥0 × E | z.1 < s}.indicator f z := by
    intro z
    by_cases hz : z.1 < s
    · obtain ⟨n, hn⟩ := htcofinal z.1 hz
      have hupper : ∀ m, g m z ≤ f z := by
        intro m
        by_cases hm : z.1 ≤ t m
        · simp [g, hm]
        · simp [g, hm]
      have hlower : f z ≤ ⨆ m, g m z := by
        exact le_iSup_of_le n (by simp [g, hn])
      have hsup : (⨆ m, g m z) = f z := by
        exact le_antisymm (iSup_le hupper) hlower
      simp [hz, hsup]
    · have hsz : s ≤ z.1 := le_of_not_gt hz
      have hfalse : ∀ n, ¬ z.1 ≤ t n := by
        intro n hzn
        have : s < s := lt_of_le_of_lt hsz (lt_of_le_of_lt hzn (htlt n))
        exact (lt_irrefl s) this
      simp [g, hfalse, hz]
  have hstrict : ∫⁻ z in {z : ℝ≥0 × E | z.1 < s}, f z ∂μ =
      ⨆ n, ∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ t n}, f z ∂μ := by
    calc
      _ = ∫⁻ z, {z : ℝ≥0 × E | z.1 < s}.indicator f z ∂μ := by
        rw [← lintegral_indicator (measurableSet_lt measurable_fst measurable_const)]
      _ = ∫⁻ z, ⨆ n, g n z ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [] with z
        exact (hpoint z).symm
      _ = ⨆ n, ∫⁻ z, g n z ∂μ := lintegral_iSup hgmeas hgmono
      _ = ⨆ n, ∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ t n}, f z ∂μ := by
        congr 1
        funext n
        dsimp [g]
        rw [lintegral_indicator (hsets n)]
  have hI_mono : Monotone (fun n =>
      ∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ t n}, f z ∂μ) := by
    intro n m hnm
    apply lintegral_mono_set
    intro z hz
    exact hz.trans (htmono hnm)
  have hI_tend : Tendsto
      (fun n => ∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ t n}, f z ∂μ)
      atTop (𝓝 (∫⁻ z in {z : ℝ≥0 × E | z.1 < s}, f z ∂μ)) := by
    simpa [hstrict] using tendsto_atTop_iSup hI_mono
  have hIreal_tend : Tendsto
      (fun n => (∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ t n}, f z ∂μ).toReal)
      atTop (𝓝 (∫⁻ z in {z : ℝ≥0 × E | z.1 < s}, f z ∂μ).toReal) := by
    exact (ENNReal.continuousAt_toReal hfinite).tendsto.comp hI_tend
  have hleft_tend : Tendsto (fun n => x (t n)) atTop
      (𝓝 (Function.leftLim x s)) :=
    (hx.tendsto_leftLim s).comp htend
  have hterms (n : ℕ) : x (t n) =
      (∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ t n}, f z ∂μ).toReal := by
    have h := congrArg ENNReal.toReal (hcum n)
    simpa [ENNReal.toReal_ofReal (hxnonneg (t n))] using h
  have hleft' : Tendsto
      (fun n => (∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ t n}, f z ∂μ).toReal)
      atTop (𝓝 (Function.leftLim x s)) := by
    convert hleft_tend using 1
    funext n
    exact (hterms n).symm
  exact tendsto_nhds_unique hleft' hIreal_tend

/-- Almost surely, the strict-past jump mass of a subordinator equals the
left limit of its path. -/
theorem ae_subordinator_strictPast_jump_mass_eq_leftLim
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    [SigmaFinite ν] (hη : IsSubordinatorLM η P ν) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s →
      ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 < s},
        ENNReal.ofReal (z.2 : ℝ)
          ∂LISPowerLaw.Proofs.Subordinator.pathJumpMeasure (fun t => η t ω) =
        ENNReal.ofReal (Function.leftLim (fun t => η t ω) s) := by
  have hjumps := LISPowerLaw.Proofs.Subordinator.ae_eq_jumpSum (X := η) (ν := ν) hη
  filter_upwards [hη.2.1, hjumps] with ω hpath hsum
  intro s hs
  obtain ⟨t, htmono, htrange, htend, htcofinal⟩ :=
    exists_strictPast_approximating_sequence s hs
  have hmono : Monotone (fun r : ℝ≥0 => η r ω) := hpath.2.1
  have hnonneg : ∀ r : ℝ≥0, 0 ≤ η r ω := by
    intro r
    rw [← hpath.1]
    exact hmono bot_le
  have hcum : ∀ n, ENNReal.ofReal (η (t n) ω) =
      ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ t n},
        ENNReal.ofReal (z.2 : ℝ)
          ∂LISPowerLaw.Proofs.Subordinator.pathJumpMeasure (fun r => η r ω) := by
    intro n
    exact hsum (t n)
  have hstrictFinite :
      (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 < s},
        ENNReal.ofReal (z.2 : ℝ)
          ∂LISPowerLaw.Proofs.Subordinator.pathJumpMeasure (fun r => η r ω)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (η s ω))
      ENNReal.ofReal_ne_top ?_
    calc
      _ ≤ ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ s},
          ENNReal.ofReal (z.2 : ℝ)
          ∂LISPowerLaw.Proofs.Subordinator.pathJumpMeasure (fun r => η r ω) := by
        apply lintegral_mono_set
        intro z hz
        exact hz.le
      _ = ENNReal.ofReal (η s ω) := (hsum s).symm
  have hleft := leftLim_cumulative_integral_eq_strictPast
    (μ := LISPowerLaw.Proofs.Subordinator.pathJumpMeasure (fun r => η r ω))
    (f := fun z : ℝ≥0 × Set.Ioi (0 : ℝ) => ENNReal.ofReal (z.2 : ℝ))
    (by fun_prop) (fun r => η r ω) hmono hnonneg s t htmono.monotone
    (fun n => (htrange n).2) htcofinal htend hcum hstrictFinite
  rw [hleft, ENNReal.ofReal_toReal hstrictFinite]
end LISPowerLaw.Proofs.Lemma25

end
