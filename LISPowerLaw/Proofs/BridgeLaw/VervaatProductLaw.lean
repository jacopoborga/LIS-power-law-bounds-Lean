module

public import LISPowerLaw.Proofs.BridgeLaw.VervaatUniform
public import LISPowerLaw.Proofs.Brownian.FirstArgminMeasurable

/-! Fiberwise uniform-time evaluation of Vervaat paths under a path law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace LISPowerLaw.Proofs.BridgeLaw

open LISPowerLaw

noncomputable def productVervaatEval (p : C(I, ℝ) × I) : ℝ := vervaat p.1 p.2

noncomputable def productMinCenteredEval (p : C(I, ℝ) × I) : ℝ :=
  p.1 p.2 - p.1 (firstArgmin p.1)

theorem measurable_productVervaatEval : Measurable productVervaatEval := by
  let τ : C(I, ℝ) → I := firstArgmin
  let arg : C(I, ℝ) × I → I := fun p =>
    Set.projIcc 0 1 zero_le_one (Int.fract ((τ p.1 : ℝ) + (p.2 : ℝ)))
  have hτ : Measurable τ := LISPowerLaw.Brownian.measurable_firstArgmin
  have harg : Measurable arg := by
    dsimp [arg]
    exact continuous_projIcc.measurable.comp (measurable_fract.comp
      ((measurable_subtypeVal.comp (hτ.comp measurable_fst)).add
        (measurable_subtypeVal.comp measurable_snd)))
  have heval : Measurable (fun p : C(I, ℝ) × I => p.1 (arg p)) :=
    continuous_eval.measurable.comp (measurable_fst.prodMk harg)
  have hmin : Measurable (fun p : C(I, ℝ) × I => p.1 (τ p.1)) :=
    continuous_eval.measurable.comp (measurable_fst.prodMk (hτ.comp measurable_fst))
  change Measurable (fun p : C(I, ℝ) × I =>
    p.1 (Set.projIcc 0 1 zero_le_one
      (Int.fract ((firstArgmin p.1 : ℝ) + (p.2 : ℝ)))) - p.1 (firstArgmin p.1))
  exact heval.sub hmin

theorem measurable_productMinCenteredEval : Measurable productMinCenteredEval := by
  have hτ : Measurable (firstArgmin : C(I, ℝ) → I) :=
    LISPowerLaw.Brownian.measurable_firstArgmin
  have heval : Measurable (fun p : C(I, ℝ) × I => p.1 p.2) :=
    continuous_eval.measurable.comp (measurable_fst.prodMk measurable_snd)
  have hmin : Measurable (fun p : C(I, ℝ) × I => p.1 (firstArgmin p.1)) :=
    continuous_eval.measurable.comp (measurable_fst.prodMk (hτ.comp measurable_fst))
  change Measurable (fun p : C(I, ℝ) × I =>
    p.1 p.2 - p.1 (firstArgmin p.1))
  exact heval.sub hmin

/-- For a path law supported on loops, the Vervaat uniform-evaluation law is the law of a
uniform bridge value recentered at the path minimum. -/
theorem map_productVervaatEval_eq_minCentered
    {μ : Measure C(I, ℝ)} [IsFiniteMeasure μ]
    (hloop : ∀ᵐ f ∂μ, f 0 = f 1) :
    (μ.prod (volume : Measure I)).map productVervaatEval =
      (μ.prod (volume : Measure I)).map productMinCenteredEval := by
  apply Measure.ext
  intro s hs
  have hF : Measurable productVervaatEval := measurable_productVervaatEval
  have hG : Measurable productMinCenteredEval := measurable_productMinCenteredEval
  rw [Measure.map_apply hF hs, Measure.map_apply hG hs]
  rw [Measure.prod_apply (hs.preimage hF), Measure.prod_apply (hs.preimage hG)]
  have hfiber (f : C(I, ℝ)) (hf : f 0 = f 1) :
      volume ((fun u : I => vervaat f u) ⁻¹' s) =
        volume ((fun u : I => f u - f (firstArgmin f)) ⁻¹' s) := by
    have hLaw := map_vervaat_uniform_eq_sub_firstArgmin f hf
    have hV : Measurable (fun u : I => vervaat f u) :=
      (LISPowerLaw.Brownian.continuous_vervaat f hf).measurable
    have hM : Measurable (fun u : I => f u - f (firstArgmin f)) := by
      exact f.continuous.measurable.sub measurable_const
    have heq := congrArg (fun ν : Measure ℝ => ν s) hLaw
    rw [Measure.map_apply hV hs, Measure.map_apply hM hs] at heq
    exact heq
  apply lintegral_congr_ae
  filter_upwards [hloop] with f hf
  have hsectionF :
      (fun u : I => (f, u)) ⁻¹' (productVervaatEval ⁻¹' s) =
        (fun u : I => vervaat f u) ⁻¹' s := by
    ext u
    rfl
  have hsectionG :
      (fun u : I => (f, u)) ⁻¹' (productMinCenteredEval ⁻¹' s) =
        (fun u : I => f u - f (firstArgmin f)) ⁻¹' s := by
    ext u
    rfl
  rw [hsectionF, hsectionG]
  exact hfiber f hf
end LISPowerLaw.Proofs.BridgeLaw

end
