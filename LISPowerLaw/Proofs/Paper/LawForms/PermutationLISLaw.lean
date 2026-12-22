module

public import LISPowerLaw.Frozen.T137_perm_law_eq
public import LISPowerLaw.Proofs.ChildLaw.T175MeasurableLIS

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.LawForms

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem permLIS_law_eq
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (M : Ω → ProbabilityMeasure (I × I))
    (Z : ℕ → Ω → I × I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hM_meas : Measurable[_, borel _] M)
    (hM : ∀ᵐ ω ∂P, (M ω : Measure (I × I)) = sepPermuton (e ω) (s ω))
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ : IsCondIIDSample P M Z)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (e' : Ω' → C(I, ℝ)) (s' : Ω' → ℕ → Sign) (M' : Ω' → ProbabilityMeasure (I × I))
    (Z' : ℕ → Ω' → I × I)
    (he'_meas : ∀ t : I, Measurable fun ω => e' ω t) (he' : IsBrownianExcursion e' P')
    (hs' : HasLaw s' (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P')
    (hes' : IndepFun (fun ω t => e' ω t) s' P')
    (hM'_meas : Measurable[_, borel _] M')
    (hM' : ∀ᵐ ω ∂P', (M' ω : Measure (I × I)) = sepPermuton (e' ω) (s' ω))
    (hZ'_meas : ∀ i, Measurable (Z' i)) (hZ' : IsCondIIDSample P' M' Z')
    (n : ℕ) :
    IdentDistrib (fun ω => permLIS (inducedPerm fun i : Fin n => Z i ω))
      (fun ω => permLIS (inducedPerm fun i : Fin n => Z' i ω)) P P' := by
  let X : Ω → ℕ := fun ω => permLIS (inducedPerm fun i : Fin n => Z i ω)
  let Y : Ω' → ℕ := fun ω => permLIS (inducedPerm fun i : Fin n => Z' i ω)
  have hX : Measurable X := by
    exact (LISPowerLaw.Proofs.ChildLaw.measurable_permLIS_inducedPerm n).comp
      (measurable_pi_iff.mpr fun i => hZ_meas i)
  have hY : Measurable Y := by
    exact (LISPowerLaw.Proofs.ChildLaw.measurable_permLIS_inducedPerm n).comp
      (measurable_pi_iff.mpr fun i => hZ'_meas i)
  have hXY : IdentDistrib X Y P P' := by
    refine ⟨hX.aemeasurable, hY.aemeasurable, ?_⟩
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply_of_aemeasurable hX.aemeasurable hA,
      Measure.map_apply_of_aemeasurable hY.aemeasurable hA]
    exact LISPowerLaw.Gates.W3.perm_law_eq p hp0 hp1 P e s M Z he_meas he hs hes
      hM_meas hM hZ_meas hZ P' e' s' M' Z' he'_meas he' hs' hes' hM'_meas hM' hZ'_meas hZ' n
      {π | permLIS π ∈ A}
  simpa only [X, Y] using hXY

end LISPowerLaw.Proofs.Paper.LawForms

end
