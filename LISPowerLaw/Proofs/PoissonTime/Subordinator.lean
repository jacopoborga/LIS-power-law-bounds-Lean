module

public import LISPowerLaw.Proofs.PoissonTime.Continuity
public import LISPowerLaw.Proofs.PoissonTime.Stationarity

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonTime

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem isSubordinatorLM_of_isLaplacePRM {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    {N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ))}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod ν))
    (hNm : AEMeasurable N P)
    (hν : Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ))) ν) :
    (∀ᵐ ω ∂P, ∀ u : ℝ≥0,
      ∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ u}, ENNReal.ofReal (z.2 : ℝ) ∂N ω ≠ ⊤) ∧
    IsSubordinatorLM (fun u ω =>
      (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ u}, ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal) P ν := by
  constructor
  · exact IsLaplacePRM.ae_all_time_slab_size_ne_top hN hν
  · refine ⟨hN.1, ?_⟩
    refine ⟨IsLaplacePRM.ae_pathRegular_time_slab_size hN hNm hν, ?_⟩
    refine ⟨?_, ?_⟩
    · intro s t
      exact IsLaplacePRM.hasLaw_time_slab_increment hN hNm hν s t
    · refine ⟨?_, ?_⟩
      · intro n s t hst hdisj
        exact IsLaplacePRM.iIndepFun_time_slab_increments hN hNm hν n s t hst hdisj
      · intro t q hq
        exact IsLaplacePRM.laplace_time_slab hN hNm hν t q hq

set_option linter.style.haveILetI false in
theorem exists_isSubordinatorLM {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    (hν : Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ))) ν) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (X : ℝ≥0 → Ω' → ℝ),
      (∀ t, Measurable (X t)) ∧ IsSubordinatorLM X P' ν := by
  obtain ⟨Ω', mΩ, P', N, hN, hNm⟩ :=
    LISPowerLaw.Proofs.PoissonRM.exists_isLaplacePRM (lebesgueNNRealM.prod ν)
  letI : MeasurableSpace Ω' := mΩ
  let X : ℝ≥0 → Ω' → ℝ := fun u ω =>
    (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ u},
      ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal
  have hXm : ∀ u, Measurable (X u) := by
    intro u
    let S : Set (ℝ≥0 × Set.Ioi (0 : ℝ)) := {z | z.1 ≤ u}
    let f : ℝ≥0 × Set.Ioi (0 : ℝ) → ℝ≥0∞ :=
      S.indicator (fun z => ENNReal.ofReal (z.2 : ℝ))
    have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_const
    have hf : Measurable f :=
      (ENNReal.measurable_ofReal.comp measurable_snd.subtypeVal).indicator hS
    have hL : Measurable (fun ω : Ω' => ∫⁻ z, f z ∂N ω) :=
      (Measure.measurable_lintegral hf).comp hNm
    have hEq : (fun ω : Ω' => ∫⁻ z in S, ENNReal.ofReal (z.2 : ℝ) ∂N ω) =
        fun ω => ∫⁻ z, f z ∂N ω := by
      funext ω
      exact (MeasureTheory.lintegral_indicator hS _).symm
    have hL' : Measurable (fun ω : Ω' => ∫⁻ z in S,
        ENNReal.ofReal (z.2 : ℝ) ∂N ω) := by
      rw [hEq]
      exact hL
    exact ENNReal.measurable_toReal.comp (by simpa only [X] using hL')
  have hsub := isSubordinatorLM_of_isLaplacePRM hN hNm.aemeasurable hν
  exact ⟨Ω', mΩ, P', X, hXm, hsub.2⟩


end LISPowerLaw.Proofs.PoissonTime

end
