module

public import LISPowerLaw.Proofs.BridgeLaw.ContinuousGridLimit
public import LISPowerLaw.Proofs.BridgeLaw.PathMaximum
public import LISPowerLaw.Proofs.BridgeLaw.ExcursionDensityTail
public import LISPowerLaw.Proofs.BridgeLaw.DistributionTails
public import LISPowerLaw.Proofs.Regularity.BrownianBridge

/-! The maximum of the negative Brownian bridge has the Rayleigh tail law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval NNReal

namespace LISPowerLaw.Proofs.BridgeLaw

open LISPowerLaw

/-- The maximum of the negative bridge has the excursion density law. -/
theorem hasLaw_negBridgeMaximum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) :
    HasLaw (fun ω => pathMaximum (-bridgePath W hcont ω))
      ((volume : Measure ℝ).withDensity fun a =>
        ENNReal.ofReal (Set.indicator (Set.Ici 0)
          (fun a => 4 * a * Real.exp (-2 * a ^ 2)) a)) P := by
  let B : Ω → C(I, ℝ) := fun ω => bridgePath W hcont ω
  let X : Ω → C(I, ℝ) := fun ω => -B ω
  let μ : Measure ℝ := (volume : Measure ℝ).withDensity fun a =>
    ENNReal.ofReal (Set.indicator (Set.Ici 0)
      (fun a => 4 * a * Real.exp (-2 * a ^ 2)) a)
  have hB : AEMeasurable B P :=
    LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath hW hcont
  have hX : AEMeasurable X P := by
    exact continuous_neg.measurable.aemeasurable.comp_aemeasurable hB
  have hmax : AEMeasurable (fun ω => pathMaximum (X ω)) P := by
    exact (LISPowerLaw.Proofs.BridgeLaw.continuous_pathMaximum.measurable).aemeasurable
      |>.comp_aemeasurable hX
  have hμprob : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure ((volume : Measure ℝ).withDensity fun a =>
      ENNReal.ofReal (Set.indicator (Set.Ici 0)
        (fun a => 4 * a * Real.exp (-2 * a ^ 2)) a))
    exact isProbabilityMeasure_excursionDensity
  have hPathEval (ω : Ω) (t : I) :
      bridgePath (fun s ω => -W s ω) (fun ω => (hcont ω).neg) ω t =
        -bridgePath W hcont ω t := by
    simp [bridgePath]
    ring
  have hXeq (ω : Ω) : X ω = -bridgePath W hcont ω := rfl
  have hXEvent (x : ℝ) : {ω | ∃ t : I, x ≤ X ω t} =
      {ω | ∃ t : I, x ≤ -bridgePath W hcont ω t} := by
    ext ω
    change (∃ t : I, x ≤ X ω t) ↔ (∃ t : I, x ≤ -bridgePath W hcont ω t)
    constructor
    · rintro ⟨t, ht⟩
      rw [hXeq ω] at ht
      exact ⟨t, by simpa only [neg_apply] using ht⟩
    · rintro ⟨t, ht⟩
      rw [hXeq ω]
      exact ⟨t, by simpa only [neg_apply] using ht⟩
  have hEvent (x : ℝ) :
      {ω | x ≤ pathMaximum (X ω)} = {ω | ∃ t : I, x ≤ X ω t} := by
    ext ω
    constructor
    · intro hx
      exact ⟨pathMaximumPoint (X ω), hx⟩
    · rintro ⟨t, ht⟩
      exact ht.trans (le_pathMaximum (X ω) t)
  have htail (x : ℝ) : P {ω | x ≤ pathMaximum (X ω)} = μ (Ici x) := by
    by_cases hx : 0 ≤ x
    · rw [hEvent, hXEvent]
      have hbridge := bridge_sup_tail (hW.neg) (fun ω => (hcont ω).neg) hx
      have hbridge' :
          P {ω | ∃ t : I, x ≤ -bridgePath W hcont ω t} =
            ENNReal.ofReal (Real.exp (-2 * x ^ 2)) := by
        convert hbridge using 1
        congr 1
        ext ω
        change (∃ t : I, x ≤ -bridgePath W hcont ω t) ↔
          (∃ t : I, x ≤ bridgePath (fun s ω => -W s ω)
            (fun ω => (hcont ω).neg) ω t)
        constructor
        · rintro ⟨t, ht⟩
          exact ⟨t, by simpa only [hPathEval] using ht⟩
        · rintro ⟨t, ht⟩
          exact ⟨t, by simpa only [hPathEval] using ht⟩
      have hμac : μ ≪ (volume : Measure ℝ) := by
        change ((volume : Measure ℝ).withDensity fun a =>
          ENNReal.ofReal (Set.indicator (Set.Ici 0)
            (fun a => 4 * a * Real.exp (-2 * a ^ 2)) a)) ≪ volume
        exact withDensity_absolutelyContinuous _ _
      have hIoi : (fun y : ℝ => y ∈ Ioi x) =ᵐ[(volume : Measure ℝ)]
          fun y => y ∈ Ici x := by
        filter_upwards [Ioi_ae_eq_Ici (a := x)] with y hy
        exact propext hy
      have hfun := hμac.ae_eq hIoi
      have hset : (Ioi x : Set ℝ) =ᵐ[μ] Ici x := by
        filter_upwards [hfun] with y hy
        exact eq_iff_iff.mp hy
      have hμtail : μ (Ici x) = ENNReal.ofReal (Real.exp (-2 * x ^ 2)) := by
        calc
          μ (Ici x) = μ (Ioi x) := (measure_congr hset).symm
          _ = ENNReal.ofReal (Real.exp (-2 * x ^ 2)) := excursionDensityMeasure_tail hx
      rw [hbridge']
      exact hμtail.symm
    · have hx' : x ≤ 0 := le_of_not_ge hx
      have hzero : μ (Ici (0 : ℝ)) = 1 := by
        have hμac : μ ≪ (volume : Measure ℝ) := by
          change ((volume : Measure ℝ).withDensity fun a =>
            ENNReal.ofReal (Set.indicator (Set.Ici 0)
              (fun a => 4 * a * Real.exp (-2 * a ^ 2)) a)) ≪ volume
          exact withDensity_absolutelyContinuous _ _
        have hIoi : (fun y : ℝ => y ∈ Ioi (0 : ℝ)) =ᵐ[(volume : Measure ℝ)]
            fun y => y ∈ Ici (0 : ℝ) := by
          filter_upwards [Ioi_ae_eq_Ici (a := (0 : ℝ))] with y hy
          exact propext hy
        have hfun := hμac.ae_eq hIoi
        have hset : (Ioi (0 : ℝ) : Set ℝ) =ᵐ[μ] Ici 0 := by
          filter_upwards [hfun] with y hy
          exact eq_iff_iff.mp hy
        calc
          μ (Ici 0) = μ (Ioi 0) := (measure_congr hset).symm
          _ = 1 := by
            rw [excursionDensityMeasure_tail (x := 0) (by norm_num)]
            norm_num
      have hμ : μ (Ici x) = 1 := by
        apply le_antisymm
        · calc
            μ (Ici x) ≤ μ Set.univ := measure_mono (subset_univ _)
            _ = 1 := hμprob.measure_univ
        · rw [← hzero]
          exact measure_mono (Ici_subset_Ici.mpr hx')
      have hmax0 : ∀ ω, 0 ≤ pathMaximum (X ω) := by
        intro ω
        have hval : X ω 1 = 0 := by simp [X, B, bridgePath]
        rw [← hval]
        exact le_pathMaximum (X ω) 1
      have hprob : P {ω | x ≤ pathMaximum (X ω)} = 1 := by
        have hset : {ω | x ≤ pathMaximum (X ω)} = Set.univ := by
          ext ω
          change (x ≤ pathMaximum (X ω)) ↔ True
          simp only [iff_true]
          exact hx'.trans (hmax0 ω)
        rw [hset, measure_univ]
      rw [hprob, hμ]
  have hXmax : AEMeasurable (fun ω => pathMaximum (X ω)) P := hmax
  have hlaw := @hasLaw_of_Ici_measure_eq Ω _ P ‹IsProbabilityMeasure P›
    (fun ω => pathMaximum (X ω)) μ hμprob hXmax htail
  change HasLaw (fun ω => pathMaximum (-bridgePath W hcont ω)) μ P at hlaw
  exact hlaw
end LISPowerLaw.Proofs.BridgeLaw

end
