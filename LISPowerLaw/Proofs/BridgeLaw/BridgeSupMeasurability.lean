module

public import LISPowerLaw.Frozen.D08_bridgePath
public import LISPowerLaw.Proofs.BridgeLaw.PathMaximum
public import LISPowerLaw.Proofs.Regularity.BrownianBridge

/-! Measurability of Brownian-bridge maximum events from coordinatewise Brownian measurability. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal unitInterval

namespace LISPowerLaw.Proofs.BridgeLaw

open LISPowerLaw

/-- The event that a Brownian bridge reaches a fixed level is null measurable. -/
theorem nullMeasurableSet_bridgeSup {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) (x : ℝ) :
    NullMeasurableSet {ω | ∃ t : I, x ≤ bridgePath W hcont ω t} P := by
  let M : Ω → ℝ := fun ω => pathMaximum (bridgePath W hcont ω)
  have hB : AEMeasurable (fun ω => bridgePath W hcont ω) P :=
    LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath hW hcont
  have hM : AEMeasurable M P := by
    exact continuous_pathMaximum.measurable.aemeasurable.comp_aemeasurable hB
  have hset : {ω | ∃ t : I, x ≤ bridgePath W hcont ω t} = M ⁻¹' Ici x := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, M]
    constructor
    · rintro ⟨t, hxt⟩
      exact hxt.trans (le_pathMaximum (bridgePath W hcont ω) t)
    · intro hxm
      exact ⟨pathMaximumPoint (bridgePath W hcont ω), hxm⟩
  rw [hset]
  exact hM.nullMeasurableSet_preimage measurableSet_Ici

/-- The bridge-sup event has the same measure as the threshold event for the path maximum. -/
theorem measure_bridgeSup_eq_measure_pathMaximum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous fun t => W t ω) (x : ℝ) :
    P {ω | ∃ t : I, x ≤ bridgePath W hcont ω t} =
      P {ω | x ≤ pathMaximum (bridgePath W hcont ω)} := by
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, hxt⟩
    exact hxt.trans (le_pathMaximum (bridgePath W hcont ω) t)
  · intro hxm
    exact ⟨pathMaximumPoint (bridgePath W hcont ω), hxm⟩
/-- A bridge reaches level zero almost surely because it starts at zero almost surely. -/
theorem measure_bridgeSup_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) :
    P {ω | ∃ t : I, (0 : ℝ) ≤ bridgePath W hcont ω t} = 1 := by
  let E : Set Ω := {ω | ∃ t : I, (0 : ℝ) ≤ bridgePath W hcont ω t}
  have hE : NullMeasurableSet E P := by
    exact nullMeasurableSet_bridgeSup hW hcont 0
  have hae : ∀ᵐ ω ∂P, ω ∈ E := by
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω hzero
    refine ⟨0, ?_⟩
    simp [bridgePath, hzero]
  have hcompl : P Eᶜ = 0 := by
    change P {ω | ω ∉ E} = 0
    exact ae_iff.mp hae
  change P E = 1
  calc
    P E = P E + P Eᶜ := by rw [hcompl]; simp
    _ = P Set.univ := measure_add_measure_compl₀ hE
    _ = 1 := measure_univ

/-- The zero-threshold instance of the Brownian bridge maximum tail formula. -/
theorem bridge_sup_tail_at_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω) :
    P {ω | ∃ t : I, (0 : ℝ) ≤ bridgePath W hcont ω t} =
      ENNReal.ofReal (Real.exp (-2 * (0 : ℝ) ^ 2)) := by
  rw [measure_bridgeSup_zero hW hcont]
  norm_num

end LISPowerLaw.Proofs.BridgeLaw

end
