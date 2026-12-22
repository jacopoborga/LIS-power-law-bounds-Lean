module

public import LISPowerLaw.Proofs.BridgeLaw.BridgeEndpointIndependence
public import LISPowerLaw.Proofs.BridgeLaw.PathMaximum

/-! The bridge-terminal decomposition transfers Brownian maximum events to a product law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal unitInterval

namespace LISPowerLaw.Proofs.BridgeLaw

open LISPowerLaw

/-- The Brownian path restricted to the unit interval, as a continuous map. -/
noncomputable def brownianUnitPath {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ ω, Continuous fun t => W t ω) (ω : Ω) : C(I, ℝ) :=
  ⟨fun t => W (t : ℝ).toNNReal ω,
    (hcont ω).comp (continuous_real_toNNReal.comp continuous_subtypeVal)⟩

/-- The unit-interval Brownian path is the bridge plus its linear terminal drift. -/
theorem brownianUnitPath_eq_bridge_add_terminal {Ω : Type*}
    {W : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous fun t => W t ω) (ω : Ω) :
    brownianUnitPath W hcont ω =
      bridgePath W hcont ω + W 1 ω • (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)) := by
  ext t
  simp [brownianUnitPath, bridgePath]
  ring

/-- Joint Brownian maximum and terminal-value probabilities are computed under the
independent bridge-terminal product law. -/
theorem measure_brownian_max_terminal_eq_product {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω)
    (x y : ℝ) :
    P {ω | x ≤ pathMaximum (brownianUnitPath W hcont ω) ∧ W 1 ω ≤ y} =
      ((P.map (fun ω => bridgePath W hcont ω)).prod (gaussianReal 0 1))
        {p | x ≤ pathMaximum (p.1 + p.2 •
          (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ))) ∧ p.2 ≤ y} := by
  let S : Set (C(I, ℝ) × ℝ) :=
    {p | x ≤ pathMaximum (p.1 + p.2 •
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ))) ∧ p.2 ≤ y}
  have hS : MeasurableSet S := by
    have hA : MeasurableSet {p : C(I, ℝ) × ℝ | x ≤ pathMaximum
        (p.1 + p.2 • (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)))} :=
      measurableSet_Ici.preimage continuous_pathMaximum_add_linear_joint.measurable
    have hB : MeasurableSet {p : C(I, ℝ) × ℝ | p.2 ≤ y} :=
      measurableSet_Iic.preimage continuous_snd.measurable
    change MeasurableSet
      ({p : C(I, ℝ) × ℝ | x ≤ pathMaximum
        (p.1 + p.2 • (⟨Subtype.val, continuous_subtypeVal⟩ : C(I, ℝ)))} ∩
       {p : C(I, ℝ) × ℝ | p.2 ≤ y})
    exact hA.inter hB
  have hpair := hasLaw_bridgePath_terminal_pair hW hcont
  have hmeasure := hpair.measure_eq hS
  have heq : (fun ω => (bridgePath W hcont ω, W 1 ω)) ⁻¹' S =
      {ω | x ≤ pathMaximum (brownianUnitPath W hcont ω) ∧ W 1 ω ≤ y} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]
    rw [← brownianUnitPath_eq_bridge_add_terminal hcont ω]
  rw [← heq]
  exact hmeasure
end LISPowerLaw.Proofs.BridgeLaw

end
