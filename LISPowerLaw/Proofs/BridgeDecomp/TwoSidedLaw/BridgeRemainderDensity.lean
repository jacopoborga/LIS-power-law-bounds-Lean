module

public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.BridgeRemainder

/-! The preterminal bridge density with its independent normalized bridge remainder. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.BridgeDecomp
/-- The unit-normalized remainder map associated with a deterministic split of a bridge path. -/
noncomputable def normalizedBridgeRemainder (s : I) (hs1 : (s : ℝ) < 1)
    (f : C(I, ℝ)) : C(I, ℝ) := by
  let φ : C(I, I) := by
    have htime : Continuous (fun t : I => (s : ℝ) +
        (1 - (s : ℝ)) * (t : ℝ)) :=
      continuous_const.add (continuous_const.mul continuous_subtypeVal)
    refine ⟨fun t => ⟨(s : ℝ) + (1 - (s : ℝ)) * (t : ℝ), ?_⟩,
      htime.subtype_mk (fun t => ?_)⟩
    · constructor <;> nlinarith [s.2.1, s.2.2, t.2.1, t.2.2, hs1]
    · constructor <;> nlinarith [s.2.1, s.2.2, t.2.1, t.2.2, hs1]
  let θ : C(I, ℝ) := ⟨fun t => 1 - (t : ℝ), continuous_const.sub continuous_subtypeVal⟩
  exact ContinuousMap.const I (Real.sqrt (1 - (s : ℝ))⁻¹) *
    (f.comp φ - ContinuousMap.const I (f s) * θ)

/-- Add the linear interpolation to a fixed endpoint to a standard bridge path. -/
noncomputable def endpointShiftedBridgePath (f : C(I, ℝ)) (a : ℝ) : C(I, ℝ) :=
  f + a • (⟨fun t : I => (t : ℝ), continuous_subtypeVal⟩ : C(I, ℝ))

/-- The normalized remainder after splitting a bridge with endpoint `a`; first subtract its
deterministic endpoint interpolation to recover a standard bridge. -/
noncomputable def endpointShiftedBridgeRemainder (s : I) (hs1 : (s : ℝ) < 1)
    (a : ℝ) (f : C(I, ℝ)) : C(I, ℝ) :=
  normalizedBridgeRemainder s hs1 (f - a •
    (⟨fun t : I => (t : ℝ), continuous_subtypeVal⟩ : C(I, ℝ)))

/-- Removing the endpoint interpolation from an endpoint-shifted bridge leaves exactly the
standard normalized bridge remainder. -/
theorem endpointShiftedBridgeRemainder_eq_standard (s : I) (hs1 : (s : ℝ) < 1)
    (a : ℝ) (f : C(I, ℝ)) :
    endpointShiftedBridgeRemainder s hs1 a (endpointShiftedBridgePath f a) =
      normalizedBridgeRemainder s hs1 f := by
  simp [endpointShiftedBridgeRemainder, endpointShiftedBridgePath]

/-- A bridge from zero to a fixed endpoint still has an independent normalized bridge remainder
after any deterministic split. -/
theorem indepFun_endpointShiftedBridgePath_split
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) (s : I) (hs1 : (s : ℝ) < 1) (a : ℝ) :
    IndepFun
      (fun ω => (endpointShiftedBridgePath (bridgePath W hcont ω) a).comp
        (bridgePrefixTimeMap s))
      (fun ω => endpointShiftedBridgeRemainder s hs1 a
        (endpointShiftedBridgePath (bridgePath W hcont ω) a)) P := by
  let idC : C(I, ℝ) := ⟨fun t => (t : ℝ), continuous_subtypeVal⟩
  let α : C(I, I) := bridgePrefixTimeMap s
  let T : C(I, ℝ) → C(I, ℝ) := fun f => f + (a * (s : ℝ)) • idC
  have hT : Measurable T := by fun_prop
  have hind := indepFun_preterminalBridgePath_normalizedResidualPath hW hcont s hs1
  have hcomp := hind.comp hT measurable_id
  have hleft : (fun ω => T ((bridgePath W hcont ω).comp α)) =
      (fun ω => (endpointShiftedBridgePath (bridgePath W hcont ω) a).comp α) := by
    funext ω
    apply ContinuousMap.ext
    intro t
    simp [T, endpointShiftedBridgePath, idC, α, bridgePrefixTimeMap]
    ring
  have hright : (fun ω => ContinuousMap.const I (Real.sqrt (1 - (s : ℝ))⁻¹) *
      postterminalResidualPath hcont s hs1 ω) =
      (fun ω => endpointShiftedBridgeRemainder s hs1 a
        (endpointShiftedBridgePath (bridgePath W hcont ω) a)) := by
    funext ω
    symm
    simp [endpointShiftedBridgeRemainder, endpointShiftedBridgePath,
      normalizedBridgeRemainder, postterminalResidualPath]
  exact hcomp.congr (Filter.Eventually.of_forall fun ω => congrFun hleft ω)
    (Filter.Eventually.of_forall fun ω => congrFun hright ω)

/-- The normalized remainder of an endpoint-shifted bridge has the standard Brownian bridge law. -/
theorem map_endpointShiftedBridgeRemainder_eq_bridge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) (s : I) (hs1 : (s : ℝ) < 1) (a : ℝ) :
    P.map (fun ω => endpointShiftedBridgeRemainder s hs1 a
      (endpointShiftedBridgePath (bridgePath W hcont ω) a)) =
      P.map (fun ω => bridgePath W hcont ω) := by
  have hbase := map_postterminalResidualPath_normalized_eq_bridge hW hcont s hs1
  have hEq : (fun ω => endpointShiftedBridgeRemainder s hs1 a
      (endpointShiftedBridgePath (bridgePath W hcont ω) a)) =
      (fun ω => ContinuousMap.const I (Real.sqrt (1 - (s : ℝ))⁻¹) *
        postterminalResidualPath hcont s hs1 ω) := by
    funext ω
    rw [endpointShiftedBridgeRemainder_eq_standard]
    rfl
  rw [hEq]
  exact hbase

/-- The split path and its normalized remainder have the product law for a bridge with any fixed
endpoint. -/
theorem map_endpointShiftedBridgePath_split_eq_prod
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) (s : I) (hs1 : (s : ℝ) < 1) (a : ℝ) :
    P.map (fun ω => ((endpointShiftedBridgePath (bridgePath W hcont ω) a).comp
        (bridgePrefixTimeMap s), endpointShiftedBridgeRemainder s hs1 a
          (endpointShiftedBridgePath (bridgePath W hcont ω) a))) =
      (P.map (fun ω => (endpointShiftedBridgePath (bridgePath W hcont ω) a).comp
        (bridgePrefixTimeMap s))).prod
        (P.map (fun ω => endpointShiftedBridgeRemainder s hs1 a
          (endpointShiftedBridgePath (bridgePath W hcont ω) a))) := by
  let α : C(I, I) := bridgePrefixTimeMap s
  let F : C(I, ℝ) → C(I, ℝ) := fun f => (endpointShiftedBridgePath f a).comp α
  let H : C(I, ℝ) → C(I, ℝ) := fun f =>
    endpointShiftedBridgeRemainder s hs1 a (endpointShiftedBridgePath f a)
  have hF : Measurable F := by
    simp only [F, endpointShiftedBridgePath]
    fun_prop
  have hEqH : H = fun f => normalizedBridgeRemainder s hs1 f := by
    funext f
    exact endpointShiftedBridgeRemainder_eq_standard s hs1 a f
  have hH : Measurable H := by
    rw [hEqH]
    fun_prop [normalizedBridgeRemainder]
  have hB : AEMeasurable (fun ω => bridgePath W hcont ω) P :=
    LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath hW hcont
  have hFmap : AEMeasurable (fun ω => F (bridgePath W hcont ω)) P :=
    hF.comp_aemeasurable hB
  have hHmap : AEMeasurable (fun ω => H (bridgePath W hcont ω)) P :=
    hH.comp_aemeasurable hB
  exact (indepFun_iff_map_prod_eq_prod_map_map hFmap hHmap).mp
    (indepFun_endpointShiftedBridgePath_split hW hcont s hs1 a)
end LISPowerLaw.Proofs.BridgeDecomp

end
