module

public import Mathlib
public import LISPowerLaw.Proofs.BridgeDecomp.Biane
public import LISPowerLaw.Proofs.LawTransfer.PermutationLaw

/-! Product law of a continuous path and an independent uniform tag. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For a Brownian bridge, the Vervaat path remains independent of the first argmin after
reflecting the argmin, and the reflected argmin is still uniform. -/
theorem map_vervaat_reflectedArgmin_eq_product {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (W : ℝ≥0 → Ω' → ℝ)
    (hW : ∀ ω', Continuous fun t => W t ω') (hBrown : IsBrownianReal W P') :
    P'.map (fun ω' =>
      (vervaat (bridgePath W hW ω'),
        unitInterval.symm (firstArgmin (bridgePath W hW ω')))) =
      (P'.map (fun ω' => vervaat (bridgePath W hW ω'))).prod (volume : Measure I) := by
  let B : Ω' → C(I, ℝ) := fun ω' => bridgePath W hW ω'
  let V : Ω' → (I → ℝ) := fun ω' => vervaat (B ω')
  let M : Ω' → I := fun ω' => firstArgmin (B ω')
  let M' : Ω' → I := fun ω' => unitInterval.symm (M ω')
  have hB : AEMeasurable B P' :=
    LISPowerLaw.Proofs.Regularity.aemeasurable_bridgePath hBrown hW
  have hV : AEMeasurable V P' := by
    exact LISPowerLaw.Proofs.BridgeDecomp.measurable_vervaat_raw.aemeasurable.comp_aemeasurable hB
  have hM : AEMeasurable M P' :=
    LISPowerLaw.Brownian.measurable_firstArgmin.aemeasurable.comp_aemeasurable hB
  have hVM : P'.map (fun ω' => (V ω', M ω')) = (P'.map V).prod (volume : Measure I) := by
    simpa [V, M, B] using
      LISPowerLaw.Proofs.BridgeDecomp.map_vervaat_firstArgmin_bridge
        hBrown hW
  let R : ((I → ℝ) × I) → ((I → ℝ) × I) := Prod.map id unitInterval.symm
  have hR : MeasurePreserving R ((P'.map V).prod (volume : Measure I))
      ((P'.map V).prod (volume : Measure I)) :=
    (MeasurePreserving.id _).prod unitInterval.measurePreserving_symm
  calc
    P'.map (fun ω' => (V ω', M' ω')) =
        (P'.map (fun ω' => (V ω', M ω'))).map R := by
      rw [AEMeasurable.map_map_of_aemeasurable hR.measurable.aemeasurable (hV.prodMk hM)]
      rfl
    _ = ((P'.map V).prod (volume : Measure I)).map R := by rw [hVM]
    _ = (P'.map V).prod (volume : Measure I) := hR.map_eq

/-- The excursion and uniform tag have the same joint raw-path law as the Vervaat bridge paired
with the reflected first argmin. -/
theorem excursion_tag_law_eq_vervaat_reflected_argmin {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he : LISPowerLaw.IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
      (W : ℝ≥0 → Ω' → ℝ) (hW : ∀ ω', Continuous fun t => W t ω'),
      IsProbabilityMeasure P' ∧ IsBrownianReal W P' ∧
      P.map (fun ω => ((e ω : I → ℝ), U ω)) =
        P'.map (fun ω' =>
          (vervaat (bridgePath W hW ω'),
            unitInterval.symm (firstArgmin (bridgePath W hW ω')))) := by
  rcases he with ⟨Ω',mΩ',P',W,hW,hP,hP',hBrown,hEraw,hVraw,hElaw⟩
  refine ⟨Ω',mΩ',P',W,hW,hP',hBrown, ?_⟩
  calc
    P.map (fun ω => ((e ω : I → ℝ), U ω)) =
        (P.map (fun ω => (e ω : I → ℝ))).prod (volume : Measure I) := by
      exact hU_ind.map_prod_eq_prod_map_map hEraw hU.aemeasurable |>.trans
        (by rw [hU.map_eq])
    _ = (P'.map (fun ω' => vervaat (bridgePath W hW ω'))).prod
        (volume : Measure I) := by rw [hElaw]
    _ = P'.map (fun ω' =>
        (vervaat (bridgePath W hW ω'),
          unitInterval.symm (firstArgmin (bridgePath W hW ω')))) := by
      exact (map_vervaat_reflectedArgmin_eq_product W hW hBrown).symm

end LISPowerLaw.Proofs.TagBranching

end
