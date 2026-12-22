module

public import LISPowerLaw.Proofs.BridgeLaw.UniformRotation
public import LISPowerLaw.Proofs.Brownian.VervaatContinuous
public import LISPowerLaw.Proofs.BridgeDecomp.Defs
public import Mathlib.Probability.HasLaw

/-! A fixed continuous loop's Vervaat transform, sampled uniformly, is its shifted value law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace LISPowerLaw.Proofs.BridgeLaw

open LISPowerLaw
/-- Uniform evaluation of the Vervaat transform has the law of the original loop value minus
its value at the selected minimum. -/
theorem map_vervaat_uniform_eq_sub_firstArgmin (f : C(I, ℝ)) (hend : f 0 = f 1) :
    Measure.map (fun u : I => vervaat f u) (volume : Measure I) =
      Measure.map (fun u : I => f u - f (firstArgmin f)) (volume : Measure I) := by
  let τ : I := firstArgmin f
  let c : ℝ := f τ
  have hrot : (fun u : I => vervaat f u) =
      fun u => f (rotateI τ u) - c := by
    funext u
    simp only [vervaat, τ, c, rotateI]
  have hOuter : Measurable (fun x : ℝ => x - c) := measurable_id.sub measurable_const
  have hτ : Measurable (fun u : I => rotateI τ u) := by
    dsimp [rotateI]
    exact continuous_projIcc.measurable.comp (measurable_fract.comp
      (measurable_const.add measurable_subtypeVal))
  have hEvalRot : Measurable (fun u : I => f (rotateI τ u)) :=
    f.continuous.measurable.comp hτ
  have hEval : Measurable (fun u : I => f u) := f.continuous.measurable
  have hrotLaw := map_rotateI_path_volume_eq f hend τ
  calc
    Measure.map (fun u : I => vervaat f u) (volume : Measure I) =
        Measure.map (fun u : I => f (rotateI τ u) - c) (volume : Measure I) := by rw [hrot]
    _ = (Measure.map (fun u : I => f (rotateI τ u)) (volume : Measure I)).map
          (fun x : ℝ => x - c) := by
        symm
        exact Measure.map_map hOuter hEvalRot
    _ = (Measure.map (fun u : I => f u) (volume : Measure I)).map
          (fun x : ℝ => x - c) := by rw [hrotLaw]
    _ = Measure.map (fun u : I => f u - c) (volume : Measure I) := by
        exact Measure.map_map hOuter hEval
end LISPowerLaw.Proofs.BridgeLaw

end
