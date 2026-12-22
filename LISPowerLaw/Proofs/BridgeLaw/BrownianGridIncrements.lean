module

public import LISPowerLaw.Proofs.BridgeLaw.DiscreteReflection
public import Mathlib.Probability.BrownianMotion.Basic

/-! Finite Brownian increment vectors have the expected product Gaussian law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LISPowerLaw.Proofs.BridgeLaw

/-- The increment vector on a finite monotone time grid has a product Gaussian law. -/
theorem hasLaw_brownian_grid_increments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (n : ℕ)
    (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) :
    HasLaw (fun (ω : Ω) (i : Fin n) => W (t i.succ) ω - W (t i.castSucc) ω)
      (Measure.pi fun i : Fin n => gaussianReal 0
        (nnDist (t i.succ).val (t i.castSucc).val)) P := by
  let X : Fin n → Ω → ℝ := fun i ω =>
    W (t i.succ) ω - W (t i.castSucc) ω
  have hind : iIndepFun X P := hW.toIsPreBrownianReal.hasIndepIncrements n t ht
  have hlaw (i : Fin n) : HasLaw (W (t i.succ) - W (t i.castSucc))
      (gaussianReal 0 (nnDist (t i.succ).val (t i.castSucc).val)) P := by
    exact hW.toIsPreBrownianReal.hasLaw_sub (t i.succ) (t i.castSucc)
  have haemeas (i : Fin n) : AEMeasurable (X i) P := (hlaw i).aemeasurable
  have haemeasVec : AEMeasurable (fun ω i => X i ω) P := aemeasurable_pi_iff.2 haemeas
  refine ⟨haemeasVec, ?_⟩
  rw [hind.map_fun_eq_pi_map haemeas]
  congr 1
  funext i
  exact (hlaw i).map_eq
end LISPowerLaw.Proofs.BridgeLaw

end
