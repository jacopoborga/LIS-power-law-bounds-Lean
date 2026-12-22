module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign

/-! Product integration for data independent of the branching variables. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Branching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal
/-- If one variable is independent of a pair, and the two entries of that pair are independent,
then adjoining the second entry to the first variable leaves the first entry independent. -/
theorem indepFun_prod_left_of_indep_pair
    {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (μX : Measure α) (μY : Measure β) (μZ : Measure γ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [IsProbabilityMeasure μZ]
    (hXlaw : HasLaw X μX P) (hYlaw : HasLaw Y μY P) (hZlaw : HasLaw Z μZ P)
    (hX_YZ : IndepFun X (fun ω => (Y ω, Z ω)) P)
    (hYZ : IndepFun Y Z P) :
    IndepFun (fun ω => (X ω, Z ω)) Y P := by
  have hYZlaw : HasLaw (fun ω => (Y ω, Z ω)) (μY.prod μZ) P :=
    hYZ.hasLaw_prod hYlaw hZlaw
  have hTriple : HasLaw (fun ω => (X ω, (Y ω, Z ω)))
      (μX.prod (μY.prod μZ)) P := hX_YZ.hasLaw_prod hXlaw hYZlaw
  have hswap : MeasurePreserving
      (fun q : α × (β × γ) => (q.1, (q.2.2, q.2.1)))
      (μX.prod (μY.prod μZ)) (μX.prod (μZ.prod μY)) := by
    convert MeasurePreserving.prod (MeasurePreserving.id μX)
      (Measure.measurePreserving_swap :
        MeasurePreserving Prod.swap (μY.prod μZ) (μZ.prod μY)) using 1
    funext q
    cases q with
    | mk x yz => cases yz; rfl
  have hassoc : MeasurePreserving (MeasurableEquiv.prodAssoc :
      (α × γ) × β ≃ᵐ α × γ × β) ((μX.prod μZ).prod μY) (μX.prod (μZ.prod μY)) :=
    measurePreserving_prodAssoc μX μZ μY
  have hreorder : MeasurePreserving
      (fun q : α × (β × γ) => ((q.1, q.2.2), q.2.1))
      (μX.prod (μY.prod μZ)) ((μX.prod μZ).prod μY) := by
    convert hassoc.symm.comp hswap using 1
    funext q
    cases q with
    | mk x yz => cases yz; rfl
  have hOut : HasLaw (fun ω => ((X ω, Z ω), Y ω))
      ((μX.prod μZ).prod μY) P := by
    convert hreorder.hasLaw.comp hTriple using 1
    funext ω
    rfl
  have hOutFst : HasLaw (fun ω => (X ω, Z ω)) (μX.prod μZ) P := by
    convert (measurePreserving_fst :
      MeasurePreserving Prod.fst ((μX.prod μZ).prod μY) (μX.prod μZ)).hasLaw.comp hOut
      using 1
    funext ω
    rfl
  have hOutSnd : HasLaw Y μY P := by
    convert (measurePreserving_snd :
      MeasurePreserving Prod.snd ((μX.prod μZ).prod μY) μY).hasLaw.comp hOut using 1
    funext ω
    rfl
  exact (indepFun_iff_hasLaw_prodMk_prod hOutFst hOutSnd).2 hOut
end LISPowerLaw.Proofs.Branching

end
