module

public import LISPowerLaw.Proofs.PoissonRM.RestrictionSigma

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {N : Ω → Measure α} {P : Measure Ω} {μ : Measure α} [SigmaFinite μ]

/-- Restrictions to an arbitrary pairwise-disjoint family are independent, by applying the
finite-dimensional cylinder argument to each finite subfamily. -/
theorem IsLaplacePRM.iIndepFun_restrict
    (hN : IsLaplacePRM N P μ) (hNm : AEMeasurable N P) {ι : Type*}
    (B : ι → Set α) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) :
    iIndepFun (fun i ω => (N ω).restrict (B i)) P := by
  rw [iIndepFun_iff_finset]
  intro s
  classical
  let e : Fin s.card ≃ s := by simpa using (Fintype.equivFin s).symm
  have hFin := IsLaplacePRM.iIndepFun_restrict_fin hN hNm
    (fun j : Fin s.card => B (e j).1)
    (fun j => hB (e j).1)
    (by
      intro j k hjk
      apply hdisj
      intro hEq
      apply hjk
      exact e.injective (Subtype.ext hEq))
  have hSub := hFin.precomp e.symm.injective
  change iIndepFun (fun i : s => fun ω => (N ω).restrict (B i)) P
  simpa using hSub

end LISPowerLaw.Proofs.PoissonRM

end
