module

public import LISPowerLaw.Proofs.TagBranching.Definitions

/-! The fixed-height branching integral reduces to the joint law of the child and outside data. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- At a fixed height, the desired factorization follows from the product identity for the
restricted joint law of the child and outside data. This isolates the distributional step in
`lintegral_child_mul_outside` from its integration step. -/
theorem lintegral_child_mul_outside_of_jointLaw
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I) (h : ℝ)
    (φ : (I → ℝ) × I → ℝ≥0∞) (hφ : Measurable φ)
    (ψ : ℝ × ℝ × (I → ℝ) → ℝ≥0∞) (hψ : Measurable ψ)
    (hRaw : AEMeasurable (fun ω => ((e ω : I → ℝ), U ω)) P)
    (hY : AEMeasurable (fun ω => outside (e ω) (U ω) h)
      (P.restrict {ω | h < e ω (U ω)}))
    (hXY : AEMeasurable
      (fun ω => ((childPath (e ω) (U ω) h, childTag (e ω) (U ω) h),
        outside (e ω) (U ω) h))
      (P.restrict {ω | h < e ω (U ω)}))
    (hLaw : (P.restrict {ω | h < e ω (U ω)}).map
      (fun ω => ((childPath (e ω) (U ω) h, childTag (e ω) (U ω) h),
        outside (e ω) (U ω) h)) =
      (P.map (fun ω => ((e ω : I → ℝ), U ω))).prod
        ((P.restrict {ω | h < e ω (U ω)}).map
          (fun ω => outside (e ω) (U ω) h))) :
    ∫⁻ ω, φ (childPath (e ω) (U ω) h, childTag (e ω) (U ω) h) *
        ψ (outside (e ω) (U ω) h)
        ∂(P.restrict {ω | h < e ω (U ω)}) =
      (∫⁻ ω, φ ((e ω : I → ℝ), U ω) ∂P) *
        ∫⁻ ω, ψ (outside (e ω) (U ω) h)
          ∂(P.restrict {ω | h < e ω (U ω)}) := by
  have htest : Measurable
      (fun z : ((I → ℝ) × I) × (ℝ × ℝ × (I → ℝ)) => φ z.1 * ψ z.2) := by
    fun_prop
  calc
    ∫⁻ ω, φ (childPath (e ω) (U ω) h, childTag (e ω) (U ω) h) *
        ψ (outside (e ω) (U ω) h)
        ∂(P.restrict {ω | h < e ω (U ω)}) =
      ∫⁻ z, φ z.1 * ψ z.2 ∂(P.restrict {ω | h < e ω (U ω)}).map
        (fun ω => ((childPath (e ω) (U ω) h, childTag (e ω) (U ω) h),
          outside (e ω) (U ω) h)) := by
        symm
        exact lintegral_map' htest.aemeasurable hXY
    _ = (∫⁻ x, φ x ∂P.map (fun ω => ((e ω : I → ℝ), U ω))) *
        ∫⁻ y, ψ y ∂(P.restrict {ω | h < e ω (U ω)}).map
          (fun ω => outside (e ω) (U ω) h) := by
        rw [hLaw, lintegral_prod_mul hφ.aemeasurable hψ.aemeasurable]
    _ = (∫⁻ ω, φ ((e ω : I → ℝ), U ω) ∂P) *
        ∫⁻ ω, ψ (outside (e ω) (U ω) h)
          ∂(P.restrict {ω | h < e ω (U ω)}) := by
        rw [lintegral_map' hφ.aemeasurable hRaw,
          lintegral_map' hψ.aemeasurable hY]

end LISPowerLaw.Proofs.TagBranching

end
