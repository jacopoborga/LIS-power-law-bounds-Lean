module

public import LISPowerLaw.Proofs.TaggedJumps.T120MarkedPRM

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- The marked jump measure is almost everywhere measurable as a measure-valued map. -/
theorem taggedMarkedJumpMeasure_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw U (volume : Measure I) P) :
    AEMeasurable (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) P := by
  let U₀ := hU.aemeasurable.mk U
  have hU₀eq : U =ᵐ[P] U₀ := hU.aemeasurable.ae_eq_mk
  have hU₀law : HasLaw U₀ (volume : Measure I) P := hU.congr hU₀eq.symm
  have hYmeas : Measurable (fun ω => ((fun t => e ω t : I → ℝ), U₀ ω)) :=
    (measurable_pi_iff.mpr he_meas).prodMk hU.aemeasurable.measurable_mk
  obtain ⟨J, x, hJ, hx, hmarked, _hpath⟩ :=
    LISPowerLaw.Proofs.TaggedJumps.exists_indexed_marked_and_pathJumpMeasure
  have hreg := LISPowerLaw.Proofs.Regularity.ae_localMin_strict_distinct he_meas he
  have hpos := LISPowerLaw.Proofs.ExcursionRegularity.ae_pos_interior e he_meas he
  have htag := LISPowerLaw.Proofs.TagBranching.ae_tag_interior_and_positive
    P e U₀ he_meas he hU₀law
  have hNmmeas : AEMeasurable
      (fun ω => Measure.sum fun j : J ((fun t => e ω t : I → ℝ), U₀ ω) =>
        Measure.dirac (x j ((fun t => e ω t : I → ℝ), U₀ ω), s ω j)) P :=
    LISPowerLaw.Proofs.PoissonMarking.aemeasurable_marked_sum
      (bernoulliMeasure Sign.plus Sign.minus p)
      (fun ω => ((fun t => e ω t : I → ℝ), U₀ ω)) hYmeas s hs J hJ x hx
  let Nright : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign) := fun ω =>
    (Measure.sum fun j : J ((fun t => e ω t : I → ℝ), U₀ ω) =>
      Measure.dirac (x j ((fun t => e ω t : I → ℝ), U₀ ω), s ω j)).map
        MeasurableEquiv.prodAssoc
  have hNrightmeas : AEMeasurable Nright P :=
    (Measure.measurable_map _ MeasurableEquiv.prodAssoc.measurable).comp_aemeasurable hNmmeas
  have htagEq : Nright =ᵐ[P] fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω) := by
    filter_upwards [hreg, hpos, htag, hU₀eq] with ω hr hp ht hUω
    have hrep := hmarked (e ω) (s ω) (U₀ ω) hr
      (fun v hv => hp v hv.1 hv.2) ht.1
    rw [← hUω] at hrep
    change (Measure.sum fun j : J ((fun t => e ω t : I → ℝ), U₀ ω) =>
        Measure.dirac (x j ((fun t => e ω t : I → ℝ), U₀ ω), s ω j)).map
          MeasurableEquiv.prodAssoc = taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
    rw [← hUω]
    rw [Measure.map_sum (MeasurableEquiv.prodAssoc.measurable.aemeasurable)]
    simpa [MeasurableEquiv.prodAssoc] using hrep.symm
  exact hNrightmeas.congr htagEq

end LISPowerLaw.Proofs.TaggedPRM

end
