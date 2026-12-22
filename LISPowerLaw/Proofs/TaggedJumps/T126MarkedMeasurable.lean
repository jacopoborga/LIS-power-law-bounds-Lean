module

public import LISPowerLaw.Proofs.TaggedJumps.T126MeasurableIntegrand
public import LISPowerLaw.Proofs.TaggedJumps.TJ2
public import LISPowerLaw.Proofs.PoissonMarking.Base
public import LISPowerLaw.Proofs.Regularity.RationalLocalMinima
public import LISPowerLaw.Proofs.ExcursionRegularity.Positivity
public import LISPowerLaw.Proofs.TagBranching.InteriorPositivity

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedJumps

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- Giry almost everywhere measurability of the tagged marked jump measure. -/
theorem taggedMarkedJumpMeasure_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw U (volume : Measure I) P) :
    AEMeasurable (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω)) P := by
  let U₀ := hU.aemeasurable.mk U
  have hUeq : U =ᵐ[P] U₀ := hU.aemeasurable.ae_eq_mk
  have hU₀law : HasLaw U₀ (volume : Measure I) P := hU.congr hUeq.symm
  obtain ⟨J, x, hJ, hx, hrep⟩ := exists_indexed_taggedMarkedJumpMeasure
  have hY : Measurable (fun ω => ((fun t => e ω t : I → ℝ), U₀ ω)) :=
    (measurable_pi_iff.mpr he_meas).prodMk hU.aemeasurable.measurable_mk
  have hNm : AEMeasurable
      (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U₀ ω)) P := by
    let Nm : Ω → Measure ((ℝ≥0 × Set.Ioi (0 : ℝ)) × Sign) := fun ω =>
      Measure.sum fun j : J ((fun t => e ω t : I → ℝ), U₀ ω) =>
        Measure.dirac (x j ((fun t => e ω t : I → ℝ), U₀ ω), s ω j)
    let Nright : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign) := fun ω =>
      (Nm ω).map MeasurableEquiv.prodAssoc
    have hNm0 : AEMeasurable Nm P :=
      PoissonMarking.aemeasurable_marked_sum
        (bernoulliMeasure Sign.plus Sign.minus p)
        (fun ω => ((fun t => e ω t : I → ℝ), U₀ ω)) hY s hs J hJ x hx
    have hNright : AEMeasurable Nright P :=
      (Measure.measurable_map _ MeasurableEquiv.prodAssoc.measurable).comp_aemeasurable hNm0
    have hreg := Regularity.ae_localMin_strict_distinct he_meas he
    have hpos := ExcursionRegularity.ae_pos_interior e he_meas he
    have htag := TagBranching.ae_tag_interior_and_positive P e U₀ he_meas he hU₀law
    have hEq : Nright =ᵐ[P]
        (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U₀ ω)) := by
      filter_upwards [hreg, hpos, htag] with ω hr hp ht
      change (Measure.sum fun j : J ((fun t => e ω t : I → ℝ), U₀ ω) =>
          Measure.dirac (x j ((fun t => e ω t : I → ℝ), U₀ ω), s ω j)).map
            MeasurableEquiv.prodAssoc = _
      rw [Measure.map_sum MeasurableEquiv.prodAssoc.measurable.aemeasurable]
      simpa [MeasurableEquiv.prodAssoc] using
        (hrep (e ω) (s ω) (U₀ ω) hr (fun v hv => hp v hv.1 hv.2) ht.1).symm
    exact hNright.congr hEq
  have hEqU : (fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U₀ ω)) =ᵐ[P]
      fun ω => taggedMarkedJumpMeasure (e ω) (s ω) (U ω) := by
    filter_upwards [hUeq] with ω hu
    rw [← hu]
  exact hNm.congr hEqU

end LISPowerLaw.Proofs.TaggedJumps

end
