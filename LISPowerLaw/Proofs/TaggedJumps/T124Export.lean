module

public import LISPowerLaw.Proofs.TaggedJumps.Export
public import LISPowerLaw.Proofs.TaggedJumps.T120SumPart
public import LISPowerLaw.Proofs.TaggedJumps.MarkedSumMap
public import LISPowerLaw.Proofs.PoissonTime.Core
public import LISPowerLaw.Proofs.TaggedPRM.IndepIncrements
public import LISPowerLaw.Proofs.PoissonMarking.Base
public import LISPowerLaw.Proofs.TaggedLaw.AssemblyComparison

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedJumps

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- Joint Lévy structure of the tagged Lamperti path and its finite marked jump count. -/
theorem taggedXi_markedCount_increments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (_hp0 : 0 < (p : ℝ)) (_hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (A : Set (Set.Ioi (0 : ℝ) × Sign)) (hA : MeasurableSet A)
    (hA_fin : levyMeasureTagged.prod
      (bernoulliMeasure Sign.plus Sign.minus p) A ≠ ⊤) :
    HasStatIndepIncrements
      (fun u ω => ((taggedLampertiXi (e ω) (U ω) u).toReal,
        (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
          {z | z.1 ≤ u ∧ z.2 ∈ A}).toReal)) P := by
  let N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign) := fun ω =>
    taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
  let μ : Measure (Set.Ioi (0 : ℝ) × Sign) :=
    levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p)
  have hN := taggedMarkedJumpMeasure_isPoissonRandomMeasure
    P p e s U he_meas he hs hes hU hU_ind
  change IsLaplacePRM N P (lebesgueNNRealM.prod μ) at hN
  obtain ⟨J, x, hJ, hx, hrep⟩ := exists_indexed_taggedMarkedJumpMeasure
  let U₀ := hU.aemeasurable.mk U
  have hUeq : U =ᵐ[P] U₀ := hU.aemeasurable.ae_eq_mk
  have hreg := Regularity.ae_localMin_strict_distinct he_meas he
  have hpos := ExcursionRegularity.ae_pos_interior e he_meas he
  have hU₀law : HasLaw U₀ (volume : Measure I) P := hU.congr hUeq.symm
  have htag := TagBranching.ae_tag_interior_and_positive P e U₀ he_meas he hU₀law
  have hY : Measurable (fun ω => ((fun t => e ω t : I → ℝ), U₀ ω)) := by
    exact (measurable_pi_iff.mpr he_meas).prodMk hU.aemeasurable.measurable_mk
  let Nm : Ω → Measure ((ℝ≥0 × Set.Ioi (0 : ℝ)) × Sign) := fun ω =>
    Measure.sum fun j : J ((fun t => e ω t : I → ℝ), U₀ ω) =>
      Measure.dirac (x j ((fun t => e ω t : I → ℝ), U₀ ω), s ω j)
  let N₀ : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign) := fun ω =>
    (Nm ω).map MeasurableEquiv.prodAssoc
  have hNm₀ : AEMeasurable N₀ P :=
    (Measure.measurable_map _ MeasurableEquiv.prodAssoc.measurable).comp_aemeasurable
      (PoissonMarking.aemeasurable_marked_sum
        (bernoulliMeasure Sign.plus Sign.minus p)
        (fun ω => ((fun t => e ω t : I → ℝ), U₀ ω)) hY s hs J hJ x hx)
  have hN_eq : N =ᵐ[P] N₀ := by
    filter_upwards [hreg, hpos, htag, hUeq] with ω hr hp ht hu
    change taggedMarkedJumpMeasure (e ω) (s ω) (U ω) = _
    rw [hu]
    symm
    change (Measure.sum fun j : J ((fun t => e ω t : I → ℝ), U₀ ω) =>
        Measure.dirac (x j ((fun t => e ω t : I → ℝ), U₀ ω), s ω j)).map
          MeasurableEquiv.prodAssoc = taggedMarkedJumpMeasure (e ω) (s ω) (U₀ ω)
    rw [Measure.map_sum MeasurableEquiv.prodAssoc.measurable.aemeasurable]
    simpa [MeasurableEquiv.prodAssoc] using
      (hrep (e ω) (s ω) (U₀ ω) hr (fun v hv => hp v hv.1 hv.2) ht.1).symm
  have hNm : AEMeasurable N P := hNm₀.congr hN_eq.symm
  have hunit := TaggedLaw.taggedLevyMeasure_unitIntegrable
  have hfirst : ∀ᵐ y : Set.Ioi (0 : ℝ) ∂levyMeasureTagged, Integrable
      (fun sg : Sign => 1 - Real.exp (-(y : ℝ)))
        (bernoulliMeasure Sign.plus Sign.minus p) := by
    exact ae_of_all _ fun y => integrable_bernoulliMeasure Sign.plus Sign.minus p
      (fun _ => 1 - Real.exp (-(y : ℝ)))
  have hsecond : Integrable (fun y : Set.Ioi (0 : ℝ) =>
      ∫ sg : Sign, ‖1 - Real.exp (-(y : ℝ))‖
        ∂bernoulliMeasure Sign.plus Sign.minus p) levyMeasureTagged := by
    apply hunit.congr
    filter_upwards with y
    rw [integral_bernoulliMeasure]
    have hy : 0 ≤ 1 - Real.exp (-(y : ℝ)) := by
      apply sub_nonneg.mpr
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr y.2.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hy]
    ring
  have hgi : Integrable (fun y : Set.Ioi (0 : ℝ) × Sign =>
      1 - Real.exp (-(y.1 : ℝ))) μ := by
    have hf : Measurable (fun y : Set.Ioi (0 : ℝ) × Sign =>
        1 - Real.exp (-(y.1 : ℝ))) := by fun_prop
    apply (integrable_prod_iff hf.aestronglyMeasurable).2
    exact ⟨hfirst, hsecond⟩
  have hstat := PoissonTime.hasStatIndepIncrementsM_of_isLaplacePRM
    hN hNm (fun y : Set.Ioi (0 : ℝ) × Sign => (y.1 : ℝ))
    (by fun_prop) (fun y => le_of_lt y.1.2) hgi A hA hA_fin
  have hsum := taggedLampertiXi_eq_markedJumpSum_ae
    P e s U he_meas he hU hU_ind
  have hEq : ∀ u : ℝ≥0,
      (fun ω => ((taggedLampertiXi (e ω) (U ω) u).toReal,
        (N ω {z | z.1 ≤ u ∧ z.2 ∈ A}).toReal)) =ᵐ[P]
      fun ω => ((∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign | z.1 ≤ u},
          ENNReal.ofReal (z.2.1 : ℝ) ∂N ω).toReal,
        (N ω {z | z.1 ≤ u ∧ z.2 ∈ A}).toReal) := by
    intro u
    filter_upwards [hsum] with ω hω
    congr 1
    have hreal := congrArg EReal.toReal (hω u)
    simpa [markedJumpSum, Set.mem_univ, EReal.toReal_coe_ennreal] using hreal
  exact (TaggedPRM.hasStatIndepIncrements_congr hEq).mpr hstat

end LISPowerLaw.Proofs.TaggedJumps

end
