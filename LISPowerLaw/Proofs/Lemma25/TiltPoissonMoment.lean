module

public import LISPowerLaw.Proofs.P2Mirror.Defs
public import LISPowerLaw.Proofs.PoissonRM.All
public import LISPowerLaw.Proofs.PoissonTime.Slab

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.Lemma25

/-- The PRM exponential formula on a finite time slab, for a positive
exponential jump weight. -/
theorem IsLaplacePRM.integral_exp_time_slab
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    {N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ))}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod ν))
    (u : ℝ≥0) {aStar : ℝ}
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν) :
    (∀ᵐ ω ∂P, Integrable
      (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) =>
        if z.1 ≤ u then aStar * (z.2 : ℝ) else 0) (N ω)) ∧
    Integrable (fun ω => Real.exp (∫ z,
      (if z.1 ≤ u then aStar * (z.2 : ℝ) else 0) ∂N ω)) P ∧
    ∫ ω, Real.exp (∫ z,
      (if z.1 ≤ u then aStar * (z.2 : ℝ) else 0) ∂N ω) ∂P =
      Real.exp ((u : ℝ) * ∫ z, Real.exp (aStar * (z : ℝ)) - 1 ∂ν) := by
  let timeWeight : ℝ≥0 → ℝ := (Set.Iic u).indicator fun _ => 1
  let markWeight : Set.Ioi (0 : ℝ) → ℝ := fun z => Real.exp (aStar * z) - 1
  let f : ℝ≥0 × Set.Ioi (0 : ℝ) → ℝ := fun z =>
    if z.1 ≤ u then aStar * (z.2 : ℝ) else 0
  have htime : Integrable timeWeight lebesgueNNRealM := by
    change Integrable ((Set.Iic u).indicator fun _ : ℝ≥0 => (1 : ℝ)) lebesgueNNRealM
    rw [integrable_indicator_iff measurableSet_Iic]
    exact integrableOn_const
      (by rw [LISPowerLaw.Proofs.PoissonTime.lebesgueNNRealM_Iic]; simp)
      (by finiteness)
  have hprod : Integrable
      (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) => timeWeight z.1 * markWeight z.2)
      (lebesgueNNRealM.prod ν) := htime.mul_prod hext
  have hdefectEq : (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) =>
      Real.exp (f z) - 1) = fun z => timeWeight z.1 * markWeight z.2 := by
    funext z
    by_cases hz : z.1 ≤ u <;> simp [f, timeWeight, markWeight, hz]
  have hdefect : Integrable (fun z : ℝ≥0 × Set.Ioi (0 : ℝ) =>
      Real.exp (f z) - 1) (lebesgueNNRealM.prod ν) :=
    hprod.congr (Filter.Eventually.of_forall fun z => (congrFun hdefectEq z).symm)
  have hfmeas : Measurable f := by
    apply Measurable.ite
    · exact measurableSet_le measurable_fst measurable_const
    · exact measurable_const.mul (measurable_snd.subtypeVal)
    · exact measurable_const
  have hformula := LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.exponential_formula
    hN f hfmeas hdefect
  have htimeInt : ∫ s, timeWeight s ∂lebesgueNNRealM = (u : ℝ) := by
    simp [timeWeight, Measure.real_def,
      LISPowerLaw.Proofs.PoissonTime.lebesgueNNRealM_Iic]
  have hdefectInt : ∫ z, Real.exp (f z) - 1 ∂(lebesgueNNRealM.prod ν) =
      (u : ℝ) * ∫ z, Real.exp (aStar * (z : ℝ)) - 1 ∂ν := by
    calc
      _ = ∫ z, timeWeight z.1 * markWeight z.2 ∂(lebesgueNNRealM.prod ν) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => congrFun hdefectEq z
      _ = (∫ s, timeWeight s ∂lebesgueNNRealM) * ∫ z, markWeight z ∂ν :=
        integral_prod_mul timeWeight markWeight
      _ = _ := by rw [htimeInt]
  refine ⟨hformula.1, hformula.2.1, ?_⟩
  rw [hformula.2.2, hdefectInt]

/-- The exponential moment of the cumulative jump size on a finite time slab. -/
theorem IsLaplacePRM.integral_exp_lintegral_time_slab
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    {N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ))}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod ν))
    (u : ℝ≥0) {aStar : ℝ} (haStar : 0 < aStar)
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν) :
    Integrable (fun ω => Real.exp (aStar *
      (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ u},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal)) P ∧
    ∫ ω, Real.exp (aStar *
      (∫⁻ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ u},
        ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal) ∂P =
      Real.exp ((u : ℝ) * ∫ z, Real.exp (aStar * (z : ℝ)) - 1 ∂ν) := by
  let S : Set (ℝ≥0 × Set.Ioi (0 : ℝ)) := {z | z.1 ≤ u}
  let f : ℝ≥0 × Set.Ioi (0 : ℝ) → ℝ := fun z =>
    if z.1 ≤ u then aStar * (z.2 : ℝ) else 0
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_const
  have hformula := IsLaplacePRM.integral_exp_time_slab hN u hext
  have hfnonneg : ∀ z, 0 ≤ f z := by
    intro z
    by_cases hz : z.1 ≤ u
    · simp [f, hz]
      exact mul_nonneg haStar.le z.2.property.le
    · simp [f, hz]
  have hscale (ω : Ω) :
      ∫⁻ z, ENNReal.ofReal (f z) ∂N ω =
        ENNReal.ofReal aStar * ∫⁻ z in S, ENNReal.ofReal (z.2 : ℝ) ∂N ω := by
    calc
      _ = ∫⁻ z, ENNReal.ofReal aStar *
          S.indicator (fun z => ENNReal.ofReal (z.2 : ℝ)) z ∂N ω := by
        apply lintegral_congr_ae
        filter_upwards with z
        by_cases hz : z.1 ≤ u
        · simp [f, S, hz, ENNReal.ofReal_mul haStar.le]
        · simp [f, S, hz]
      _ = ENNReal.ofReal aStar * ∫⁻ z,
          S.indicator (fun z => ENNReal.ofReal (z.2 : ℝ)) z ∂N ω :=
        lintegral_const_mul _
          ((ENNReal.measurable_ofReal.comp measurable_snd.subtypeVal).indicator hS)
      _ = _ := by
        congr 1
        exact MeasureTheory.lintegral_indicator hS _
  have hEqInt : ∀ᵐ ω ∂P,
      (∫ z, f z ∂N ω) = aStar *
        (∫⁻ z in S, ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal := by
    filter_upwards [hformula.1] with ω hω
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hfnonneg) hω.1]
    have hfinite := (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall hfnonneg)).mp hω.2
    have hLne : (∫⁻ z in S, ENNReal.ofReal (z.2 : ℝ) ∂N ω) ≠ ∞ := by
      by_contra hL
      have htop : ∞ ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂N ω := by
        rw [hscale]
        simp [hL, ENNReal.ofReal_ne_zero_iff.mpr haStar]
      exact (not_lt_of_ge htop) hfinite
    rw [hscale, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal haStar.le]
  have hEqExp : (fun ω => Real.exp (∫ z, f z ∂N ω)) =ᵐ[P]
      fun ω => Real.exp (aStar *
        (∫⁻ z in S, ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal) := by
    filter_upwards [hEqInt] with ω hω
    rw [hω]
  have hInt : Integrable (fun ω => Real.exp (aStar *
      (∫⁻ z in S, ENNReal.ofReal (z.2 : ℝ) ∂N ω).toReal)) P :=
    hformula.2.1.congr hEqExp
  refine ⟨hInt, ?_⟩
  calc
    _ = ∫ ω, Real.exp (∫ z, f z ∂N ω) ∂P := integral_congr_ae hEqExp.symm
    _ = _ := hformula.2.2

end LISPowerLaw.Proofs.Lemma25

end
