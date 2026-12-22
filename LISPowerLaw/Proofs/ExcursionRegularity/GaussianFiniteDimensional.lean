module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import LISPowerLaw.Proofs.BridgeLaw.BridgeCyclicKernel

/-! Equality of finite-dimensional Gaussian laws from their coordinate moments. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open WithLp
open scoped RealInnerProductSpace

namespace LISPowerLaw.Proofs.ExcursionRegularity

set_option linter.style.haveILetI false in
/-- Finite-dimensional laws of Gaussian processes are determined by their coordinate means and
covariances. -/
theorem map_restrict_eq_of_gaussianProcess_moments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Type*} {X Y : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, X t ω ∂P = ∫ ω, Y t ω ∂P)
    (hcov : ∀ s t, cov[X s, X t; P] = cov[Y s, Y t; P])
    (J : Finset T) :
    P.map (fun ω => J.restrict (X · ω)) =
      P.map (fun ω => J.restrict (Y · ω)) := by
  let rawX : Ω → J → ℝ := fun ω => J.restrict (X · ω)
  let rawY : Ω → J → ℝ := fun ω => J.restrict (Y · ω)
  let XF : Ω → EuclideanSpace ℝ J := fun ω => toLp 2 (rawX ω)
  let YF : Ω → EuclideanSpace ℝ J := fun ω => toLp 2 (rawY ω)
  let L : (J → ℝ) →L[ℝ] EuclideanSpace ℝ J :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J => ℝ)).symm.toContinuousLinearMap
  have hXF : HasGaussianLaw XF P := by
    convert (hX.hasGaussianLaw J).map L using 1
    ext ω i
    rfl
  have hYF : HasGaussianLaw YF P := by
    convert (hY.hasGaussianLaw J).map L using 1
    ext ω i
    rfl
  let μX : Measure (EuclideanSpace ℝ J) := P.map XF
  let μY : Measure (EuclideanSpace ℝ J) := P.map YF
  have hGaussianX : IsGaussian μX := hXF.isGaussian_map
  have hGaussianY : IsGaussian μY := hYF.isGaussian_map
  have hmeanEuclidean : ∫ x, x ∂μX = ∫ x, x ∂μY := by
    ext i
    change (EuclideanSpace.proj i) (∫ x, x ∂μX) =
      (EuclideanSpace.proj i) (∫ x, x ∂μY)
    rw [← (EuclideanSpace.proj i).integral_comp_id_comm hGaussianX.integrable_id,
      ← (EuclideanSpace.proj i).integral_comp_id_comm hGaussianY.integrable_id]
    dsimp [μX, μY]
    rw [integral_map hXF.aemeasurable (by fun_prop),
      integral_map hYF.aemeasurable (by fun_prop)]
    have hcoordX : (fun ω => (XF ω).ofLp i) = X i := by
      funext ω
      simp [XF, rawX]
    have hcoordY : (fun ω => (YF ω).ofLp i) = Y i := by
      funext ω
      simp [YF, rawY]
    rw [hcoordX, hcoordY, hmean i]
  have hEuclidean : μX = μY := by
    letI : IsGaussian μX := hGaussianX
    letI : IsGaussian μY := hGaussianY
    apply IsGaussian.ext
    · exact hmeanEuclidean
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun J ℝ).toBasis
        fun i j => ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov, covarianceBilin_apply_eq_cov,
        covariance_map, covariance_map]
      have hi : (fun ω ↦ ⟪(EuclideanSpace.basisFun J ℝ).toBasis i, XF ω⟫) = X i := by
        funext ω
        simp [XF, rawX, EuclideanSpace.basisFun_inner]
      have hj : (fun ω ↦ ⟪(EuclideanSpace.basisFun J ℝ).toBasis j, XF ω⟫) = X j := by
        funext ω
        simp [XF, rawX, EuclideanSpace.basisFun_inner]
      have hi' : (fun ω ↦ ⟪(EuclideanSpace.basisFun J ℝ).toBasis i, YF ω⟫) = Y i := by
        funext ω
        simp [YF, rawY, EuclideanSpace.basisFun_inner]
      have hj' : (fun ω ↦ ⟪(EuclideanSpace.basisFun J ℝ).toBasis j, YF ω⟫) = Y j := by
        funext ω
        simp [YF, rawY, EuclideanSpace.basisFun_inner]
      change cov[(fun ω => ⟪(EuclideanSpace.basisFun J ℝ).toBasis i, XF ω⟫),
          (fun ω => ⟪(EuclideanSpace.basisFun J ℝ).toBasis j, XF ω⟫); P] =
        cov[(fun ω => ⟪(EuclideanSpace.basisFun J ℝ).toBasis i, YF ω⟫),
          (fun ω => ⟪(EuclideanSpace.basisFun J ℝ).toBasis j, YF ω⟫); P]
      rw [hi, hj, hi', hj']
      exact hcov i j
      all_goals first
        | exact hGaussianX.memLp_two_id
        | exact hGaussianY.memLp_two_id
        | fun_prop
  let E : (J → ℝ) ≃ᵐ EuclideanSpace ℝ J := MeasurableEquiv.toLp 2 (J → ℝ)
  let μrawX : Measure (J → ℝ) := P.map rawX
  let μrawY : Measure (J → ℝ) := P.map rawY
  have hXto : μX = μrawX.map E := by
    dsimp [μX, μrawX, XF, rawX]
    change P.map (E ∘ fun ω => J.restrict (X · ω)) =
      (P.map (fun ω => J.restrict (X · ω))).map E
    exact (AEMeasurable.map_map_of_aemeasurable E.measurable.aemeasurable
      (hX.hasGaussianLaw J).aemeasurable).symm
  have hYto : μY = μrawY.map E := by
    dsimp [μY, μrawY, YF, rawY]
    change P.map (E ∘ fun ω => J.restrict (Y · ω)) =
      (P.map (fun ω => J.restrict (Y · ω))).map E
    exact (AEMeasurable.map_map_of_aemeasurable E.measurable.aemeasurable
      (hY.hasGaussianLaw J).aemeasurable).symm
  have hRawMap : μrawX.map E = μrawY.map E := by
    rw [← hXto, ← hYto]
    exact hEuclidean
  exact MeasurableEquiv.map_measurableEquiv_injective E hRawMap

/-- Equality of all finite-coordinate laws determines the law of a process with the product
measurable space. -/
theorem map_eq_of_all_finite_restrictions {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {T : Type*} {X : Ω → T → ℝ} {Y : Ω' → T → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P')
    (hfin : ∀ J : Finset T,
      P.map (fun ω => J.restrict (X ω)) = P'.map (fun ω => J.restrict (Y ω))) :
    P.map X = P'.map Y := by
  let Cyl : Set (Set (T → ℝ)) := measurableCylinders (fun _ : T => ℝ)
  have hgen : (inferInstance : MeasurableSpace (T → ℝ)) = MeasurableSpace.generateFrom Cyl :=
    generateFrom_measurableCylinders.symm
  have hpi : IsPiSystem Cyl := isPiSystem_measurableCylinders
  have hCyl : ∀ s ∈ Cyl, (P.map X) s = (P'.map Y) s := by
    intro s hs
    obtain ⟨J, S, hS, rfl⟩ := (mem_measurableCylinders s).mp hs
    have hXR : AEMeasurable (fun ω => J.restrict (X ω)) P :=
      AEMeasurable.of_eval fun i => by simpa using hX.eval i
    have hYR : AEMeasurable (fun ω => J.restrict (Y ω)) P' :=
      AEMeasurable.of_eval fun i => by simpa using hY.eval i
    calc
      (P.map X) (cylinder J S) = P {ω | J.restrict (X ω) ∈ S} := by
        rw [Measure.map_apply_of_aemeasurable hX hS.cylinder]
        rfl
      _ = (P.map (fun ω => J.restrict (X ω))) S := by
        symm
        exact Measure.map_apply_of_aemeasurable hXR hS
      _ = (P'.map (fun ω => J.restrict (Y ω))) S := by rw [hfin J]
      _ = P' {ω | J.restrict (Y ω) ∈ S} :=
        Measure.map_apply_of_aemeasurable hYR hS
      _ = (P'.map Y) (cylinder J S) := by
        rw [Measure.map_apply_of_aemeasurable hY hS.cylinder]
        rfl
  have huniv : (P.map X) Set.univ = (P'.map Y) Set.univ := by simp
  exact ext_of_generate_finite Cyl hgen hpi hCyl huniv

end LISPowerLaw.Proofs.ExcursionRegularity

end
