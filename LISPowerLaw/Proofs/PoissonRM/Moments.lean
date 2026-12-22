module

public import LISPowerLaw.Proofs.PoissonRM.CompactSupport

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- Integration against a finite measure, as a continuous linear functional on bounded
continuous real-valued functions. -/
noncomputable def boundedIntegralCLM {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopologyEither X ℝ]
    (μ : Measure X) [IsFiniteMeasure μ] :
    BoundedContinuousFunction X ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add (f.integrable μ) (g.integrable μ)
      map_smul' := fun c f => integral_smul c f }
    (μ.real Set.univ) (fun f => f.norm_integral_le_mul_norm μ)

/-- Integration against a finite measure on a compact space, acting on continuous maps. -/
noncomputable def continuousIntegralCLM {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopologyEither X ℝ]
    (μ : Measure X) [IsFiniteMeasure μ] : C(X, ℝ) →L[ℝ] ℝ :=
  boundedIntegralCLM μ ∘L
    (ContinuousMap.linearIsometryBoundedOfCompact X ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem continuousIntegralCLM_apply {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopologyEither X ℝ]
    (μ : Measure X) [IsFiniteMeasure μ] (f : C(X, ℝ)) :
    continuousIntegralCLM μ f = ∫ x, f x ∂μ := by
  simp [continuousIntegralCLM, boundedIntegralCLM]
/-- Every power is integrable when a finite measure is concentrated on `[0,1]`. -/
theorem integrable_pow_of_compl_null {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) (k : ℕ) : Integrable (fun x : ℝ => x ^ k) μ := by
  have hbound : ∀ᵐ x ∂μ, ‖x ^ k‖ ≤ 1 := by
    filter_upwards [(mem_ae_iff).2 hμ] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1 k)]
    exact pow_le_one₀ hx.1 hx.2
  have hm : MemLp (fun x : ℝ => x ^ k) (1 : ℝ≥0∞) μ :=
    MemLp.of_bound (by fun_prop) 1 hbound
  exact hm.integrable le_rfl

/-- Equal moments imply equal integrals of every real polynomial on supported finite measures. -/
theorem integral_polynomial_eq_of_moments_eq {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (h : ∀ k : ℕ, ∫ x, x ^ k ∂μ = ∫ x, x ^ k ∂ν) (p : Polynomial ℝ) :
    Integrable (fun x => p.eval x) μ ∧ Integrable (fun x => p.eval x) ν ∧
      ∫ x, p.eval x ∂μ = ∫ x, p.eval x ∂ν := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rcases hp with ⟨hpμ, hpν, hp⟩
      rcases hq with ⟨hqμ, hqν, hq⟩
      refine ⟨?_, ?_, ?_⟩
      · have heval : (fun x : ℝ => (p + q).eval x) =
            (fun x => p.eval x) + (fun x => q.eval x) := by
          funext x
          exact Polynomial.eval_add
        rw [heval]
        exact hpμ.add hqμ
      · have heval : (fun x : ℝ => (p + q).eval x) =
            (fun x => p.eval x) + (fun x => q.eval x) := by
          funext x
          exact Polynomial.eval_add
        rw [heval]
        exact hpν.add hqν
      · simp only [Polynomial.eval_add, integral_add hpμ hqμ, integral_add hpν hqν, hp, hq]
  | monomial k a =>
      have hμk := integrable_pow_of_compl_null hμ k
      have hνk := integrable_pow_of_compl_null hν k
      refine ⟨?_, ?_, ?_⟩
      · simpa only [Polynomial.eval_monomial] using hμk.const_mul a
      · simpa only [Polynomial.eval_monomial] using hνk.const_mul a
      · simp only [Polynomial.eval_monomial, integral_const_mul, h k]
/-- Pulling a finite measure back to the compact interval gives a finite measure. -/
theorem isFiniteMeasure_comap_Icc {μ : Measure ℝ} [IsFiniteMeasure μ] :
    IsFiniteMeasure (μ.comap ((↑) : Set.Icc (0 : ℝ) 1 → ℝ)) := by
  infer_instance

/-- Integrating a polynomial after pulling back a supported measure to the interval
recovers its original integral. -/
theorem integral_polynomial_comap_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) (p : Polynomial ℝ) :
    ∫ x : Set.Icc (0 : ℝ) 1, p.eval (x : ℝ)
        ∂μ.comap ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) =
      ∫ x, p.eval x ∂μ := by
  rw [integral_subtype_comap measurableSet_Icc (fun x : ℝ => p.eval x)]
  rw [restrict_Icc_eq_of_compl_null hμ]

/-- Equal moments give equal polynomial integrals for the pulled-back interval measures. -/
theorem integral_polynomial_comap_eq_of_moments_eq {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (h : ∀ k : ℕ, ∫ x, x ^ k ∂μ = ∫ x, x ^ k ∂ν) (p : Polynomial ℝ) :
    ∫ x : Set.Icc (0 : ℝ) 1, p.eval (x : ℝ)
        ∂μ.comap ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) =
      ∫ x : Set.Icc (0 : ℝ) 1, p.eval (x : ℝ)
        ∂ν.comap ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) := by
  calc
    _ = ∫ x, p.eval x ∂μ := integral_polynomial_comap_Icc hμ p
    _ = ∫ x, p.eval x ∂ν :=
      (integral_polynomial_eq_of_moments_eq hμ hν h p).2.2
    _ = _ := (integral_polynomial_comap_Icc hν p).symm

/-- Polynomial functions span a dense subspace of continuous maps on `[0,1]`. -/
theorem dense_span_polynomialFunctions_Icc :
    Dense (SetLike.coe (Submodule.span ℝ
      (SetLike.coe (polynomialFunctions (Set.Icc (0 : ℝ) 1))))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  have hclosure :
      closure (SetLike.coe (polynomialFunctions (Set.Icc (0 : ℝ) 1))) = Set.univ := by
    have h := congrArg (fun s : Subalgebra ℝ C(Set.Icc (0 : ℝ) 1, ℝ) => SetLike.coe s)
      (polynomialFunctions_closure_eq_top (0 : ℝ) 1)
    calc
      closure (SetLike.coe (polynomialFunctions (Set.Icc (0 : ℝ) 1))) =
          SetLike.coe (⊤ : Subalgebra ℝ C(Set.Icc (0 : ℝ) 1, ℝ)) := by
        simpa only [Subalgebra.topologicalClosure_coe] using h
      _ = Set.univ := rfl
  apply SetLike.ext
  intro f
  constructor
  · intro _
    trivial
  · intro _
    apply Submodule.closure_subset_topologicalClosure_span
    rw [hclosure]
    trivial

/-- Polynomial integral agreement extends to all continuous functions on `[0,1]`. -/
theorem continuousIntegralCLM_eq_of_polynomial_eq
    {μ ν : Measure (Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ p : Polynomial ℝ,
      ∫ x, p.eval (x : ℝ) ∂μ = ∫ x, p.eval (x : ℝ) ∂ν) :
    continuousIntegralCLM μ = continuousIntegralCLM ν := by
  apply ContinuousLinearMap.ext_on dense_span_polynomialFunctions_Icc
  intro f hf
  rw [polynomialFunctions_coe] at hf
  rcases hf with ⟨p, hp⟩
  rw [← hp]
  simpa [continuousIntegralCLM, boundedIntegralCLM,
    ContinuousMap.linearIsometryBoundedOfCompact_apply_apply] using h p

/-- Compact Hausdorff uniqueness: matching moments identify the pulled-back measures on `[0,1]`. -/
theorem comap_Icc_eq_of_moments_eq {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (h : ∀ k : ℕ, ∫ x, x ^ k ∂μ = ∫ x, x ^ k ∂ν) :
    μ.comap ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) =
      ν.comap ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) := by
  have hfiniteμ : IsFiniteMeasure (μ.comap ((↑) : Set.Icc (0 : ℝ) 1 → ℝ)) :=
    isFiniteMeasure_comap_Icc
  have hfiniteν : IsFiniteMeasure (ν.comap ((↑) : Set.Icc (0 : ℝ) 1 → ℝ)) :=
    isFiniteMeasure_comap_Icc
  have hpoly := integral_polynomial_comap_eq_of_moments_eq hμ hν h
  have hclm := @continuousIntegralCLM_eq_of_polynomial_eq
    (μ.comap ((↑) : Set.Icc (0 : ℝ) 1 → ℝ))
    (ν.comap ((↑) : Set.Icc (0 : ℝ) 1 → ℝ)) hfiniteμ hfiniteν hpoly
  apply (@_root_.MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
    (Set.Icc (0 : ℝ) 1) _ _ _ _ (μ.comap ((↑) : Set.Icc (0 : ℝ) 1 → ℝ))
    (ν.comap ((↑) : Set.Icc (0 : ℝ) 1 → ℝ)) hfiniteμ hfiniteν)
  intro f
  have hf := congrArg (fun L : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] ℝ => L f.toContinuousMap) hclm
  simpa [continuousIntegralCLM, boundedIntegralCLM] using hf

/-- Finite measures supported on `[0,1]` are determined by all their moments. -/
theorem measure_eq_of_moments_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (h : ∀ k : ℕ, ∫ x, x ^ k ∂μ = ∫ x, x ^ k ∂ν) : μ = ν := by
  have hcomap := comap_Icc_eq_of_moments_eq hμ hν h
  calc
    μ = μ.restrict (Set.Icc 0 1) := (restrict_Icc_eq_of_compl_null hμ).symm
    _ = (μ.comap ((↑) : Set.Icc (0 : ℝ) 1 → ℝ)).map (↑) :=
      (map_comap_subtypeVal measurableSet_Icc μ).symm
    _ = (ν.comap ((↑) : Set.Icc (0 : ℝ) 1 → ℝ)).map (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
      congrArg (fun ρ : Measure (Set.Icc (0 : ℝ) 1) =>
        ρ.map (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) hcomap
    _ = ν.restrict (Set.Icc 0 1) := map_comap_subtypeVal measurableSet_Icc ν
    _ = ν := restrict_Icc_eq_of_compl_null hν

/-- The coordinate functions on the compact unit cube. -/
noncomputable def cubeCoordinate {n : ℕ} (i : Fin n) :
    C(Set.Icc (0 : Fin n → ℝ) 1, ℝ) :=
  ⟨fun x => x.1 i, (continuous_apply i).comp continuous_subtypeVal⟩

/-- Evaluation of multivariate polynomials on the compact unit cube. -/
noncomputable def cubePolynomialEval {n : ℕ} :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(Set.Icc (0 : Fin n → ℝ) 1, ℝ) :=
  MvPolynomial.aeval cubeCoordinate

/-- Coordinate polynomials separate points of the compact unit cube. -/
theorem cubePolynomialRange_separatesPoints {n : ℕ} :
    (cubePolynomialEval (n := n)).range.SeparatesPoints := by
  change Set.SeparatesPoints
    ((fun f : C(Set.Icc (0 : Fin n → ℝ) 1, ℝ) => (f : Set.Icc (0 : Fin n → ℝ) 1 → ℝ)) ''
      SetLike.coe (cubePolynomialEval (n := n)).range)
  intro x y hxy
  have hval : (x : Fin n → ℝ) ≠ (y : Fin n → ℝ) := fun h => hxy (Subtype.ext h)
  obtain ⟨i, hi⟩ : ∃ i, (x : Fin n → ℝ) i ≠ (y : Fin n → ℝ) i := by
    by_contra h
    push Not at h
    exact hval (funext h)
  refine ⟨(fun z : Set.Icc (0 : Fin n → ℝ) 1 => z.1 i), ?_, hi⟩
  refine ⟨cubeCoordinate i, ?_, rfl⟩
  exact ⟨(MvPolynomial.X i : MvPolynomial (Fin n) ℝ), by simp [cubePolynomialEval]⟩

/-- The span of the coordinate polynomial algebra is dense on the compact unit cube. -/
theorem dense_span_cubePolynomialRange {n : ℕ} :
    Dense (SetLike.coe (Submodule.span ℝ
      (SetLike.coe (cubePolynomialEval (n := n)).range))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  have hclosure :
      closure (SetLike.coe (cubePolynomialEval (n := n)).range) = Set.univ := by
    have h := congrArg (fun s : Subalgebra ℝ C(Set.Icc (0 : Fin n → ℝ) 1, ℝ) => SetLike.coe s)
      (ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
        (cubePolynomialEval (n := n)).range cubePolynomialRange_separatesPoints)
    calc
      closure (SetLike.coe (cubePolynomialEval (n := n)).range) =
          SetLike.coe (⊤ : Subalgebra ℝ C(Set.Icc (0 : Fin n → ℝ) 1, ℝ)) := by
        simpa only [Subalgebra.topologicalClosure_coe] using h
      _ = Set.univ := rfl
  apply SetLike.ext
  intro f
  constructor
  · intro _
    trivial
  · intro _
    apply Submodule.closure_subset_topologicalClosure_span
    rw [hclosure]
    trivial

/-- The finite-support product associated with an exponent vector has equal integrals
whenever all cube moments agree. -/
theorem integral_finsupp_monomial_eq_of_cube_moments {n : ℕ}
    {μ ν : Measure (Set.Icc (0 : Fin n → ℝ) 1)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ k : Fin n → ℕ, ∫ x, ∏ i, x.1 i ^ k i ∂μ = ∫ x, ∏ i, x.1 i ^ k i ∂ν)
    (u : Fin n →₀ ℕ) :
    ∫ x, u.prod (fun i e => x.1 i ^ e) ∂μ =
      ∫ x, u.prod (fun i e => x.1 i ^ e) ∂ν := by
  simpa [Finsupp.prod_fintype] using h (fun i => u i)

/-- Cube moment equality gives equal integrals on the multivariate polynomial algebra. -/
theorem continuousIntegralCLM_eq_of_cube_moments {n : ℕ}
    {μ ν : Measure (Set.Icc (0 : Fin n → ℝ) 1)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ k : Fin n → ℕ, ∫ x, ∏ i, x.1 i ^ k i ∂μ = ∫ x, ∏ i, x.1 i ^ k i ∂ν) :
    continuousIntegralCLM μ = continuousIntegralCLM ν := by
  have hEval (p : MvPolynomial (Fin n) ℝ) :
      continuousIntegralCLM μ (cubePolynomialEval p) =
        continuousIntegralCLM ν (cubePolynomialEval p) := by
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq =>
        simp only [map_add, hp, hq]
    | monomial u a =>
        simp only [continuousIntegralCLM_apply, cubePolynomialEval, MvPolynomial.aeval_monomial]
        simp only [mul_apply]
        have hconst (x : Set.Icc (0 : Fin n → ℝ) 1) :
            (algebraMap ℝ C(Set.Icc (0 : Fin n → ℝ) 1, ℝ) a) x = a := by
          simp
        simp_rw [hconst]
        rw [integral_const_mul, integral_const_mul]
        simpa [cubeCoordinate] using
          congrArg (fun r : ℝ => a * r) (integral_finsupp_monomial_eq_of_cube_moments h u)
  apply ContinuousLinearMap.ext_on dense_span_cubePolynomialRange
  intro f hf
  change ∃ p : MvPolynomial (Fin n) ℝ, cubePolynomialEval p = f at hf
  rcases hf with ⟨p, rfl⟩
  exact hEval p

/-- Mixed monomial integrals are unchanged by pulling a cube-supported measure back to its cube. -/
theorem integral_cube_monomial_comap {n : ℕ} {μ : Measure (Fin n → ℝ)}
    [IsFiniteMeasure μ] (hμ : μ (Set.Icc 0 1)ᶜ = 0) (k : Fin n → ℕ) :
    ∫ x : Set.Icc (0 : Fin n → ℝ) 1, ∏ i, (x : Fin n → ℝ) i ^ k i
        ∂μ.comap ((↑) : Set.Icc (0 : Fin n → ℝ) 1 → Fin n → ℝ) =
      ∫ x, ∏ i, x i ^ k i ∂μ := by
  rw [integral_subtype_comap measurableSet_Icc (fun x : Fin n → ℝ => ∏ i, x i ^ k i)]
  rw [Measure.restrict_eq_self_of_ae_mem ((mem_ae_iff).2 hμ)]

/-- The pullback of a finite measure to the compact unit cube is finite. -/
theorem isFiniteMeasure_comap_cube {n : ℕ} {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] :
    IsFiniteMeasure (μ.comap ((↑) : Set.Icc (0 : Fin n → ℝ) 1 → Fin n → ℝ)) := by
  infer_instance

/-- Compact Hausdorff uniqueness on the unit cube from all mixed moments. -/
theorem comap_cube_eq_of_moments_eq {n : ℕ} {μ ν : Measure (Fin n → ℝ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (h : ∀ k : Fin n → ℕ, ∫ x, ∏ i, x i ^ k i ∂μ = ∫ x, ∏ i, x i ^ k i ∂ν) :
    μ.comap ((↑) : Set.Icc (0 : Fin n → ℝ) 1 → Fin n → ℝ) =
      ν.comap ((↑) : Set.Icc (0 : Fin n → ℝ) 1 → Fin n → ℝ) := by
  have hfiniteμ := isFiniteMeasure_comap_cube (μ := μ)
  have hfiniteν := isFiniteMeasure_comap_cube (μ := ν)
  have hcube : ∀ k : Fin n → ℕ,
      ∫ x : Set.Icc (0 : Fin n → ℝ) 1, ∏ i, (x : Fin n → ℝ) i ^ k i
          ∂μ.comap ((↑) : Set.Icc (0 : Fin n → ℝ) 1 → Fin n → ℝ) =
        ∫ x : Set.Icc (0 : Fin n → ℝ) 1, ∏ i, (x : Fin n → ℝ) i ^ k i
          ∂ν.comap ((↑) : Set.Icc (0 : Fin n → ℝ) 1 → Fin n → ℝ) := by
    intro k
    calc
      _ = ∫ x, ∏ i, x i ^ k i ∂μ := integral_cube_monomial_comap hμ k
      _ = ∫ x, ∏ i, x i ^ k i ∂ν := h k
      _ = _ := (integral_cube_monomial_comap hν k).symm
  have hclm := @continuousIntegralCLM_eq_of_cube_moments n
    (μ.comap ((↑) : Set.Icc (0 : Fin n → ℝ) 1 → Fin n → ℝ))
    (ν.comap ((↑) : Set.Icc (0 : Fin n → ℝ) 1 → Fin n → ℝ)) hfiniteμ hfiniteν hcube
  apply (@_root_.MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
    (Set.Icc (0 : Fin n → ℝ) 1) _ _ _ _
    (μ.comap ((↑) : Set.Icc (0 : Fin n → ℝ) 1 → Fin n → ℝ))
    (ν.comap ((↑) : Set.Icc (0 : Fin n → ℝ) 1 → Fin n → ℝ)) hfiniteμ hfiniteν)
  intro f
  have hf := congrArg (fun L : C(Set.Icc (0 : Fin n → ℝ) 1, ℝ) →L[ℝ] ℝ => L f.toContinuousMap) hclm
  simpa [continuousIntegralCLM, boundedIntegralCLM] using hf

/-- Finite measures supported on the unit cube are determined by all mixed moments. -/
theorem measure_eq_of_moments_eq_pi {n : ℕ} {μ ν : Measure (Fin n → ℝ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (h : ∀ k : Fin n → ℕ, ∫ x, ∏ i, x i ^ k i ∂μ = ∫ x, ∏ i, x i ^ k i ∂ν) : μ = ν := by
  have hcomap := comap_cube_eq_of_moments_eq hμ hν h
  calc
    μ = μ.restrict (Set.Icc 0 1) :=
      (Measure.restrict_eq_self_of_ae_mem ((mem_ae_iff).2 hμ)).symm
    _ = (μ.comap ((↑) : Set.Icc (0 : Fin n → ℝ) 1 → Fin n → ℝ)).map Subtype.val :=
      (map_comap_subtypeVal measurableSet_Icc μ).symm
    _ = (ν.comap ((↑) : Set.Icc (0 : Fin n → ℝ) 1 → Fin n → ℝ)).map Subtype.val :=
      congrArg (fun ρ : Measure (Set.Icc (0 : Fin n → ℝ) 1) => ρ.map Subtype.val) hcomap
    _ = ν.restrict (Set.Icc 0 1) := map_comap_subtypeVal measurableSet_Icc ν
    _ = ν := Measure.restrict_eq_self_of_ae_mem ((mem_ae_iff).2 hν)

end LISPowerLaw.Proofs.PoissonRM

end
