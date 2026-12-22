module

public import LISPowerLaw.Proofs.Lemma25.TiltMoment

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.Lemma25

/-- Every fixed-time coordinate of a subordinator is almost everywhere measurable. -/
theorem subordinator_time_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) (t : ℝ≥0) : AEMeasurable (η t) P := by
  have hExpInt := (hη.2.2.2.2 t 1 (by norm_num)).1
  have hExpMeas : AEMeasurable (fun ω => Real.exp (-η t ω)) P :=
    (by simpa only [neg_one_mul] using hExpInt.aestronglyMeasurable.aemeasurable)
  have hEmbedding : MeasurableEmbedding (fun x : ℝ => Real.exp (-x)) :=
    Real.isOpenEmbedding_exp.measurableEmbedding.comp measurableEmbedding_neg
  exact hEmbedding.aemeasurable_comp_iff.mp hExpMeas

/-- The exponential moment of each stationary increment agrees with that of the
corresponding time coordinate. -/
theorem subordinator_increment_exponential_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν)
    {a aStar : ℝ} (haStar : 0 < aStar)
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
    (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a)
    (s t : ℝ≥0) :
    Integrable (fun ω => Real.exp (aStar * (η (s + t) ω - η s ω))) P ∧
      ∫ ω, Real.exp (aStar * (η (s + t) ω - η s ω)) ∂P =
        Real.exp ((t : ℝ) * a) := by
  obtain ⟨hηexp, hηexpInt⟩ :=
    exponential_moment_subordinator P η ν hη haStar hext hval t
  let g : ℝ → ℝ := fun x => Real.exp (aStar * x)
  have hg : AEStronglyMeasurable g (P.map (η t)) := by
    exact (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id)).aestronglyMeasurable
  have hηmeas := subordinator_time_aemeasurable P η ν hη t
  have hηlaw : HasLaw (η t) (P.map (η t)) P := ⟨hηmeas, rfl⟩
  have hMapInt : Integrable g (P.map (η t)) :=
    (integrable_map_measure hg hηmeas).mpr
      (by simpa [g, Function.comp_def] using hηexp)
  have hIncLaw := hη.2.2.1 s t
  have hIncInt : Integrable (g ∘ (fun ω => η (s + t) ω - η s ω)) P :=
    hIncLaw.integrable_comp hMapInt
  have hIncInt' : Integrable
      (fun ω => Real.exp (aStar * (η (s + t) ω - η s ω))) P := by
    simpa [g, Function.comp_def] using hIncInt
  have hIncMean : ∫ ω, Real.exp (aStar * (η (s + t) ω - η s ω)) ∂P =
      Real.exp ((t : ℝ) * a) := by
    calc
      _ = ∫ x, g x ∂(P.map (η t)) := by
        simpa [g, Function.comp_def] using
          hIncLaw.integral_comp hg
      _ = ∫ ω, g (η t ω) ∂P := by
        exact integral_map hηmeas hg
      _ = Real.exp ((t : ℝ) * a) := by
        simpa [g, Function.comp_def] using hηexpInt
  exact ⟨hIncInt', hIncMean⟩

/-- A subordinator's present value is independent of its next increment. -/
theorem subordinator_state_increment_indep
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) (s t : ℝ≥0) :
    IndepFun (fun ω => η s ω) (fun ω => η (s + t) ω - η s ω) P := by
  let starts : Fin 2 → ℝ≥0 := ![0, s]
  let ends : Fin 2 → ℝ≥0 := ![s, s + t]
  have hle : ∀ i, starts i ≤ ends i := by
    intro i
    fin_cases i <;> simp [starts, ends]
  have hdisj : ∀ i j, i ≠ j → ends i ≤ starts j ∨ ends j ≤ starts i := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [starts, ends]
  have hInc := hη.2.2.2.1 2 starts ends hle hdisj
  have hPair : IndepFun (fun ω => η s ω - η 0 ω)
      (fun ω => η (s + t) ω - η s ω) P := by
    simpa [starts, ends] using
      hInc.indepFun (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  have hfirst : (fun ω => η s ω - η 0 ω) =ᵐ[P] fun ω => η s ω := by
    filter_upwards [hη.2.1] with ω hω
    rcases hω with ⟨hzero, _, _⟩
    simp [hzero]
  have hsecond : (fun ω => η (s + t) ω - η s ω) =ᵐ[P]
      fun ω => η (s + t) ω - η s ω := Filter.EventuallyEq.rfl
  apply hPair.congr hfirst hsecond

/-- A finite pair of past states is independent of the increment after the
later observation time. -/
theorem subordinator_state_pair_future_indep
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) (s t u : ℝ≥0)
    (hst : s ≤ t) (htu : t ≤ u) :
    IndepFun (fun ω => (η s ω, η t ω))
      (fun ω => η u ω - η t ω) P := by
  let starts : Fin 3 → ℝ≥0 := ![0, s, t]
  let ends : Fin 3 → ℝ≥0 := ![s, t, u]
  let Δ : Fin 3 → Ω → ℝ := fun i ω => η (ends i) ω - η (starts i) ω
  have hle : ∀ i, starts i ≤ ends i := by
    intro i
    fin_cases i <;> simp [starts, ends, hst, htu]
  have hdisj : ∀ i j, i ≠ j → ends i ≤ starts j ∨ ends j ≤ starts i := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [starts, ends]
  have hΔ := hη.2.2.2.1 3 starts ends hle hdisj
  have hΔmeas : ∀ i, AEMeasurable (Δ i) P := by
    intro i
    dsimp [Δ]
    exact (subordinator_time_aemeasurable P η ν hη (ends i)).sub
      (subordinator_time_aemeasurable P η ν hη (starts i))
  have hindep := hΔ.indepFun_prodMk₀ hΔmeas
    (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) (by decide) (by decide)
  have hindepState := hindep.comp
    (show Measurable (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) by fun_prop)
    measurable_id
  have hpair : (fun ω => (Δ 0 ω, Δ 0 ω + Δ 1 ω)) =ᵐ[P]
      fun ω => (η s ω, η t ω) := by
    filter_upwards [hη.2.1] with ω hω
    rcases hω with ⟨hzero, _, _⟩
    simp [Δ, starts, ends, hzero]
  have hlast : (fun ω => Δ 2 ω) =ᵐ[P]
      fun ω => η u ω - η t ω := by
    filter_upwards with ω
    simp [Δ, starts, ends]
  have hindep' := hindepState.congr hpair hlast
  simpa [Δ, starts, ends] using hindep'
end LISPowerLaw.Proofs.Lemma25

end
