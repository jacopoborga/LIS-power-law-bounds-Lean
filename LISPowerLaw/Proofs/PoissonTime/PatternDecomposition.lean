module

public import LISPowerLaw.Proofs.PoissonTime.PredictableSteps

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonTime

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

theorem strictPastStepSigma_eq_generateFrom_piSystem
    {E : Type*} [MeasurableSpace E] :
    strictPastStepSigma E =
      MeasurableSpace.generateFrom
        (generatePiSystem (strictPastStepGenerators (E := E))) := by
  dsimp [strictPastStepSigma]
  exact (generateFrom_generatePiSystem_eq).symm

theorem isPiSystem_strictPastStepPiSystem
    {E : Type*} [MeasurableSpace E] :
    IsPiSystem (generatePiSystem (strictPastStepGenerators (E := E))) :=
  isPiSystem_generatePiSystem _

theorem measurableSet_strictPastStepPiSystem
    {E : Type*} [MeasurableSpace E] (s : Set ((ℝ≥0 × E) × Measure (ℝ≥0 × E)))
    (hs : s ∈ generatePiSystem (strictPastStepGenerators (E := E))) :
    MeasurableSet[strictPastStepSigma E] s := by
  rw [strictPastStepSigma_eq_generateFrom_piSystem]
  exact MeasurableSpace.measurableSet_generateFrom hs

theorem strictPastStepPiSystem_mem_finite_intersection
    {E : Type*} [MeasurableSpace E]
    (s : Set ((ℝ≥0 × E) × Measure (ℝ≥0 × E)))
    (hs : s ∈ generatePiSystem (strictPastStepGenerators (E := E))) :
    ∃ T : Finset (Set ((ℝ≥0 × E) × Measure (ℝ≥0 × E))),
      ↑T ⊆ strictPastStepGenerators (E := E) ∧
      ∃ f : Set ((ℝ≥0 × E) × Measure (ℝ≥0 × E)) →
          Set ((ℝ≥0 × E) × Measure (ℝ≥0 × E)),
        (s = ⋂ t ∈ T, f t) ∧
          ∀ t ∈ T, f t ∈ ({t} : Set (Set ((ℝ≥0 × E) × Measure (ℝ≥0 × E)))) := by
  let α := (ℝ≥0 × E) × Measure (ℝ≥0 × E)
  let generators : Set (Set α) := strictPastStepGenerators (E := E)
  have hunion : (⋃ t ∈ generators, ({t} : Set (Set α))) = generators := by
    ext t
    simp [generators]
  have hs' : s ∈ generatePiSystem
      (⋃ t ∈ generators, ({t} : Set (Set ((ℝ≥0 × E) × Measure (ℝ≥0 × E))))) := by
    rw [hunion]
    exact hs
  obtain ⟨T, f, hT, hEq, hf⟩ :=
    mem_generatePiSystem_iUnion_elim'
      (s := generators)
      (fun t ht => IsPiSystem.singleton t) s hs'
  exact ⟨T, hT, f, hEq, hf⟩

theorem strictPastStepPiSystem_eq_finite_intersection
    {E : Type*} [MeasurableSpace E]
    (s : Set ((ℝ≥0 × E) × Measure (ℝ≥0 × E)))
    (hs : s ∈ generatePiSystem (strictPastStepGenerators (E := E))) :
    ∃ T : Finset (Set ((ℝ≥0 × E) × Measure (ℝ≥0 × E))),
      ↑T ⊆ strictPastStepGenerators (E := E) ∧ s = ⋂ t ∈ T, t := by
  obtain ⟨T, hT, f, hEq, hf⟩ := strictPastStepPiSystem_mem_finite_intersection s hs
  have hf' (t : Set ((ℝ≥0 × E) × Measure (ℝ≥0 × E))) (ht : t ∈ T) : f t = t :=
    Set.mem_singleton_iff.mp (hf t ht)
  refine ⟨T, hT, ?_⟩
  rw [hEq]
  ext p
  simp only [Set.mem_iInter]
  exact ⟨fun h t ht => by simpa [hf' t ht] using h t ht,
    fun h t ht => by simpa [hf' t ht] using h t ht⟩

theorem rational_cutoff_sublevel_eq_nnreal
    {E : Type*} [MeasurableSpace E]
    (q : ℚ) (hq : 0 ≤ q) (A : Set (ℝ≥0 × E)) :
    A ∩ {w : ℝ≥0 × E | (w.1 : ℝ) ≤ (q : ℝ)} =
      A ∩ {w : ℝ≥0 × E | w.1 ≤ (⟨(q : ℝ), by exact_mod_cast hq⟩ : ℝ≥0)} := by
  ext w
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hwA, hwq⟩
    refine ⟨hwA, ?_⟩
    have hco : (w.1 : ℝ) ≤ ((⟨(q : ℝ), by exact_mod_cast hq⟩ : ℝ≥0) : ℝ) := by
      exact_mod_cast hwq
    exact_mod_cast hco
  · rintro ⟨hwA, hwq⟩
    exact ⟨hwA, by exact_mod_cast hwq⟩

noncomputable def propIndicatorOne (p : Prop) : ℝ≥0∞ := by
  classical
  exact if p then 1 else 0

theorem propIndicatorOne_eq_one_iff (p : Prop) : propIndicatorOne p = 1 ↔ p := by
  classical
  by_cases hp : p <;> simp [propIndicatorOne, hp]

theorem propIndicatorOne_eq_zero_iff (p : Prop) : propIndicatorOne p = 0 ↔ ¬ p := by
  classical
  by_cases hp : p <;> simp [propIndicatorOne, hp]

theorem setIndicatorOne_finset_prod_eq
    {ι α : Type*} (S : Finset ι) (B : ι → Set α) (f : ι → α) :
    (∏ i ∈ S, setIndicatorOne (B i) (f i)) =
      propIndicatorOne (∀ i ∈ S, f i ∈ B i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [propIndicatorOne]
  | @insert a S ha ih =>
      rw [Finset.prod_insert ha, ih]
      by_cases hfa : f a ∈ B a <;> simp [setIndicatorOne, propIndicatorOne, hfa]
theorem thresholdPatternSet_split_prod
    {E ι : Type*} [MeasurableSpace E] [DecidableEq ι]
    (S : Finset ι) (q : ι → ℝ) (x y : ι → ℝ≥0∞) (z : ℝ≥0 × E) :
    (∏ i ∈ S, if q i < (z.1 : ℝ) then x i else y i) =
      ∑ J ∈ (S.powerset : Finset (Finset ι)),
        (thresholdPatternSet S q J).indicator
          (fun _ => (∏ i ∈ J, x i) * (∏ i ∈ S \ J, y i)) z := by
  classical
  let Jz := S.filter fun i => decide (q i < (z.1 : ℝ))
  have hJz : Jz ∈ S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hJzS : Jz ⊆ S := Finset.mem_powerset.mp hJz
  have hzJz : z ∈ thresholdPatternSet S q Jz := by
    intro i hi
    simp [Jz, hi]
  have hprod : (∏ i ∈ S, if q i < (z.1 : ℝ) then x i else y i) =
      (∏ i ∈ Jz, x i) * (∏ i ∈ S \ Jz, y i) := by
    calc
      _ = ∏ i ∈ S, if i ∈ Jz then x i else y i := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [Jz, hi]
      _ = (∏ i ∈ S \ Jz, if i ∈ Jz then x i else y i) *
          ∏ i ∈ Jz, if i ∈ Jz then x i else y i := by
        rw [← Finset.prod_sdiff hJzS]
      _ = (∏ i ∈ S \ Jz, y i) * (∏ i ∈ Jz, x i) := by
        congr 1
        · apply Finset.prod_congr rfl
          intro i hi
          simp only [Finset.mem_sdiff] at hi
          simp [hi.2]
        · apply Finset.prod_congr rfl
          intro i hi
          simp [hi]
      _ = _ := mul_comm _ _
  rw [Finset.sum_eq_single Jz]
  · simpa [hzJz] using hprod
  · intro K hK hKne
    have hKS : K ⊆ S := Finset.mem_powerset.mp hK
    have hdisj := thresholdPatternSet_disjoint (E := E) S q hJzS hKS hKne.symm
    have hzK : z ∉ thresholdPatternSet S q K := by
      intro hz
      exact (Set.disjoint_left.mp hdisj) hzJz hz
    simp [hzK]
  · intro hnot
    exact (hnot hJz).elim
theorem thresholdPatternSet_split_prod_indicator_fun
    {E ι : Type*} [MeasurableSpace E] [DecidableEq ι]
    (S : Finset ι) (q : ι → ℝ)
    (x y : ι → (ℝ≥0 × E) → ℝ≥0∞)
    (C : Set (ℝ≥0 × E)) (w : ℝ≥0 × E → ℝ≥0∞) (z : ℝ≥0 × E) :
    C.indicator (fun z =>
      (∏ i ∈ S, if q i < (z.1 : ℝ) then x i z else y i z) * w z) z =
    ∑ J ∈ (S.powerset : Finset (Finset ι)),
      (C ∩ thresholdPatternSet S q J).indicator (fun z =>
        ((∏ i ∈ J, x i z) * (∏ i ∈ S \ J, y i z)) * w z) z := by
  by_cases hz : z ∈ C
  · rw [Set.indicator_of_mem hz]
    have hsplit := thresholdPatternSet_split_prod
      S q (fun i => x i z) (fun i => y i z) z
    rw [hsplit, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro J hJ
    by_cases hp : z ∈ thresholdPatternSet S q J
    · simp [hz, hp]
    · simp [hp]
  · simp [hz]

theorem strictPast_finite_count_product_split
    {E ι : Type*} [MeasurableSpace E] [DecidableEq ι]
    (m : Measure (ℝ≥0 × E)) (S : Finset ι) (q : ι → ℝ≥0)
    (A : ι → Set (ℝ≥0 × E)) (B : ι → Set ℝ≥0∞)
    (C : Set (ℝ≥0 × E)) (qmark : ℝ≥0 × E → ℝ≥0∞)
    (z : ℝ≥0 × E) :
    C.indicator (fun z =>
      (∏ i ∈ S, setIndicatorOne (B i)
        (if (q i : ℝ) < (z.1 : ℝ) then
          (m.restrict {w : ℝ≥0 × E | w.1 < z.1})
            (A i ∩ {w : ℝ≥0 × E | w.1 ≤ q i}) else 0)) * qmark z) z =
    ∑ J ∈ (S.powerset : Finset (Finset ι)),
      (C ∩ thresholdPatternSet S (fun i => (q i : ℝ)) J).indicator (fun z =>
        (∏ i ∈ J, setIndicatorOne (B i)
          ((m.restrict {w : ℝ≥0 × E | w.1 < z.1})
            (A i ∩ {w : ℝ≥0 × E | w.1 ≤ q i}))) *
        ((∏ i ∈ S \ J, setIndicatorOne (B i) 0) * qmark z)) z := by
  let x : ι → (ℝ≥0 × E) → ℝ≥0∞ := fun i z => setIndicatorOne (B i)
    ((m.restrict {w : ℝ≥0 × E | w.1 < z.1})
      (A i ∩ {w : ℝ≥0 × E | w.1 ≤ q i}))
  let y : ι → (ℝ≥0 × E) → ℝ≥0∞ := fun i _ => setIndicatorOne (B i) 0
  have h := thresholdPatternSet_split_prod_indicator_fun S
    (fun i => (q i : ℝ)) x y C qmark z
  have hterm (i : ι) (z : ℝ≥0 × E) :
      setIndicatorOne (B i)
        (if (q i : ℝ) < (z.1 : ℝ) then
          (m.restrict {w : ℝ≥0 × E | w.1 < z.1})
            (A i ∩ {w : ℝ≥0 × E | w.1 ≤ q i}) else 0) =
      if (q i : ℝ) < (z.1 : ℝ) then x i z else y i z := by
    by_cases hz : (q i : ℝ) < (z.1 : ℝ) <;> simp [hz, x, y]
  have hprod : (∏ i ∈ S, setIndicatorOne (B i)
      (if (q i : ℝ) < (z.1 : ℝ) then
        (m.restrict {w : ℝ≥0 × E | w.1 < z.1})
          (A i ∩ {w : ℝ≥0 × E | w.1 ≤ q i}) else 0)) =
      ∏ i ∈ S, if (q i : ℝ) < (z.1 : ℝ) then x i z else y i z := by
    apply Finset.prod_congr rfl
    intro i hi
    exact hterm i z
  by_cases hzC : z ∈ C
  · simp only [Set.indicator_of_mem hzC]
    rw [hprod]
    have h' := h
    simp only [Set.indicator_of_mem hzC] at h'
    simpa [x, y, mul_assoc] using h'
  · simp [hzC]
theorem lintegral_double_finsetSum_eq
    {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {M : Ω → Measure α} {μ : Measure α}
    (S : Finset ι) (f : ι → Ω → α → ℝ≥0∞)
    (hf : ∀ i ω, Measurable (f i ω))
    (hM : ∀ i ∈ S, AEMeasurable (fun ω => ∫⁻ x, f i ω x ∂M ω) P)
    (hμ : ∀ i ∈ S, AEMeasurable (fun ω => ∫⁻ x, f i ω x ∂μ) P)
    (hEq : ∀ i ∈ S, ∫⁻ ω, ∫⁻ x, f i ω x ∂M ω ∂P =
      ∫⁻ ω, ∫⁻ x, f i ω x ∂μ ∂P) :
    ∫⁻ ω, ∫⁻ x, ∑ i ∈ S, f i ω x ∂M ω ∂P =
      ∫⁻ ω, ∫⁻ x, ∑ i ∈ S, f i ω x ∂μ ∂P := by
  calc
    ∫⁻ ω, ∫⁻ x, ∑ i ∈ S, f i ω x ∂M ω ∂P =
        ∫⁻ ω, ∑ i ∈ S, ∫⁻ x, f i ω x ∂M ω ∂P := by
      apply lintegral_congr_ae
      filter_upwards with ω
      exact lintegral_finsetSum S (fun i hi => hf i ω)
    _ = ∑ i ∈ S, ∫⁻ ω, ∫⁻ x, f i ω x ∂M ω ∂P :=
      lintegral_finsetSum' S (fun i hi => hM i hi)
    _ = ∑ i ∈ S, ∫⁻ ω, ∫⁻ x, f i ω x ∂μ ∂P := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hEq i hi
    _ = ∫⁻ ω, ∑ i ∈ S, ∫⁻ x, f i ω x ∂μ ∂P :=
      (lintegral_finsetSum' S (fun i hi => hμ i hi)).symm
    _ = ∫⁻ ω, ∫⁻ x, ∑ i ∈ S, f i ω x ∂μ ∂P := by
      apply lintegral_congr_ae
      filter_upwards with ω
      exact (lintegral_finsetSum S (fun i hi => hf i ω)).symm

theorem aemeasurable_predictable_past_step_integrals
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × E)}
    {ν : Measure (ℝ≥0 × E)} (hNm : AEMeasurable N P)
    (a : ℝ≥0) (C : Set (ℝ≥0 × E)) (hC : MeasurableSet C)
    (H : Measure (ℝ≥0 × E) → ℝ≥0∞)
    (hH : Measurable (fun m : Measure (ℝ≥0 × E) =>
      H (m.restrict {w : ℝ≥0 × E | w.1 ≤ a})))
    (q : ℝ≥0 × E → ℝ≥0∞) (hq : Measurable q) :
    AEMeasurable (fun ω => ∫⁻ z, C.indicator
      (fun z => H ((N ω).restrict {w : ℝ≥0 × E | w.1 ≤ a}) * q z) z ∂N ω) P ∧
    AEMeasurable (fun ω => ∫⁻ z, C.indicator
      (fun z => H ((N ω).restrict {w : ℝ≥0 × E | w.1 ≤ a}) * q z) z ∂ν) P := by
  have hX : AEMeasurable
      (fun ω => H ((N ω).restrict {w : ℝ≥0 × E | w.1 ≤ a})) P :=
    hH.comp_aemeasurable hNm
  have hY : AEMeasurable
      (fun ω => ∫⁻ z, C.indicator q z ∂N ω) P :=
    (Measure.measurable_lintegral (hq.indicator hC)).comp_aemeasurable hNm
  have hleft : (fun ω => ∫⁻ z, C.indicator
      (fun z => H ((N ω).restrict {w : ℝ≥0 × E | w.1 ≤ a}) * q z) z ∂N ω) =ᵐ[P]
      fun ω => H ((N ω).restrict {w : ℝ≥0 × E | w.1 ≤ a}) *
        ∫⁻ z, C.indicator q z ∂N ω := by
    filter_upwards with ω
    have hfunc : (fun z => C.indicator
        (fun z => H ((N ω).restrict {w : ℝ≥0 × E | w.1 ≤ a}) * q z) z) =
        fun z => H ((N ω).restrict {w : ℝ≥0 × E | w.1 ≤ a}) * C.indicator q z := by
      funext z
      by_cases hz : z ∈ C <;> simp [hz]
    rw [hfunc, lintegral_const_mul _ (hq.indicator hC)]
  have hright : (fun ω => ∫⁻ z, C.indicator
      (fun z => H ((N ω).restrict {w : ℝ≥0 × E | w.1 ≤ a}) * q z) z ∂ν) =ᵐ[P]
      fun ω => H ((N ω).restrict {w : ℝ≥0 × E | w.1 ≤ a}) *
        ∫⁻ z, C.indicator q z ∂ν := by
    filter_upwards with ω
    have hfunc : (fun z => C.indicator
        (fun z => H ((N ω).restrict {w : ℝ≥0 × E | w.1 ≤ a}) * q z) z) =
        fun z => H ((N ω).restrict {w : ℝ≥0 × E | w.1 ≤ a}) * C.indicator q z := by
      funext z
      by_cases hz : z ∈ C <;> simp [hz]
    rw [hfunc, lintegral_const_mul _ (hq.indicator hC)]
  exact ⟨(hX.mul hY).congr hleft.symm,
    (hX.mul_const _).congr hright.symm⟩

theorem aemeasurable_strictPast_count_cylinder_branch
    {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × E)}
    {ν : Measure (ℝ≥0 × E)} (hNm : AEMeasurable N P)
    (a : ℝ≥0) (S : Finset ι)
    (A : ι → Set (ℝ≥0 × E)) (hA : ∀ i, MeasurableSet (A i))
    (hAsub : ∀ i ∈ S, A i ⊆ {w : ℝ≥0 × E | w.1 ≤ a})
    (B : ι → Set ℝ≥0∞) (hB : ∀ i, MeasurableSet (B i))
    (C : Set (ℝ≥0 × E)) (hC : MeasurableSet C)
    (hdisj : Disjoint {w : ℝ≥0 × E | w.1 ≤ a} C)
    (q : ℝ≥0 × E → ℝ≥0∞) (hq : Measurable q) :
    AEMeasurable (fun ω => ∫⁻ z, C.indicator (fun z =>
      (∏ i ∈ S, setIndicatorOne (B i)
        ((N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}
          (A i))) * q z) z ∂N ω) P ∧
    AEMeasurable (fun ω => ∫⁻ z, C.indicator (fun z =>
      (∏ i ∈ S, setIndicatorOne (B i)
        ((N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}
          (A i))) * q z) z ∂ν) P := by
  classical
  let pastSet : Set (ℝ≥0 × E) := {w | w.1 ≤ a}
  let D : ι → Set (ℝ≥0 × E) := A
  let H : Measure (ℝ≥0 × E) → ℝ≥0∞ := fun m =>
    ∏ i ∈ S, setIndicatorOne (B i) (m (D i))
  have hD (i : ι) : MeasurableSet (D i) := hA i
  have hH : Measurable (fun m : Measure (ℝ≥0 × E) =>
      H (m.restrict pastSet)) := by
    have hbase := measurable_past_count_cylinder a S A hA B hB
    have hEq : (fun m : Measure (ℝ≥0 × E) => H (m.restrict pastSet)) =
        fun m =>
        ∏ i ∈ S, setIndicatorOne (B i)
          ((m.restrict pastSet) (A i ∩ pastSet)) := by
      funext m
      dsimp [H, D]
      apply Finset.prod_congr rfl
      intro i hi
      congr 1
      exact congrArg (fun t => (m.restrict pastSet) t)
        (Set.inter_eq_left.mpr (hAsub i hi)).symm
    rw [hEq]
    exact hbase
  have hfixed := aemeasurable_predictable_past_step_integrals (ν := ν)
    hNm a C hC H hH q hq
  have hzC {z : ℝ≥0 × E} (hz : z ∈ C) : a < z.1 := by
    have hn : z ∉ pastSet := (Set.disjoint_right.mp hdisj) hz
    exact lt_of_not_ge (by simpa [pastSet] using hn)
  have hpoint (m : Measure (ℝ≥0 × E)) (z : ℝ≥0 × E) (i : ι)
      (hi : i ∈ S) (hz : z ∈ C) :
      (m.restrict {w : ℝ≥0 × E | w.1 < z.1}) (D i) =
        (m.restrict pastSet) (D i) := by
    have hsub : D i ⊆ pastSet := hAsub i hi
    calc
      (m.restrict {w : ℝ≥0 × E | w.1 < z.1}) (D i) =
          ((m.restrict {w : ℝ≥0 × E | w.1 < z.1}).restrict pastSet) (D i) := by
            conv_rhs => rw [Measure.restrict_apply (hD i)]
            conv_rhs => rw [Set.inter_eq_left.mpr hsub]
      _ = (m.restrict pastSet) (D i) := by
        exact congrArg (fun ξ : Measure (ℝ≥0 × E) => ξ (D i))
          (Measure.restrict_restrict_Iic_eq_past m a z.1 (hzC hz))
  have hleft : (fun ω => ∫⁻ z, C.indicator (fun z =>
      (∏ i ∈ S, setIndicatorOne (B i)
        ((N ω).restrict {w : ℝ≥0 × E | w.1 < z.1} (D i))) * q z) z ∂N ω) =ᵐ[P]
      fun ω => ∫⁻ z, C.indicator (fun z =>
        H ((N ω).restrict pastSet) * q z) z ∂N ω := by
    filter_upwards with ω
    apply lintegral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ C
    · simp only [Set.indicator_of_mem hz]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      exact congrArg (setIndicatorOne (B i)) (hpoint (N ω) z i hi hz)
    · simp [hz]
  have hright : (fun ω => ∫⁻ z, C.indicator (fun z =>
      (∏ i ∈ S, setIndicatorOne (B i)
        ((N ω).restrict {w : ℝ≥0 × E | w.1 < z.1} (D i))) * q z) z ∂ν) =ᵐ[P]
      fun ω => ∫⁻ z, C.indicator (fun z =>
        H ((N ω).restrict pastSet) * q z) z ∂ν := by
    filter_upwards with ω
    apply lintegral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ C
    · simp only [Set.indicator_of_mem hz]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      exact congrArg (setIndicatorOne (B i)) (hpoint (N ω) z i hi hz)
    · simp [hz]
  exact ⟨hfixed.1.congr hleft.symm, hfixed.2.congr hright.symm⟩

theorem IsLaplacePRM.lintegral_predictable_strictPast_finite_count_product
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {N : Ω → Measure (ℝ≥0 × E)}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod μ))
    (hNm : AEMeasurable N P)
    {ι : Type*} (S : Finset ι) (q : ι → ℝ≥0)
    (A : ι → Set (ℝ≥0 × E)) (hA : ∀ i, MeasurableSet (A i))
    (B : ι → Set ℝ≥0∞) (hB : ∀ i, MeasurableSet (B i))
    (C : Set (ℝ≥0 × E)) (hC : MeasurableSet C)
    (qmark : ℝ≥0 × E → ℝ≥0∞) (hqmark : Measurable qmark) :
    ∫⁻ ω, ∫⁻ z, C.indicator (fun z =>
      (∏ i ∈ S, setIndicatorOne (B i)
        (if (q i : ℝ) < (z.1 : ℝ) then
          (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}
            (A i ∩ {w : ℝ≥0 × E | w.1 ≤ q i}) else 0)) * qmark z) z
      ∂N ω ∂P =
    ∫⁻ ω, ∫⁻ z, C.indicator (fun z =>
      (∏ i ∈ S, setIndicatorOne (B i)
        (if (q i : ℝ) < (z.1 : ℝ) then
          (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}
            (A i ∩ {w : ℝ≥0 × E | w.1 ≤ q i}) else 0)) * qmark z) z
      ∂(lebesgueNNRealM.prod μ) ∂P := by
  classical
  let patterns : Finset (Finset ι) := S.powerset
  let Cj : Finset ι → Set (ℝ≥0 × E) := fun J =>
    C ∩ thresholdPatternSet S (fun i => (q i : ℝ)) J
  let weight : Finset ι → (ℝ≥0 × E) → ℝ≥0∞ := fun J z =>
    (∏ i ∈ S \ J, setIndicatorOne (B i) 0) * qmark z
  let branch : Finset ι → Ω → (ℝ≥0 × E) → ℝ≥0∞ := fun J ω z =>
    (Cj J).indicator (fun z =>
      (∏ i ∈ J, setIndicatorOne (B i)
        ((N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}
          (A i ∩ {w : ℝ≥0 × E | w.1 ≤ q i}))) * weight J z) z
  have hCj (J : Finset ι) : MeasurableSet (Cj J) := hC.inter
    (measurableSet_thresholdPatternSet (E := E) S (fun i => (q i : ℝ)) J)
  have hweight (J : Finset ι) : Measurable (weight J) := by
    dsimp [weight]
    exact measurable_const.mul hqmark
  have hbranchMeas (J : Finset ι) (ω : Ω) : Measurable (branch J ω) := by
    let A' : ι → Set (ℝ≥0 × E) := fun i =>
      A i ∩ {w : ℝ≥0 × E | w.1 ≤ q i}
    have hA' (i : ι) : MeasurableSet (A' i) := (hA i).inter
      (measurableSet_le measurable_fst measurable_const)
    have hrest : Measurable (fun z : ℝ≥0 × E =>
        (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}) := by
      exact measurable_restrict_strictPast.comp
        (measurable_id.prodMk measurable_const)
    have hcount (i : ι) : Measurable (fun z : ℝ≥0 × E =>
        ((N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}) (A' i)) :=
      (Measure.measurable_coe (hA' i)).comp hrest
    have hfactor (i : ι) : Measurable (fun z : ℝ≥0 × E =>
        setIndicatorOne (B i) (((N ω).restrict
          {w : ℝ≥0 × E | w.1 < z.1}) (A' i))) := by
      dsimp [setIndicatorOne]
      exact Measurable.ite ((hB i).preimage (hcount i)) measurable_one measurable_zero
    dsimp [branch, Cj, weight, A']
    exact ((J.measurable_prod fun i hi => hfactor i).mul
      (measurable_const.mul hqmark)).indicator (hCj J)
  have hbranchN (J : Finset ι) (hJ : J ∈ patterns) :
      AEMeasurable (fun ω => ∫⁻ z, branch J ω z ∂N ω) P := by
    have hJS : J ⊆ S := Finset.mem_powerset.mp hJ
    by_cases hne : J.Nonempty
    · obtain ⟨a, hcut, hsubset⟩ := thresholdPatternSet_exists_nnreal_cutoff
        (E := E) S (fun i => (q i : ℝ)) hJS hne (fun i hi => (q i).2)
      have hdisj : Disjoint {z : ℝ≥0 × E | z.1 ≤ a} (Cj J) := by
        rw [Set.disjoint_left]
        intro z hp hz
        exact (not_lt_of_ge hp) (hsubset hz.2)
      let A' : ι → Set (ℝ≥0 × E) := fun i =>
        A i ∩ {w : ℝ≥0 × E | w.1 ≤ q i}
      have hA' (i : ι) : MeasurableSet (A' i) := (hA i).inter
        (measurableSet_le measurable_fst measurable_const)
      have hA'sub (i : ι) (hi : i ∈ J) :
          A' i ⊆ {w : ℝ≥0 × E | w.1 ≤ a} := by
        intro w hw
        exact le_trans hw.2 (hcut i hi)
      have hres := aemeasurable_strictPast_count_cylinder_branch
        (ν := lebesgueNNRealM.prod μ) hNm a J A' hA' hA'sub B hB
        (Cj J) (hCj J) hdisj (weight J) (hweight J)
      simpa [branch] using hres.1
    · have hempty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst J
      have hq : Measurable (weight ∅) := hweight ∅
      have hfun : (fun ω => ∫⁻ z, (Cj ∅).indicator (weight ∅) z ∂N ω) =
          (fun m : Measure (ℝ≥0 × E) =>
            ∫⁻ z, (Cj ∅).indicator (weight ∅) z ∂m) ∘ N := by
        funext ω
        rfl
      have hAEM : AEMeasurable (fun ω =>
          ∫⁻ z, (Cj ∅).indicator (weight ∅) z ∂N ω) P := by
        rw [hfun]
        exact (Measure.measurable_lintegral (hq.indicator (hCj ∅))).comp_aemeasurable hNm
      convert hAEM using 1
      ext ω
      simp [branch, Cj, weight]
  have hbranchμ (J : Finset ι) (hJ : J ∈ patterns) :
      AEMeasurable (fun ω => ∫⁻ z, branch J ω z
        ∂(lebesgueNNRealM.prod μ)) P := by
    have hJS : J ⊆ S := Finset.mem_powerset.mp hJ
    by_cases hne : J.Nonempty
    · obtain ⟨a, hcut, hsubset⟩ := thresholdPatternSet_exists_nnreal_cutoff
        (E := E) S (fun i => (q i : ℝ)) hJS hne (fun i hi => (q i).2)
      have hdisj : Disjoint {z : ℝ≥0 × E | z.1 ≤ a} (Cj J) := by
        rw [Set.disjoint_left]
        intro z hp hz
        exact (not_lt_of_ge hp) (hsubset hz.2)
      let A' : ι → Set (ℝ≥0 × E) := fun i =>
        A i ∩ {w : ℝ≥0 × E | w.1 ≤ q i}
      have hA' (i : ι) : MeasurableSet (A' i) := (hA i).inter
        (measurableSet_le measurable_fst measurable_const)
      have hA'sub (i : ι) (hi : i ∈ J) :
          A' i ⊆ {w : ℝ≥0 × E | w.1 ≤ a} := by
        intro w hw
        exact le_trans hw.2 (hcut i hi)
      have hres := aemeasurable_strictPast_count_cylinder_branch
        (ν := lebesgueNNRealM.prod μ) hNm a J A' hA' hA'sub B hB
        (Cj J) (hCj J) hdisj (weight J) (hweight J)
      simpa [branch] using hres.2
    · have hempty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst J
      have hq : Measurable (weight ∅) := hweight ∅
      have hconst : AEMeasurable (fun _ : Ω =>
          ∫⁻ z, (Cj ∅).indicator (weight ∅) z
            ∂(lebesgueNNRealM.prod μ)) P := aemeasurable_const
      apply hconst.congr
      filter_upwards with ω
      simp [branch, Cj, weight]
  have hbranchComp (J : Finset ι) (hJ : J ∈ patterns) :
      ∫⁻ ω, ∫⁻ z, branch J ω z ∂N ω ∂P =
        ∫⁻ ω, ∫⁻ z, branch J ω z ∂(lebesgueNNRealM.prod μ) ∂P := by
    have hJS : J ⊆ S := Finset.mem_powerset.mp hJ
    by_cases hne : J.Nonempty
    · exact IsLaplacePRM.lintegral_predictable_threshold_pattern
        hN hNm S q hJS hne A hA B hB C (hC) (weight J) (hweight J)
    · have hempty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst J
      simpa [branch, Cj, weight] using
        IsLaplacePRM.lintegral_predictable_threshold_pattern_empty
          hN hNm S q C hC (weight ∅) (hweight ∅)
  have hsum := lintegral_double_finsetSum_eq patterns branch
    hbranchMeas hbranchN hbranchμ hbranchComp
  have hpoint (ω : Ω) (z : ℝ≥0 × E) :
      C.indicator (fun z =>
        (∏ i ∈ S, setIndicatorOne (B i)
          (if (q i : ℝ) < (z.1 : ℝ) then
            (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}
              (A i ∩ {w : ℝ≥0 × E | w.1 ≤ q i}) else 0)) * qmark z) z =
      ∑ J ∈ patterns, branch J ω z := by
    simpa [patterns, branch, Cj, weight, Set.indicator] using
      strictPast_finite_count_product_split (N ω) S q A B C qmark z
  calc
    _ = ∫⁻ ω, ∫⁻ z, ∑ J ∈ patterns, branch J ω z ∂N ω ∂P := by
      apply lintegral_congr_ae
      filter_upwards with ω
      apply lintegral_congr_ae
      filter_upwards with z
      exact hpoint ω z
    _ = ∫⁻ ω, ∫⁻ z, ∑ J ∈ patterns, branch J ω z
          ∂(lebesgueNNRealM.prod μ) ∂P := hsum
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards with ω
      apply lintegral_congr_ae
      filter_upwards with z
      exact (hpoint ω z).symm
theorem IsLaplacePRM.lintegral_predictable_strictPast_finite_count_product_rat
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {N : Ω → Measure (ℝ≥0 × E)}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod μ))
    (hNm : AEMeasurable N P)
    {ι : Type*} (S : Finset ι) (q : ι → ℚ)
    (A : ι → Set (ℝ≥0 × E)) (hA : ∀ i, MeasurableSet (A i))
    (B : ι → Set ℝ≥0∞) (hB : ∀ i, MeasurableSet (B i))
    (C : Set (ℝ≥0 × E)) (hC : MeasurableSet C)
    (qmark : ℝ≥0 × E → ℝ≥0∞) (hqmark : Measurable qmark) :
    ∫⁻ ω, ∫⁻ z, C.indicator (fun z =>
      (∏ i ∈ S, setIndicatorOne (B i)
        (if (q i : ℝ) < (z.1 : ℝ) then
          (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}
            (A i ∩ {w : ℝ≥0 × E | (w.1 : ℝ) ≤ (q i : ℝ)}) else 0)) * qmark z) z
      ∂N ω ∂P =
    ∫⁻ ω, ∫⁻ z, C.indicator (fun z =>
      (∏ i ∈ S, setIndicatorOne (B i)
        (if (q i : ℝ) < (z.1 : ℝ) then
          (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}
            (A i ∩ {w : ℝ≥0 × E | (w.1 : ℝ) ≤ (q i : ℝ)}) else 0)) * qmark z) z
      ∂(lebesgueNNRealM.prod μ) ∂P := by
  classical
  let qnn : ι → ℝ≥0 := fun i => ⟨max (q i : ℝ) 0, le_max_right _ _⟩
  let A' : ι → Set (ℝ≥0 × E) := fun i =>
    if (q i : ℝ) < 0 then ∅ else A i
  have hqcoe (i : ι) : (qnn i : ℝ) = max (q i : ℝ) 0 := rfl
  have hA' (i : ι) : MeasurableSet (A' i) := by
    by_cases hi : (q i : ℝ) < 0
    · change MeasurableSet (if (q i : ℝ) < 0 then ∅ else A i)
      simp [hi]
    · change MeasurableSet (if (q i : ℝ) < 0 then ∅ else A i)
      simpa [hi] using hA i
  have hfactor (ω : Ω) (z : ℝ≥0 × E) (i : ι) :
      setIndicatorOne (B i)
          (if (q i : ℝ) < (z.1 : ℝ) then
            (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}
              (A i ∩ {w : ℝ≥0 × E | (w.1 : ℝ) ≤ (q i : ℝ)}) else 0) =
        setIndicatorOne (B i)
          (if (qnn i : ℝ) < (z.1 : ℝ) then
            (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}
              (A' i ∩ {w : ℝ≥0 × E | w.1 ≤ qnn i}) else 0) := by
    by_cases hneg : (q i : ℝ) < 0
    · have hsub : {w : ℝ≥0 × E | (w.1 : ℝ) ≤ (q i : ℝ)} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hw
        exact (not_le_of_gt hneg) (le_trans (NNReal.coe_nonneg w.1) hw)
      have hleft : (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}
          (A i ∩ {w : ℝ≥0 × E | (w.1 : ℝ) ≤ (q i : ℝ)}) = 0 := by
        rw [hsub, Set.inter_empty]
        simp
      have hright : (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}
          (A' i ∩ {w : ℝ≥0 × E | w.1 ≤ qnn i}) = 0 := by
        have hAempty : A' i = ∅ := by
          change (if (q i : ℝ) < 0 then ∅ else A i) = ∅
          simp [hneg]
        rw [hAempty, Set.empty_inter]
        simp
      rw [hleft, hright]
      simp
    · have hqnonneg : 0 ≤ (q i : ℝ) := le_of_not_gt hneg
      have hqrat : 0 ≤ q i := by exact_mod_cast hqnonneg
      have hset : A i ∩ {w : ℝ≥0 × E | (w.1 : ℝ) ≤ (q i : ℝ)} =
          A i ∩ {w : ℝ≥0 × E | w.1 ≤ qnn i} := by
        simpa [qnn, max_eq_left hqnonneg] using
          rational_cutoff_sublevel_eq_nnreal (q i) hqrat (A i)
      have hqcoe' : (qnn i : ℝ) = (q i : ℝ) := by
        rw [hqcoe, max_eq_left hqnonneg]
      have hAeq : A' i = A i := by
        change (if (q i : ℝ) < 0 then ∅ else A i) = A i
        simp [hneg]
      rw [hqcoe', hset, hAeq]
  have hpoint (ω : Ω) (z : ℝ≥0 × E) :
      C.indicator (fun z =>
        (∏ i ∈ S, setIndicatorOne (B i)
          (if (q i : ℝ) < (z.1 : ℝ) then
            (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}
              (A i ∩ {w : ℝ≥0 × E | (w.1 : ℝ) ≤ (q i : ℝ)}) else 0)) * qmark z) z =
      C.indicator (fun z =>
        (∏ i ∈ S, setIndicatorOne (B i)
          (if (qnn i : ℝ) < (z.1 : ℝ) then
            (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}
              (A' i ∩ {w : ℝ≥0 × E | w.1 ≤ qnn i}) else 0)) * qmark z) z := by
    by_cases hz : z ∈ C
    · simp only [Set.indicator_of_mem hz]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      exact hfactor ω z i
    · simp [hz]
  have hbase := IsLaplacePRM.lintegral_predictable_strictPast_finite_count_product
    hN hNm S qnn A' hA' B hB C hC qmark hqmark
  calc
    _ = ∫⁻ ω, ∫⁻ z, C.indicator (fun z =>
          (∏ i ∈ S, setIndicatorOne (B i)
            (if (qnn i : ℝ) < (z.1 : ℝ) then
              (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}
                (A' i ∩ {w : ℝ≥0 × E | w.1 ≤ qnn i}) else 0)) * qmark z) z
          ∂N ω ∂P := by
      apply lintegral_congr_ae
      filter_upwards with ω
      apply lintegral_congr_ae
      filter_upwards with z
      exact hpoint ω z
    _ = ∫⁻ ω, ∫⁻ z, C.indicator (fun z =>
          (∏ i ∈ S, setIndicatorOne (B i)
            (if (qnn i : ℝ) < (z.1 : ℝ) then
              (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}
                (A' i ∩ {w : ℝ≥0 × E | w.1 ≤ qnn i}) else 0)) * qmark z) z
          ∂(lebesgueNNRealM.prod μ) ∂P := hbase
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards with ω
      apply lintegral_congr_ae
      filter_upwards with z
      exact (hpoint ω z).symm

theorem IsLaplacePRM.lintegral_predictable_strictPast_count_intersection
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {N : Ω → Measure (ℝ≥0 × E)}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod μ))
    (hNm : AEMeasurable N P)
    {ι : Type*} (S : Finset ι) (q : ι → ℚ)
    (A : ι → Set (ℝ≥0 × E)) (hA : ∀ i, MeasurableSet (A i))
    (B : ι → Set ℝ≥0∞) (hB : ∀ i, MeasurableSet (B i))
    (C : Set (ℝ≥0 × E)) (hC : MeasurableSet C)
    (qmark : ℝ≥0 × E → ℝ≥0∞) (hqmark : Measurable qmark) :
    ∫⁻ ω, ∫⁻ z,
      ({p : (ℝ≥0 × E) × Measure (ℝ≥0 × E) | p.1 ∈ C ∧
        ∀ i ∈ S, (if (q i : ℝ) < (p.1.1 : ℝ) then
          p.2 (A i ∩ {w : ℝ≥0 × E | (w.1 : ℝ) ≤ (q i : ℝ)}) else 0) ∈ B i}
        ).indicator (fun p => qmark p.1)
          (z, (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}) ∂N ω ∂P =
    ∫⁻ ω, ∫⁻ z,
      ({p : (ℝ≥0 × E) × Measure (ℝ≥0 × E) | p.1 ∈ C ∧
        ∀ i ∈ S, (if (q i : ℝ) < (p.1.1 : ℝ) then
          p.2 (A i ∩ {w : ℝ≥0 × E | (w.1 : ℝ) ≤ (q i : ℝ)}) else 0) ∈ B i}
        ).indicator (fun p => qmark p.1)
          (z, (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1})
      ∂(lebesgueNNRealM.prod μ) ∂P := by
  classical
  let K : Set ((ℝ≥0 × E) × Measure (ℝ≥0 × E)) := {p | p.1 ∈ C ∧
    ∀ i ∈ S, (if (q i : ℝ) < (p.1.1 : ℝ) then
      p.2 (A i ∩ {w : ℝ≥0 × E | (w.1 : ℝ) ≤ (q i : ℝ)}) else 0) ∈ B i}
  have hbase := IsLaplacePRM.lintegral_predictable_strictPast_finite_count_product_rat
    hN hNm S q A hA B hB C hC qmark hqmark
  have hpoint (ω : Ω) (z : ℝ≥0 × E) :
      K.indicator (fun p => qmark p.1)
        (z, (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}) =
      C.indicator (fun z =>
        (∏ i ∈ S, setIndicatorOne (B i)
          (if (q i : ℝ) < (z.1 : ℝ) then
            (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}
              (A i ∩ {w : ℝ≥0 × E | (w.1 : ℝ) ≤ (q i : ℝ)}) else 0)) * qmark z) z := by
    by_cases hz : z ∈ C
    · by_cases hall : ∀ i ∈ S, (if (q i : ℝ) < (z.1 : ℝ) then
          ((N ω).restrict {w : ℝ≥0 × E | w.1 < z.1})
            (A i ∩ {w : ℝ≥0 × E | (w.1 : ℝ) ≤ (q i : ℝ)}) else 0) ∈ B i
      · have hp : (z, (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}) ∈ K := by
          change z ∈ C ∧ _
          exact ⟨hz, hall⟩
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hz]
        have hprod : (∏ i ∈ S, setIndicatorOne (B i)
            (if (q i : ℝ) < (z.1 : ℝ) then
              ((N ω).restrict {w : ℝ≥0 × E | w.1 < z.1})
                (A i ∩ {w : ℝ≥0 × E | (w.1 : ℝ) ≤ (q i : ℝ)}) else 0)) = 1 := by
          rw [setIndicatorOne_finset_prod_eq]
          exact (propIndicatorOne_eq_one_iff _).mpr hall
        rw [hprod]
        simp
      · have hp : (z, (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}) ∉ K := by
          change ¬ (z ∈ C ∧ _)
          exact fun h => hall h.2
        rw [Set.indicator_of_notMem hp, Set.indicator_of_mem hz]
        have hprod : (∏ i ∈ S, setIndicatorOne (B i)
            (if (q i : ℝ) < (z.1 : ℝ) then
              ((N ω).restrict {w : ℝ≥0 × E | w.1 < z.1})
                (A i ∩ {w : ℝ≥0 × E | (w.1 : ℝ) ≤ (q i : ℝ)}) else 0)) = 0 := by
          rw [setIndicatorOne_finset_prod_eq]
          exact (propIndicatorOne_eq_zero_iff _).mpr hall
        rw [hprod]
        simp
    · have hp : (z, (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}) ∉ K := by
        change ¬ (z ∈ C ∧ _)
        exact fun h => hz h.1
      rw [Set.indicator_of_notMem hp]
      simp [hz]
  calc
    _ = ∫⁻ ω, ∫⁻ z, C.indicator (fun z =>
          (∏ i ∈ S, setIndicatorOne (B i)
            (if (q i : ℝ) < (z.1 : ℝ) then
              (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}
                (A i ∩ {w : ℝ≥0 × E | (w.1 : ℝ) ≤ (q i : ℝ)}) else 0)) * qmark z) z
          ∂N ω ∂P := by
      apply lintegral_congr_ae
      filter_upwards with ω
      apply lintegral_congr_ae
      filter_upwards with z
      exact hpoint ω z
    _ = ∫⁻ ω, ∫⁻ z, C.indicator (fun z =>
          (∏ i ∈ S, setIndicatorOne (B i)
            (if (q i : ℝ) < (z.1 : ℝ) then
              (N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}
                (A i ∩ {w : ℝ≥0 × E | (w.1 : ℝ) ≤ (q i : ℝ)}) else 0)) * qmark z) z
          ∂(lebesgueNNRealM.prod μ) ∂P := hbase
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards with ω
      apply lintegral_congr_ae
      filter_upwards with z
      exact (hpoint ω z).symm


end LISPowerLaw.Proofs.PoissonTime

end
