module

public import LISPowerLaw.Proofs.PoissonRM.GroupedLaw
public import LISPowerLaw.Proofs.PoissonRM.InfiniteCounts

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- A measurable cylinder condition on a random measure, recording one evaluation and a
measurable set of possible values. -/
structure MeasureEvalCondition (α : Type*) [MeasurableSpace α] where
  query : Set α
  query_measurable : MeasurableSet query
  values : Set ℝ≥0∞
  values_measurable : MeasurableSet values

/-- Finite intersections of measurable evaluation conditions on a measure. -/
def measureEvalCylinder {α : Type*} [MeasurableSpace α]
    (F : Finset (MeasureEvalCondition α)) : Set (Measure α) :=
  {ν | ∀ c ∈ F, ν c.query ∈ c.values}

theorem isPiSystem_range_measureEvalCylinder {α : Type*} [MeasurableSpace α] :
    IsPiSystem (Set.range (measureEvalCylinder (α := α))) := by
  classical
  intro s hs t ht _hst
  rcases hs with ⟨F, rfl⟩
  rcases ht with ⟨G, rfl⟩
  have hEq : measureEvalCylinder (F ∪ G) =
      measureEvalCylinder F ∩ measureEvalCylinder G := by
    ext ν
    simp only [measureEvalCylinder, Finset.mem_union]
    constructor
    · intro h
      constructor
      · intro c hc
        exact h c (Or.inl hc)
      · intro c hc
        exact h c (Or.inr hc)
    · rintro ⟨hF, hG⟩ c (hc | hc)
      · exact hF c hc
      · exact hG c hc
  exact ⟨F ∪ G, hEq⟩

theorem measurableSet_measureEvalCylinder {α : Type*} [MeasurableSpace α]
    (F : Finset (MeasureEvalCondition α)) : MeasurableSet (measureEvalCylinder F) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [measureEvalCylinder]
  | @insert c F hc ih =>
    have hEq : measureEvalCylinder (insert c F) =
        (fun ν : Measure α => ν c.query) ⁻¹' c.values ∩ measureEvalCylinder F := by
      ext ν
      simp [measureEvalCylinder]
    rw [hEq]
    exact (Measure.measurable_coe c.query_measurable c.values_measurable).inter ih

theorem generateFrom_range_measureEvalCylinder {α : Type*} [MeasurableSpace α] :
    MeasurableSpace.generateFrom (Set.range (measureEvalCylinder (α := α))) =
      (inferInstance : MeasurableSpace (Measure α)) := by
  classical
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro s ⟨F, rfl⟩
    exact measurableSet_measureEvalCylinder F
  · rw [Measure.instMeasurableSpace]
    apply iSup_le
    intro s
    apply iSup_le
    intro hs
    rw [borel_eq_generateFrom_isClosed, MeasurableSpace.comap_generateFrom]
    apply MeasurableSpace.generateFrom_le
    rintro t ⟨u, hu, rfl⟩
    have hu' : MeasurableSet u := hu.measurableSet
    let c : MeasureEvalCondition α := ⟨s, hs, u, hu'⟩
    have hEq : measureEvalCylinder {c} = (fun ν : Measure α => ν s) ⁻¹' u := by
      ext ν
      simp [measureEvalCylinder, c]
    exact MeasurableSpace.GenerateMeasurable.basic _ ⟨{c}, hEq⟩

/-- Restricting a measure to a fixed measurable set is measurable for the Giry sigma algebra. -/
theorem measurable_measure_restrict {α : Type*} [MeasurableSpace α]
    (B : Set α) (hB : MeasurableSet B) :
    Measurable (fun ν : Measure α => ν.restrict B) := by
  apply Measure.measurable_of_measurable_coe
  intro C hC
  have hEq : (fun ν : Measure α => ν.restrict B C) = fun ν => ν (C ∩ B) := by
    funext ν
    exact Measure.restrict_apply hC
  rw [hEq]
  exact Measure.measurable_coe (hC.inter hB)

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {N : Ω → Measure α} {P : Measure Ω} {μ : Measure α} [SigmaFinite μ]
/-- Finite arrays of restriction evaluations on disjoint blocks are independent even when some
blocks have infinite intensity. Infinite-intensity queried counts are replaced by their almost
sure value `∞`; the remaining queries lie in finite-intensity blocks. -/
theorem IsLaplacePRM.iIndepFun_restrict_apply_array_all_intensities
    (hN : IsLaplacePRM N P μ) (hNm : AEMeasurable N P) {m n : ℕ}
    (B : Fin m → Set α) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) (C : Fin m → Fin n → Set α)
    (hC : ∀ i j, MeasurableSet (C i j)) :
    iIndepFun (fun i ω j => (N ω).restrict (B i) (C i j)) P := by
  classical
  let D : Fin m → Fin n → Set α := fun i j => C i j ∩ B i
  let F : Fin m → Finset (Fin n) := fun i =>
    Finset.univ.filter fun j => μ (D i j) < ∞
  let U : Fin m → Set α := fun i => ⋃ j ∈ F i, D i j
  have hD : ∀ i j, MeasurableSet (D i j) := fun i j => (hC i j).inter (hB i)
  have hUmeas : ∀ i, MeasurableSet (U i) := by
    intro i
    exact (F i).measurableSet_biUnion (fun j _ => hD i j)
  have hUsub : ∀ i, U i ⊆ B i := by
    intro i x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨j, _, hxj⟩
    exact hxj.2
  have hUdisj : Pairwise (Function.onFun Disjoint U) := by
    intro i k hik
    exact (hdisj hik).mono (hUsub i) (hUsub k)
  have hUfinite : ∀ i, μ (U i) < ∞ := by
    intro i
    apply (measure_biUnion_finset_le (F i) (D i)).trans_lt
    rw [ENNReal.sum_lt_top]
    intro j hj
    exact (Finset.mem_filter.mp hj).2
  have hX := IsLaplacePRM.iIndepFun_restrict_apply_array_blocks hN
    U hUmeas hUdisj hUfinite C hC
  let X : Fin m → Ω → (Fin n → ℝ≥0∞) :=
    fun i ω j => (N ω).restrict (U i) (C i j)
  let V : Fin m → (Fin n → ℝ≥0∞) → (Fin n → ℝ≥0∞) := fun i x j =>
    if μ (D i j) < ∞ then x j else ∞
  have hVmeas : ∀ i, Measurable (V i) := by
    intro i
    apply measurable_pi_iff.mpr
    intro j
    by_cases hf : μ (D i j) < ∞
    · simp [V, hf]
      exact measurable_pi_apply j
    · simp [V, hf]
  have hYind : iIndepFun (fun i ω => V i (X i ω)) P :=
    hX.comp (fun i => V i) hVmeas
  have hEq : ∀ i, (fun ω j => (N ω).restrict (B i) (C i j)) =ᵐ[P]
      (fun ω j => V i (X i ω) j) := by
    intro i
    have hcoords : ∀ j, (fun ω => (N ω).restrict (B i) (C i j)) =ᵐ[P]
        (fun ω => V i (X i ω) j) := by
      intro j
      by_cases hf : μ (D i j) < ∞
      · have hjF : j ∈ F i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
        have hDsub : D i j ⊆ U i := by
          intro x hx
          exact Set.mem_iUnion₂.mpr ⟨j, hjF, hx⟩
        have hEqSets : C i j ∩ U i = D i j := by
          ext x
          simp only [Set.mem_inter_iff, D]
          constructor
          · rintro ⟨hxC, hxU⟩
            exact ⟨hxC, hUsub i hxU⟩
          · rintro ⟨hxC, hxB⟩
            exact ⟨hxC, hDsub ⟨hxC, hxB⟩⟩
        filter_upwards with ω
        have hBrestr := Measure.restrict_apply (hC i j) (μ := N ω) (s := B i)
        have hUrestr := Measure.restrict_apply (hC i j) (μ := N ω) (s := U i)
        have hVeq : V i (X i ω) j = X i ω j := by simp [V, hf]
        calc
          (N ω).restrict (B i) (C i j) = N ω (C i j ∩ B i) := hBrestr
          _ = N ω (C i j ∩ U i) := by
            congr 1
            simpa [D] using hEqSets.symm
          _ = (N ω).restrict (U i) (C i j) := hUrestr.symm
          _ = V i (X i ω) j := by simpa [X] using hVeq.symm
      · have hμD : μ (D i j) = ∞ := by
          exact top_unique (not_lt.mp hf)
        have htop := IsLaplacePRM.count_eq_top_ae_of_infinite hN hNm (hD i j) hμD
        filter_upwards [htop] with ω hω
        have hrestrict := Measure.restrict_apply (hC i j) (μ := N ω) (s := B i)
        rw [hrestrict]
        simp [V, X, hf]
        simpa [D] using hω
    filter_upwards [ae_all_iff.mpr hcoords] with ω hω
    funext j
    exact hω j
  exact (iIndepFun_congr hEq).mpr hYind

/-- Rectangular cylinder events of restrictions to disjoint measurable blocks factor without
finite-intensity assumptions. -/
theorem IsLaplacePRM.measure_inter_restrict_eval_rectangle_eq_prod_all_intensities
    (hN : IsLaplacePRM N P μ) (hNm : AEMeasurable N P) {m n : ℕ}
    (B : Fin m → Set α) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) (C : Fin m → Fin n → Set α)
    (hC : ∀ i j, MeasurableSet (C i j))
    (T : Fin m → Fin n → Set ℝ≥0∞) (hT : ∀ i j, MeasurableSet (T i j)) :
    P (⋂ i ∈ (Finset.univ : Finset (Fin m)),
      (fun ω j => (N ω).restrict (B i) (C i j)) ⁻¹' {x | ∀ j, x j ∈ T i j}) =
      ∏ i ∈ (Finset.univ : Finset (Fin m)),
        P ((fun ω j => (N ω).restrict (B i) (C i j)) ⁻¹'
          {x | ∀ j, x j ∈ T i j}) := by
  let X : Fin m → Ω → (Fin n → ℝ≥0∞) := fun i ω j => (N ω).restrict (B i) (C i j)
  let S : Fin m → Set (Fin n → ℝ≥0∞) := fun i => {x | ∀ j, x j ∈ T i j}
  have hX := IsLaplacePRM.iIndepFun_restrict_apply_array_all_intensities
    hN hNm B hB hdisj C hC
  have hS : ∀ i, MeasurableSet (S i) := by
    intro i
    exact MeasurableSet.univ_pi' (hT i)
  have hFormula := hX.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun i => S i) (fun i _ => hS i)
  simpa [X, S] using hFormula

/-- Every finite family of evaluation cylinders of restrictions to disjoint blocks factors. -/
theorem IsLaplacePRM.measure_inter_restrict_cylinders_eq_prod
    (hN : IsLaplacePRM N P μ) (hNm : AEMeasurable N P) {m : ℕ}
    (B : Fin m → Set α) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B))
    (F : Fin m → Finset (MeasureEvalCondition α)) :
    P (⋂ i ∈ (Finset.univ : Finset (Fin m)),
      (fun ω => (N ω).restrict (B i)) ⁻¹' measureEvalCylinder (F i)) =
      ∏ i ∈ (Finset.univ : Finset (Fin m)),
        P ((fun ω => (N ω).restrict (B i)) ⁻¹' measureEvalCylinder (F i)) := by
  classical
  let κ := Σ i : Fin m, {c : MeasureEvalCondition α // c ∈ F i}
  let e : Fin (Fintype.card κ) ≃ κ := Fintype.equivFin κ |>.symm
  let C : Fin m → Fin (Fintype.card κ) → Set α := fun i j =>
    if h : (e j).1 = i then (e j).2.1.query else ∅
  let T : Fin m → Fin (Fintype.card κ) → Set ℝ≥0∞ := fun i j =>
    if h : (e j).1 = i then (e j).2.1.values else Set.univ
  have hC : ∀ i j, MeasurableSet (C i j) := by
    intro i j
    dsimp [C]
    split_ifs with h
    · exact (e j).2.1.query_measurable
    · exact MeasurableSet.empty
  have hT : ∀ i j, MeasurableSet (T i j) := by
    intro i j
    dsimp [T]
    split_ifs with h
    · exact (e j).2.1.values_measurable
    · exact MeasurableSet.univ
  have hrow : ∀ i, (fun ω => (N ω).restrict (B i)) ⁻¹'
      measureEvalCylinder (F i) =
        {ω | ∀ j, ((N ω).restrict (B i)) (C i j) ∈ T i j} := by
    intro i
    ext ω
    simp only [Set.mem_preimage, measureEvalCylinder, Set.mem_ofPred_eq]
    constructor
    · intro h j
      by_cases hj : (e j).1 = i
      · have hmem : (e j).2.1 ∈ F i := by simpa [hj] using (e j).2.2
        simpa [C, T, hj] using h (e j).2.1 hmem
      · simp [C, T, hj]
    · intro h c hc
      let k : κ := ⟨i, ⟨c, hc⟩⟩
      let j : Fin (Fintype.card κ) := e.symm k
      have hj : e j = k := e.apply_symm_apply k
      have hval := h j
      have hji : (e j).1 = i := congrArg Sigma.fst hj
      simp only [C, T] at hval
      rw [hj] at hval
      simpa [C, T, j, k, hji] using hval
  have hrow' : ∀ i,
      (fun ω j => ((N ω).restrict (B i)) (C i j)) ⁻¹'
          {x | ∀ j, x j ∈ T i j} =
        (fun ω => (N ω).restrict (B i)) ⁻¹' measureEvalCylinder (F i) := by
    intro i
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact (Set.ext_iff.mp (hrow i) ω).symm
  have hrect := IsLaplacePRM.measure_inter_restrict_eval_rectangle_eq_prod_all_intensities
    hN hNm B hB hdisj C hC T hT
  simpa only [hrow'] using hrect

set_option linter.style.haveILetI false in
/-- Independence of finitely many restrictions follows from cylinder factorization and uniqueness
of finite measures on a generating π-system. -/
theorem IsLaplacePRM.iIndepFun_restrict_fin
    (hN : IsLaplacePRM N P μ) (hNm : AEMeasurable N P) {m : ℕ}
    (B : Fin m → Set α) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) :
    iIndepFun (fun i ω => (N ω).restrict (B i)) P := by
  classical
  letI : IsProbabilityMeasure P := hN.1
  let X : Fin m → Ω → Measure α := fun i ω => (N ω).restrict (B i)
  have hX : ∀ i, AEMeasurable (X i) P := by
    intro i
    refine ⟨fun ω => (hNm.mk N ω).restrict (B i),
      (measurable_measure_restrict (B i) (hB i)).comp hNm.measurable_mk, ?_⟩
    exact hNm.ae_eq_mk.fun_comp (fun ν : Measure α => ν.restrict (B i))
  let ν : Fin m → Measure (Measure α) := fun i => P.map (X i)
  let Cgen : Set (Set (Measure α)) := Set.range (measureEvalCylinder (α := α))
  have hgen : ∀ i : Fin m, MeasurableSpace.generateFrom Cgen =
      (inferInstance : MeasurableSpace (Measure α)) :=
    fun _ => generateFrom_range_measureEvalCylinder
  have hpi : IsPiSystem Cgen := isPiSystem_range_measureEvalCylinder
  have hspan : ∀ i, (ν i).FiniteSpanningSetsIn Cgen := by
    intro i
    letI : IsProbabilityMeasure (ν i) := by
      dsimp [ν]
      infer_instance
    refine ⟨fun _ => Set.univ, ?_, ?_, ?_⟩
    · intro k
      exact ⟨∅, by ext x; simp [measureEvalCylinder]⟩
    · intro k
      exact lt_top_iff_ne_top.mpr (measure_ne_top _ _)
    · ext x
      simp
  let Y : Ω → (i : Fin m) → Measure α := fun ω i => X i ω
  have hY : AEMeasurable Y P := aemeasurable_pi_iff.mpr hX
  have hrect : ∀ (s : ∀ i : Fin m, Set (Measure α)),
      (∀ i, s i ∈ Cgen) →
      (P.map Y) (Set.pi Set.univ s) = ∏ i, ν i (s i) := by
    intro s hs
    choose F hF using hs
    have hsm : ∀ i, MeasurableSet (s i) := by
      intro i
      rw [← hF i]
      exact measurableSet_measureEvalCylinder (F i)
    have hmap : ∀ i, ν i (s i) = P ((X i) ⁻¹' s i) := by
      intro i
      rw [Measure.map_apply_of_aemeasurable (hX i) (hsm i)]
    have hpre : Y ⁻¹' Set.pi Set.univ s =
        ⋂ i ∈ (Finset.univ : Finset (Fin m)), (X i) ⁻¹' s i := by
      ext ω
      simp [Set.mem_preimage, Set.mem_pi, Set.mem_iInter, Y]
    rw [Measure.map_apply_of_aemeasurable hY (MeasurableSet.univ_pi hsm), hpre]
    have hCyl := IsLaplacePRM.measure_inter_restrict_cylinders_eq_prod
      hN hNm B hB hdisj F
    calc
      P (⋂ i ∈ (Finset.univ : Finset (Fin m)), (X i) ⁻¹' s i) =
          P (⋂ i ∈ (Finset.univ : Finset (Fin m)),
            (fun ω => (N ω).restrict (B i)) ⁻¹' measureEvalCylinder (F i)) := by
        congr 1
        ext ω
        simp [hF, X]
      _ = ∏ i ∈ (Finset.univ : Finset (Fin m)),
          P ((fun ω => (N ω).restrict (B i)) ⁻¹' measureEvalCylinder (F i)) := hCyl
      _ = ∏ i, ν i (s i) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [hF i]
        exact (hmap i).symm
  have hlaw : Measure.pi ν = P.map Y :=
    Measure.pi_eq_generateFrom hgen (fun _ => hpi) hspan hrect
  exact (iIndepFun_iff_map_fun_eq_pi_map hX).2 hlaw.symm

end LISPowerLaw.Proofs.PoissonRM

end
