module

public import LISPowerLaw.Proofs.PoissonRM.Restrict
public import LISPowerLaw.Proofs.TaggedPRM.TaggedRestrictions
public import LISPowerLaw.Proofs.TaggedPRM.MarkedProcessMeasurability
public import LISPowerLaw.Proofs.TaggedPRM.FirstTimeMeasurability

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- The selected and killing restrictions of the marked PRM are independent. -/
theorem tagged_selected_killing_restrictions_independent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign))}
    (p : I)
    (hN : IsLaplacePRM N P
      (lebesgueNNReal.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p))))
    (hNm : AEMeasurable N P) :
    IndepFun
      (fun ω => (N ω).restrict
        {z | (z.2.1 : ℝ) ≤ Real.log 2 ∨ z.2.2 = Sign.plus})
      (fun ω => (N ω).restrict
        {z | Real.log 2 < (z.2.1 : ℝ) ∧ z.2.2 = Sign.minus}) P := by
  let B : Fin 2 → Set (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)) := fun i =>
    if i = 0 then {z | (z.2.1 : ℝ) ≤ Real.log 2 ∨ z.2.2 = Sign.plus}
    else {z | Real.log 2 < (z.2.1 : ℝ) ∧ z.2.2 = Sign.minus}
  have hB : ∀ i, MeasurableSet (B i) := by
    intro i
    by_cases hi : i = 0
    · subst i
      simp only [B, ↓reduceIte]
      exact (measurableSet_le
        (measurable_subtypeVal.comp (measurable_fst.comp measurable_snd)) measurable_const).union
        ((measurableSet_singleton Sign.plus).preimage (measurable_snd.comp measurable_snd))
    · simp only [B, hi, ↓reduceIte]
      exact (measurableSet_lt measurable_const
        (measurable_subtypeVal.comp (measurable_fst.comp measurable_snd))).inter
        ((measurableSet_singleton Sign.minus).preimage (measurable_snd.comp measurable_snd))
  have hcross : Disjoint (B 0) (B 1) := by
    rw [Set.disjoint_left]
    intro z hz0 hz1
    simp only [B, ↓reduceIte] at hz0 hz1
    rcases hz0 with hsmall | hplus
    · exact (not_lt_of_ge hsmall) hz1.1
    · cases hplus.symm.trans hz1.2
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change Disjoint (B 0) (B 1)
      exact hcross
    · change Disjoint (B 1) (B 0)
      exact hcross.symm
    · exact (hij rfl).elim
  have hInd := LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.iIndepFun_restrict
    hN hNm B hB hdisj
  have h01 := hInd.indepFun (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  simpa [B, Function.onFun] using h01

/-- The selected and killing marked size-sum paths are independent. -/
theorem tagged_selected_killing_sums_independent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign))}
    (p : I)
    (hN : IsLaplacePRM N P
      (lebesgueNNReal.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p))))
    (hNm : AEMeasurable N P) :
    IndepFun
      (fun ω u => (markedJumpSum (N ω)
        {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal)
      (fun ω u => (markedJumpSum (N ω)
        {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} u).toReal) P := by
  let A : Set (Set.Ioi (0 : ℝ) × Sign) :=
    {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus}
  let C : Set (Set.Ioi (0 : ℝ) × Sign) :=
    {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}
  let F : Measure (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)) → (ℝ≥0 → ℝ) :=
    fun m u => (markedJumpSum m Set.univ u).toReal
  have hF : Measurable F := measurable_markedJumpSumPath
  have hRestr := tagged_selected_killing_restrictions_independent p hN hNm
  have hMaps := IndepFun.comp hRestr hF hF
  have hLeft : (fun ω => F ((N ω).restrict
      {z | (z.2.1 : ℝ) ≤ Real.log 2 ∨ z.2.2 = Sign.plus})) =
      fun ω u => (markedJumpSum (N ω)
        {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal := by
    funext ω u
    dsimp [F]
    exact congrArg ENNReal.toReal (markedJumpSum_restrict_marks (N ω)
      {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u)
  have hRight : (fun ω => F ((N ω).restrict
      {z | Real.log 2 < (z.2.1 : ℝ) ∧ z.2.2 = Sign.minus})) =
      fun ω u => (markedJumpSum (N ω)
        {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} u).toReal := by
    funext ω u
    dsimp [F]
    exact congrArg ENNReal.toReal (markedJumpSum_restrict_marks (N ω)
      {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus} u)
  exact hMaps.congr (Filter.Eventually.of_forall fun ω => congrFun hLeft ω)
    (Filter.Eventually.of_forall fun ω => congrFun hRight ω)

/-- The killing first time and selected marked size-sum path are independent. -/
theorem tagged_killingFirstTime_selected_sums_independent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign))}
    (p : I)
    (hN : IsLaplacePRM N P
      (lebesgueNNReal.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p))))
    (hNm : AEMeasurable N P) :
    IndepFun
      (fun ω => markedFirstTime (N ω)
        {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus})
      (fun ω u => (markedJumpSum (N ω)
        {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal) P := by
  let K : Set (Set.Ioi (0 : ℝ) × Sign) :=
    {y | Real.log 2 < (y.1 : ℝ) ∧ y.2 = Sign.minus}
  let S : Set (Set.Ioi (0 : ℝ) × Sign) :=
    {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus}
  let R : Fin 2 → Set (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)) := fun i =>
    if i = 0 then {z | z.2 ∈ K} else {z | z.2 ∈ S}
  have hK : MeasurableSet K := by
    exact (measurableSet_lt measurable_const
      (measurable_subtypeVal.comp measurable_fst)).inter
      ((measurableSet_singleton Sign.minus).preimage measurable_snd)
  have hS : MeasurableSet S := by
    exact (measurableSet_le (measurable_subtypeVal.comp measurable_fst) measurable_const).union
      ((measurableSet_singleton Sign.plus).preimage measurable_snd)
  have hR : ∀ i, MeasurableSet (R i) := by
    intro i
    by_cases hi : i = 0
    · subst i
      simp only [R, ↓reduceIte]
      exact hK.preimage measurable_snd
    · simp only [R, hi, ↓reduceIte]
      exact hS.preimage measurable_snd
  have hdisj : Pairwise (Function.onFun Disjoint R) := by
    have hcross : Disjoint (R 0) (R 1) := by
      rw [Set.disjoint_left]
      intro z hzK hzS
      simp only [R, ↓reduceIte] at hzK hzS
      rcases hzS with hzsmall | hzplus
      · exact (not_lt_of_ge hzsmall) hzK.1
      · cases hzplus.symm.trans hzK.2
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change Disjoint (R 0) (R 1)
      exact hcross
    · change Disjoint (R 1) (R 0)
      exact hcross.symm
    · exact (hij rfl).elim
  have hRestr := LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.iIndepFun_restrict
    hN hNm R hR hdisj
  have hInd := hRestr.indepFun (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  let NK : Ω → Measure (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)) :=
    fun ω => (N ω).restrict {z | z.2 ∈ K}
  let NS : Ω → Measure (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)) :=
    fun ω => (N ω).restrict {z | z.2 ∈ S}
  have hNKmeas : AEMeasurable NK P :=
    LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.aemeasurable_restrict hNm
      (hK.preimage measurable_snd)
  have hNSmeas : AEMeasurable NS P :=
    LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.aemeasurable_restrict hNm
      (hS.preimage measurable_snd)
  have hG : AEMeasurable
      (fun m : Measure (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)) => markedFirstTime m Set.univ)
      (P.map NK) := by
    exact aemeasurable_markedFirstTime_of_aemeasurable_measure
      (P := P.map NK) id measurable_id.aemeasurable Set.univ MeasurableSet.univ
  have hF : AEMeasurable
      (fun m : Measure (ℝ≥0 × (Set.Ioi (0 : ℝ) × Sign)) =>
        fun u => (markedJumpSum m Set.univ u).toReal) (P.map NS) :=
    measurable_markedJumpSumPath.aemeasurable
  have hComp := hInd.comp₀ hNKmeas hNSmeas hG hF
  have hLeft : (fun ω => markedFirstTime (NK ω) Set.univ) =
      fun ω => markedFirstTime (N ω) K := by
    funext ω
    exact markedFirstTime_restrict_marks (N ω) K
  have hRight : (fun ω u => (markedJumpSum (NS ω) Set.univ u).toReal) =
      fun ω u => (markedJumpSum (N ω) S u).toReal := by
    funext ω u
    exact congrArg ENNReal.toReal (markedJumpSum_restrict_marks (N ω) S u)
  have hComp' := hComp.congr
    (Filter.Eventually.of_forall fun ω => congrFun hLeft ω)
    (Filter.Eventually.of_forall fun ω => congrFun hRight ω)
  simpa only [NK, NS, K, S, R, Function.onFun] using hComp'

end LISPowerLaw.Proofs.TaggedPRM

end
