module

public import LISPowerLaw.Proofs.PoissonTime.PastRestriction

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonTime

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

noncomputable def setIndicatorOne {α : Type*} (B : Set α) (x : α) : ℝ≥0∞ :=
  by classical exact if x ∈ B then 1 else 0

theorem measurable_past_count_cylinder
    {E ι : Type*} [MeasurableSpace E]
    (a : ℝ≥0) (S : Finset ι)
    (A : ι → Set (ℝ≥0 × E)) (hA : ∀ i, MeasurableSet (A i))
    (B : ι → Set ℝ≥0∞) (hB : ∀ i, MeasurableSet (B i)) :
    Measurable (fun m : Measure (ℝ≥0 × E) =>
      ∏ i ∈ S, setIndicatorOne (B i)
        ((m.restrict {w : ℝ≥0 × E | w.1 ≤ a})
          (A i ∩ {w : ℝ≥0 × E | w.1 ≤ a}))) := by
  classical
  let pastSet : Set (ℝ≥0 × E) := {w : ℝ≥0 × E | w.1 ≤ a}
  let D : ι → Set (ℝ≥0 × E) := fun i => A i ∩ pastSet
  have hD (i : ι) : MeasurableSet (D i) := (hA i).inter
    (measurableSet_le measurable_fst measurable_const)
  have hEval (i : ι) : Measurable (fun m : Measure (ℝ≥0 × E) =>
      (m.restrict pastSet) (D i)) := by
    have heq : (fun m : Measure (ℝ≥0 × E) => (m.restrict pastSet) (D i)) =
        fun m => m (D i) := by
      funext m
      rw [Measure.restrict_apply (hD i)]
      congr 1
      ext z
      simp [D, pastSet]
    rw [heq]
    exact Measure.measurable_coe (hD i)
  have hterm (i : ι) : Measurable (fun m : Measure (ℝ≥0 × E) =>
      setIndicatorOne (B i) ((m.restrict pastSet) (D i))) := by
    dsimp [setIndicatorOne]
    exact Measurable.ite ((hB i).preimage (hEval i)) measurable_one measurable_zero
  simpa [pastSet, D] using S.measurable_prod fun i hi => hterm i
theorem lintegral_past_function_mul_of_step_compensation
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {M : Ω → Measure (ℝ≥0 × E)} {ν : Measure (ℝ≥0 × E)}
    (a : ℝ≥0) (C : Set (ℝ≥0 × E))
    (hdisj : Disjoint {w : ℝ≥0 × E | w.1 ≤ a} C)
    (H : Measure (ℝ≥0 × E) → ℝ≥0∞)
    (q : ℝ≥0 × E → ℝ≥0∞)
    (hstep : ∫⁻ ω, ∫⁻ z, C.indicator
      (fun z => H ((M ω).restrict {w : ℝ≥0 × E | w.1 ≤ a}) * q z) z
        ∂M ω ∂P =
      ∫⁻ ω, ∫⁻ z, C.indicator
      (fun z => H ((M ω).restrict {w : ℝ≥0 × E | w.1 ≤ a}) * q z) z
        ∂ν ∂P) :
    ∫⁻ ω, ∫⁻ z, C.indicator
      (fun z => H (((M ω).restrict
        {w : ℝ≥0 × E | w.1 < z.1}).restrict
        {w : ℝ≥0 × E | w.1 ≤ a}) * q z) z ∂M ω ∂P =
    ∫⁻ ω, ∫⁻ z, C.indicator
      (fun z => H (((M ω).restrict
        {w : ℝ≥0 × E | w.1 < z.1}).restrict
        {w : ℝ≥0 × E | w.1 ≤ a}) * q z) z ∂ν ∂P := by
  let pastSet : Set (ℝ≥0 × E) := {w : ℝ≥0 × E | w.1 ≤ a}
  have hpast (m : Measure (ℝ≥0 × E)) (z : ℝ≥0 × E) (haz : a < z.1) :
      (m.restrict {w : ℝ≥0 × E | w.1 < z.1}).restrict pastSet =
        m.restrict pastSet :=
    Measure.restrict_restrict_Iic_eq_past m a z.1 haz
  have hzC {z : ℝ≥0 × E} (hz : z ∈ C) : a < z.1 := by
    have hnI : z ∉ pastSet := (Set.disjoint_right.mp hdisj) hz
    exact lt_of_not_ge (by simpa [pastSet] using hnI)
  have hleft : ∫⁻ ω, ∫⁻ z, C.indicator
      (fun z => H (((M ω).restrict
        {w : ℝ≥0 × E | w.1 < z.1}).restrict pastSet) * q z) z ∂M ω ∂P =
    ∫⁻ ω, ∫⁻ z, C.indicator
      (fun z => H ((M ω).restrict pastSet) * q z) z ∂M ω ∂P := by
    apply lintegral_congr_ae
    filter_upwards with ω
    apply lintegral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ C
    · simpa [hz, pastSet] using congrArg (fun v => v * q z)
        (congrArg H (hpast (M ω) z (hzC hz)))
    · simp [hz]
  have hright : ∫⁻ ω, ∫⁻ z, C.indicator
      (fun z => H (((M ω).restrict
        {w : ℝ≥0 × E | w.1 < z.1}).restrict pastSet) * q z) z ∂ν ∂P =
    ∫⁻ ω, ∫⁻ z, C.indicator
      (fun z => H ((M ω).restrict pastSet) * q z) z ∂ν ∂P := by
    apply lintegral_congr_ae
    filter_upwards with ω
    apply lintegral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ C
    · simpa [hz, pastSet] using congrArg (fun v => v * q z)
        (congrArg H (hpast (M ω) z (hzC hz)))
    · simp [hz]
  rw [hleft, hright]
  simpa [pastSet] using hstep
theorem lintegral_past_count_event_of_step_compensation
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {M : Ω → Measure (ℝ≥0 × E)} {ν : Measure (ℝ≥0 × E)}
    (a : ℝ≥0) (A : Set (ℝ≥0 × E)) (hA : MeasurableSet A)
    (C : Set (ℝ≥0 × E))
    (hdisj : Disjoint {w : ℝ≥0 × E | w.1 ≤ a} C)
    (B : Set ℝ≥0∞) (hB : MeasurableSet B)
    (hstep : ∫⁻ ω, ∫⁻ z, C.indicator
      (fun _ => setIndicatorOne B ((M ω).restrict
        {w : ℝ≥0 × E | w.1 ≤ a} A)) z
        ∂M ω ∂P =
      ∫⁻ ω, ∫⁻ z, C.indicator
      (fun _ => setIndicatorOne B ((M ω).restrict
        {w : ℝ≥0 × E | w.1 ≤ a} A)) z
        ∂ν ∂P) :
    ∫⁻ ω, ∫⁻ z, C.indicator
      (fun z => setIndicatorOne B ((M ω).restrict {w : ℝ≥0 × E | w.1 < z.1}
        (A ∩ {w : ℝ≥0 × E | w.1 ≤ a}))) z ∂M ω ∂P =
    ∫⁻ ω, ∫⁻ z, C.indicator
      (fun z => setIndicatorOne B ((M ω).restrict {w : ℝ≥0 × E | w.1 < z.1}
        (A ∩ {w : ℝ≥0 × E | w.1 ≤ a}))) z ∂ν ∂P := by
  classical
  let pastSet : Set (ℝ≥0 × E) := {w : ℝ≥0 × E | w.1 ≤ a}
  let D : Set (ℝ≥0 × E) := A ∩ pastSet
  let H : Measure (ℝ≥0 × E) → ℝ≥0∞ := fun m => setIndicatorOne B (m A)
  have hI : MeasurableSet pastSet := measurableSet_le measurable_fst measurable_const
  have hD : MeasurableSet D := hA.inter hI
  have hEval : Measurable (fun m : Measure (ℝ≥0 × E) => (m.restrict pastSet) A) := by
    have heq : (fun m : Measure (ℝ≥0 × E) => (m.restrict pastSet) A) =
        fun m => m D := by
      funext m
      rw [Measure.restrict_apply hA]
    rw [heq]
    exact Measure.measurable_coe hD
  have hH : Measurable (fun m : Measure (ℝ≥0 × E) => H (m.restrict pastSet)) := by
    dsimp [H, setIndicatorOne]
    exact Measurable.ite (hB.preimage hEval) measurable_one measurable_zero
  have hpast (m : Measure (ℝ≥0 × E)) (z : ℝ≥0 × E) (haz : a < z.1) :
      (m.restrict {w : ℝ≥0 × E | w.1 < z.1}) D = (m.restrict pastSet) A := by
    calc
      (m.restrict {w : ℝ≥0 × E | w.1 < z.1}) D =
          ((m.restrict {w : ℝ≥0 × E | w.1 < z.1}).restrict pastSet) A := by
            symm
            rw [Measure.restrict_apply hA]
      _ = (m.restrict pastSet) A := by
        exact congrArg (fun ξ : Measure (ℝ≥0 × E) => ξ A)
          (Measure.restrict_restrict_Iic_eq_past m a z.1 haz)
  have hzC {z : ℝ≥0 × E} (hz : z ∈ C) : a < z.1 := by
    have hnI : z ∉ pastSet := (Set.disjoint_right.mp hdisj) hz
    exact lt_of_not_ge (by simpa [pastSet] using hnI)
  have hleft : ∫⁻ ω, ∫⁻ z, C.indicator
      (fun z => setIndicatorOne B ((M ω).restrict
        {w : ℝ≥0 × E | w.1 < z.1} D)) z ∂M ω ∂P =
    ∫⁻ ω, ∫⁻ z, C.indicator
      (fun z => H ((M ω).restrict pastSet) * (1 : ℝ≥0∞)) z ∂M ω ∂P := by
    apply lintegral_congr_ae
    filter_upwards with ω
    apply lintegral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ C
    · simp [hz, H, setIndicatorOne, hpast (M ω) z (hzC hz)]
    · simp [hz]
  have hright : ∫⁻ ω, ∫⁻ z, C.indicator
      (fun z => setIndicatorOne B ((M ω).restrict
        {w : ℝ≥0 × E | w.1 < z.1} D)) z ∂ν ∂P =
    ∫⁻ ω, ∫⁻ z, C.indicator
      (fun z => H ((M ω).restrict pastSet) * (1 : ℝ≥0∞)) z ∂ν ∂P := by
    apply lintegral_congr_ae
    filter_upwards with ω
    apply lintegral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ C
    · simp [hz, H, setIndicatorOne, hpast (M ω) z (hzC hz)]
    · simp [hz]
  rw [hleft, hright]
  simpa [H, pastSet, setIndicatorOne] using hstep

end LISPowerLaw.Proofs.PoissonTime

end
