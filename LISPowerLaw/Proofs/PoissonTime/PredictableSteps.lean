module

public import LISPowerLaw.Proofs.PoissonRM.Moments
public import LISPowerLaw.Proofs.PoissonTime.PastRestriction
public import LISPowerLaw.Proofs.PoissonTime.PastCountEvent
public import LISPowerLaw.Proofs.PoissonTime.Stationarity

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonTime

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal
theorem IsLaplacePRM.lintegral_predictable_time_independent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {N : Ω → Measure E} (hN : IsLaplacePRM N P μ) (hNm : AEMeasurable N P)
    (g : E → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ _ω, ∫⁻ z, g z ∂N _ω ∂P = ∫⁻ _ω, ∫⁻ z, g z ∂μ ∂P := by
  rw [LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.lintegral_lintegral hN hNm g hg]
  simp [hN.1.measure_univ]

theorem IsLaplacePRM.lintegral_predictable_past_step
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {N : Ω → Measure (ℝ≥0 × E)}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod μ))
    (hNm : AEMeasurable N P)
    (a : ℝ≥0) (C : Set (ℝ≥0 × E)) (hC : MeasurableSet C)
    (hdisj : Disjoint {w : ℝ≥0 × E | w.1 ≤ a} C)
    (q : ℝ≥0 × E → ℝ≥0∞) (hq : Measurable q)
    (H : Measure (ℝ≥0 × E) → ℝ≥0∞)
    (hH : Measurable (fun m : Measure (ℝ≥0 × E) =>
      H (m.restrict {w : ℝ≥0 × E | w.1 ≤ a}))) :
    ∫⁻ ω, ∫⁻ z, C.indicator
        (fun z => H ((N ω).restrict {w : ℝ≥0 × E | w.1 ≤ a}) * q z) z ∂N ω ∂P =
      ∫⁻ ω, ∫⁻ z, C.indicator
        (fun z => H ((N ω).restrict {w : ℝ≥0 × E | w.1 ≤ a}) * q z) z
          ∂(lebesgueNNRealM.prod μ) ∂P := by
  classical
  let C₀ : Set (ℝ≥0 × E) := {w | w.1 ≤ a}
  let C₁ : Set (ℝ≥0 × E) := C
  let sets : Fin 2 → Set (ℝ≥0 × E) := fun i => if i = 0 then C₀ else C₁
  let K : Measure (ℝ≥0 × E) → ℝ≥0∞ := fun m => ∫⁻ z, q z ∂m
  let X : Ω → ℝ≥0∞ := fun ω => H ((N ω).restrict C₀)
  let Y : Ω → ℝ≥0∞ := fun ω => K ((N ω).restrict C₁)
  have hC₀ : MeasurableSet C₀ := measurableSet_le measurable_fst measurable_const
  have hC₁ : MeasurableSet C₁ := hC
  have hsets : ∀ i, MeasurableSet (sets i) := by
    intro i
    fin_cases i <;> simp [sets, C₀, C₁, hC₀, hC₁]
  have hpairwise : Pairwise (Function.onFun Disjoint sets) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [sets] at * <;>
      first | exact hdisj | exact hdisj.symm | exact False.elim (hij rfl)
  have hR := LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.iIndepFun_restrict
    hN hNm sets hsets hpairwise
  have hKmeas : Measurable K := by
    dsimp [K]
    exact Measure.measurable_lintegral hq
  have hKrestrict (m : Measure (ℝ≥0 × E)) :
      K (m.restrict C₁) = ∫⁻ z, C₁.indicator q z ∂m := by
    dsimp [K]
    calc
      ∫⁻ z, q z ∂m.restrict C₁ = ∫⁻ z in C₁, q z ∂m := rfl
      _ = ∫⁻ z, C₁.indicator q z ∂m := (lintegral_indicator hC₁ q).symm
  have hdouble (m : Measure (ℝ≥0 × E)) :
      (m.restrict C₀).restrict C₀ = m.restrict C₀ := by
    rw [Measure.restrict_restrict hC₀]
    congr 1
    ext z
    simp
  have hXcomp :
      (fun ω => H (((N ω).restrict C₀).restrict C₀)) = X := by
    funext ω
    simp [X, hdouble]
  have hYcomp :
      (fun ω => K ((N ω).restrict C₁)) =
        fun ω => ∫⁻ z, C₁.indicator q z ∂N ω := by
    funext ω
    exact hKrestrict (N ω)
  have hF : ∀ i : Fin 2, Measurable (fun m : Measure (ℝ≥0 × E) =>
      if i = 0 then H (m.restrict C₀) else K m) := by
    intro i
    fin_cases i
    · simpa [C₀] using hH
    · exact hKmeas
  have hcomp := hR.comp (fun i => fun m => if i = 0 then H (m.restrict C₀) else K m) hF
  have hXY : X ⟂ᵢ[P] Y := by
    have h01 := hcomp.indepFun (i := 0) (j := 1) (by decide)
    change (fun ω => H (((N ω).restrict C₀).restrict C₀)) ⟂ᵢ[P]
      (fun ω => K ((N ω).restrict C₁)) at h01
    rw [hXcomp] at h01
    exact h01
  have hKmean : ∫⁻ ω, Y ω ∂P = ∫⁻ z, C₁.indicator q z ∂(lebesgueNNRealM.prod μ) := by
    rw [← LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.lintegral_lintegral hN hNm
      (C₁.indicator q) (hq.indicator hC₁)]
    apply lintegral_congr_ae
    filter_upwards with ω
    exact hKrestrict (N ω)
  have hHmean : ∫⁻ ω, X ω ∂P = ∫⁻ ω, H ((N ω).restrict C₀) ∂P := rfl
  have hOuter : ∫⁻ ω, X ω * Y ω ∂P =
      (∫⁻ ω, X ω ∂P) * ∫⁻ ω, Y ω ∂P :=
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'
      (hH.comp_aemeasurable hNm)
      (hKmeas.comp_aemeasurable
        (LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.aemeasurable_restrict hNm hC₁)) hXY
  have hLeft : ∫⁻ ω, ∫⁻ z,
      C₁.indicator (fun z => X ω * q z) z ∂N ω ∂P =
      ∫⁻ ω, X ω * Y ω ∂P := by
    apply lintegral_congr_ae
    filter_upwards with ω
    have hfunc : (fun z => C₁.indicator (fun z => X ω * q z) z) =
        fun z => X ω * C₁.indicator q z := by
      funext z
      by_cases hz : z ∈ C₁ <;> simp [hz]
    rw [hfunc, lintegral_const_mul _ (hq.indicator hC₁)]
    exact congrArg (fun v => X ω * v) (hKrestrict (N ω)).symm
  have hRight : ∫⁻ ω, ∫⁻ z,
      C₁.indicator (fun z => X ω * q z) z
        ∂(lebesgueNNRealM.prod μ) ∂P =
      (∫⁻ ω, X ω ∂P) * ∫⁻ z, C₁.indicator q z ∂(lebesgueNNRealM.prod μ) := by
    calc
      _ = ∫⁻ ω, X ω * (∫⁻ z, C₁.indicator q z ∂(lebesgueNNRealM.prod μ)) ∂P := by
        apply lintegral_congr_ae
        filter_upwards with ω
        have hfunc : (fun z => C₁.indicator (fun z => X ω * q z) z) =
            fun z => X ω * C₁.indicator q z := by
          funext z
          by_cases hz : z ∈ C₁ <;> simp [hz]
        rw [hfunc, lintegral_const_mul _ (hq.indicator hC₁)]
      _ = _ := lintegral_mul_const'' _ (hH.comp_aemeasurable hNm)
  rw [hLeft, hRight, hOuter, hKmean, ← hHmean]
theorem IsLaplacePRM.lintegral_predictable_strictPast_count_cylinder
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {N : Ω → Measure (ℝ≥0 × E)}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod μ))
    (hNm : AEMeasurable N P)
    (a : ℝ≥0) {ι : Type*} (S : Finset ι)
    (A : ι → Set (ℝ≥0 × E)) (hA : ∀ i, MeasurableSet (A i))
    (B : ι → Set ℝ≥0∞) (hB : ∀ i, MeasurableSet (B i))
    (C : Set (ℝ≥0 × E)) (hC : MeasurableSet C)
    (hdisj : Disjoint {w : ℝ≥0 × E | w.1 ≤ a} C)
    (q : ℝ≥0 × E → ℝ≥0∞) (hq : Measurable q) :
    let pastSet : Set (ℝ≥0 × E) := {w : ℝ≥0 × E | w.1 ≤ a}
    let D : ι → Set (ℝ≥0 × E) := fun i => A i ∩ pastSet
    ∫⁻ ω, ∫⁻ z, C.indicator
      (fun z => (∏ i ∈ S, setIndicatorOne (B i)
        (((N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}).restrict pastSet (D i))) * q z) z
      ∂N ω ∂P =
    ∫⁻ ω, ∫⁻ z, C.indicator
      (fun z => (∏ i ∈ S, setIndicatorOne (B i)
        (((N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}).restrict pastSet (D i))) * q z) z
      ∂(lebesgueNNRealM.prod μ) ∂P := by
  classical
  let pastSet : Set (ℝ≥0 × E) := {w : ℝ≥0 × E | w.1 ≤ a}
  let D : ι → Set (ℝ≥0 × E) := fun i => A i ∩ pastSet
  let H : Measure (ℝ≥0 × E) → ℝ≥0∞ := fun m =>
    ∏ i ∈ S, setIndicatorOne (B i) (m (D i))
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
  have hH : Measurable (fun m : Measure (ℝ≥0 × E) => H (m.restrict pastSet)) := by
    dsimp [H]
    exact S.measurable_prod fun i hi => hterm i
  have hstep := IsLaplacePRM.lintegral_predictable_past_step hN hNm a C hC hdisj
    q hq H hH
  exact lintegral_past_function_mul_of_step_compensation a C hdisj H q hstep

theorem IsLaplacePRM.lintegral_predictable_threshold_pattern
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {N : Ω → Measure (ℝ≥0 × E)}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod μ))
    (hNm : AEMeasurable N P)
    {ι : Type*} (S : Finset ι) (q : ι → ℝ≥0) {J : Finset ι}
    (hJS : J ⊆ S) (hJ : J.Nonempty)
    (A : ι → Set (ℝ≥0 × E)) (hA : ∀ i, MeasurableSet (A i))
    (B : ι → Set ℝ≥0∞) (hB : ∀ i, MeasurableSet (B i))
    (C : Set (ℝ≥0 × E)) (hC : MeasurableSet C)
    (qmark : ℝ≥0 × E → ℝ≥0∞) (hqmark : Measurable qmark) :
    ∫⁻ ω, ∫⁻ z, (C ∩ thresholdPatternSet S (fun i => (q i : ℝ)) J).indicator
      (fun z => (∏ i ∈ J, setIndicatorOne (B i)
        ((N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}
          (A i ∩ {w : ℝ≥0 × E | w.1 ≤ q i}))) * qmark z) z
      ∂N ω ∂P =
    ∫⁻ ω, ∫⁻ z, (C ∩ thresholdPatternSet S (fun i => (q i : ℝ)) J).indicator
      (fun z => (∏ i ∈ J, setIndicatorOne (B i)
        ((N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}
          (A i ∩ {w : ℝ≥0 × E | w.1 ≤ q i}))) * qmark z) z
      ∂(lebesgueNNRealM.prod μ) ∂P := by
  classical
  let pat : Set (ℝ≥0 × E) := thresholdPatternSet S (fun i => (q i : ℝ)) J
  let Cj : Set (ℝ≥0 × E) := C ∩ pat
  obtain ⟨a, hcut, hsubset⟩ := thresholdPatternSet_exists_nnreal_cutoff
    (E := E) S (fun i => (q i : ℝ)) hJS hJ (fun i hi => (q i).2)
  have hCj : MeasurableSet Cj := by
    simpa [Cj, pat] using hC.inter (measurableSet_thresholdPatternSet (E := E)
      S (fun i => (q i : ℝ)) J)
  have hdisj : Disjoint {z : ℝ≥0 × E | z.1 ≤ a} Cj := by
    rw [Set.disjoint_left]
    intro z hpast hzCj
    exact (not_lt_of_ge hpast) (hsubset hzCj.2)
  let A' : ι → Set (ℝ≥0 × E) := fun i => A i ∩
    {w : ℝ≥0 × E | w.1 ≤ q i}
  have hA' (i : ι) : MeasurableSet (A' i) := (hA i).inter
    (measurableSet_le measurable_fst measurable_const)
  have hcut (i : ι) (hi : i ∈ J) : (q i : ℝ) ≤ (a : ℝ) := by
    exact hcut i hi
  have hbase := IsLaplacePRM.lintegral_predictable_strictPast_count_cylinder
    hN hNm a J A' hA' B hB Cj hCj hdisj qmark hqmark
  have hEval (m : Measure (ℝ≥0 × E)) (i : ι) (hi : i ∈ J) :
      (m.restrict {w : ℝ≥0 × E | w.1 ≤ a}) (A' i) = m (A' i) := by
    rw [Measure.restrict_apply (hA' i)]
    congr 1
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hwi, _⟩
      exact hwi
    · intro hwi
      exact ⟨hwi, le_trans hwi.2 (hcut i hi)⟩
  have hpoint (ω : Ω) (z : ℝ≥0 × E) :
      Cj.indicator (fun z => (∏ i ∈ J, setIndicatorOne (B i)
        ((((N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}).restrict
          {w : ℝ≥0 × E | w.1 ≤ a}) (A' i))) * qmark z) z =
      Cj.indicator (fun z => (∏ i ∈ J, setIndicatorOne (B i)
        (((N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}) (A' i))) * qmark z) z := by
    by_cases hz : z ∈ Cj
    · simp only [Set.indicator_of_mem hz]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      exact congrArg (setIndicatorOne (B i)) (hEval _ i hi)
    · simp [hz]
  have hleft : ∫⁻ ω, ∫⁻ z, Cj.indicator (fun z => (∏ i ∈ J,
      setIndicatorOne (B i) (((N ω).restrict
        {w : ℝ≥0 × E | w.1 < z.1}) (A' i))) * qmark z) z ∂N ω ∂P =
    ∫⁻ ω, ∫⁻ z, Cj.indicator (fun z => (∏ i ∈ J,
      setIndicatorOne (B i) ((((N ω).restrict
        {w : ℝ≥0 × E | w.1 < z.1}).restrict
        {w : ℝ≥0 × E | w.1 ≤ a}) (A' i))) * qmark z) z ∂N ω ∂P := by
    apply lintegral_congr_ae
    filter_upwards with ω
    apply lintegral_congr_ae
    filter_upwards with z
    exact (hpoint ω z).symm
  have hright : ∫⁻ ω, ∫⁻ z, Cj.indicator (fun z => (∏ i ∈ J,
      setIndicatorOne (B i) (((N ω).restrict
        {w : ℝ≥0 × E | w.1 < z.1}) (A' i))) * qmark z) z
      ∂(lebesgueNNRealM.prod μ) ∂P =
    ∫⁻ ω, ∫⁻ z, Cj.indicator (fun z => (∏ i ∈ J,
      setIndicatorOne (B i) ((((N ω).restrict
        {w : ℝ≥0 × E | w.1 < z.1}).restrict
        {w : ℝ≥0 × E | w.1 ≤ a}) (A' i))) * qmark z) z
      ∂(lebesgueNNRealM.prod μ) ∂P := by
    apply lintegral_congr_ae
    filter_upwards with ω
    apply lintegral_congr_ae
    filter_upwards with z
    exact (hpoint ω z).symm
  have hcap (i : ι) (hi : i ∈ J) : A' i ∩
      {w : ℝ≥0 × E | w.1 ≤ a} = A' i := by
    ext w
    simp only [A', Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hwi, _⟩
      exact hwi
    · intro hwi
      exact ⟨hwi, le_trans hwi.2 (hcut i hi)⟩
  have hbasePoint (ω : Ω) (z : ℝ≥0 × E) :
      Cj.indicator (fun z => (∏ i ∈ J, setIndicatorOne (B i)
        ((((N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}).restrict
          {w : ℝ≥0 × E | w.1 ≤ a}) (A' i ∩
            {w : ℝ≥0 × E | w.1 ≤ a}))) * qmark z) z =
      Cj.indicator (fun z => (∏ i ∈ J, setIndicatorOne (B i)
        ((((N ω).restrict {w : ℝ≥0 × E | w.1 < z.1}).restrict
          {w : ℝ≥0 × E | w.1 ≤ a}) (A' i))) * qmark z) z := by
    by_cases hz : z ∈ Cj
    · simp only [Set.indicator_of_mem hz]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      exact congrArg (setIndicatorOne (B i))
        (congrArg (fun t => (((N ω).restrict
          {w : ℝ≥0 × E | w.1 < z.1}).restrict
          {w : ℝ≥0 × E | w.1 ≤ a}) t) (hcap i hi))
    · simp [hz]
  have hbase' : ∫⁻ ω, ∫⁻ z, Cj.indicator (fun z => (∏ i ∈ J,
      setIndicatorOne (B i) ((((N ω).restrict
        {w : ℝ≥0 × E | w.1 < z.1}).restrict
        {w : ℝ≥0 × E | w.1 ≤ a}) (A' i))) * qmark z) z ∂N ω ∂P =
    ∫⁻ ω, ∫⁻ z, Cj.indicator (fun z => (∏ i ∈ J,
      setIndicatorOne (B i) ((((N ω).restrict
        {w : ℝ≥0 × E | w.1 < z.1}).restrict
        {w : ℝ≥0 × E | w.1 ≤ a}) (A' i))) * qmark z) z
      ∂(lebesgueNNRealM.prod μ) ∂P := by
    have hbaseN : ∫⁻ ω, ∫⁻ z, Cj.indicator (fun z => (∏ i ∈ J,
        setIndicatorOne (B i) ((((N ω).restrict
          {w : ℝ≥0 × E | w.1 < z.1}).restrict
          {w : ℝ≥0 × E | w.1 ≤ a}) (A' i ∩
            {w : ℝ≥0 × E | w.1 ≤ a}))) * qmark z) z ∂N ω ∂P =
      ∫⁻ ω, ∫⁻ z, Cj.indicator (fun z => (∏ i ∈ J,
        setIndicatorOne (B i) ((((N ω).restrict
          {w : ℝ≥0 × E | w.1 < z.1}).restrict
          {w : ℝ≥0 × E | w.1 ≤ a}) (A' i))) * qmark z) z ∂N ω ∂P := by
      apply lintegral_congr_ae
      filter_upwards with ω
      apply lintegral_congr_ae
      filter_upwards with z
      exact hbasePoint ω z
    have hbaseμ : ∫⁻ ω, ∫⁻ z, Cj.indicator (fun z => (∏ i ∈ J,
        setIndicatorOne (B i) ((((N ω).restrict
          {w : ℝ≥0 × E | w.1 < z.1}).restrict
          {w : ℝ≥0 × E | w.1 ≤ a}) (A' i ∩
            {w : ℝ≥0 × E | w.1 ≤ a}))) * qmark z) z
          ∂(lebesgueNNRealM.prod μ) ∂P =
      ∫⁻ ω, ∫⁻ z, Cj.indicator (fun z => (∏ i ∈ J,
        setIndicatorOne (B i) ((((N ω).restrict
          {w : ℝ≥0 × E | w.1 < z.1}).restrict
          {w : ℝ≥0 × E | w.1 ≤ a}) (A' i))) * qmark z) z
          ∂(lebesgueNNRealM.prod μ) ∂P := by
      apply lintegral_congr_ae
      filter_upwards with ω
      apply lintegral_congr_ae
      filter_upwards with z
      exact hbasePoint ω z
    exact hbaseN.symm.trans (hbase.trans hbaseμ)
  simpa [Cj, pat, A'] using (hleft.trans hbase').trans hright.symm

theorem IsLaplacePRM.lintegral_predictable_threshold_pattern_empty
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {N : Ω → Measure (ℝ≥0 × E)}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod μ))
    (hNm : AEMeasurable N P)
    {ι : Type*} (S : Finset ι) (q : ι → ℝ≥0)
    (C : Set (ℝ≥0 × E)) (hC : MeasurableSet C)
    (qmark : ℝ≥0 × E → ℝ≥0∞) (hqmark : Measurable qmark) :
    ∫⁻ ω, ∫⁻ z, (C ∩ thresholdPatternSet S (fun i => (q i : ℝ)) ∅).indicator
      qmark z ∂N ω ∂P =
    ∫⁻ _ω, ∫⁻ z, (C ∩ thresholdPatternSet S (fun i => (q i : ℝ)) ∅).indicator
      qmark z ∂(lebesgueNNRealM.prod μ) ∂P := by
  let C₀ : Set (ℝ≥0 × E) := C ∩ thresholdPatternSet S (fun i => (q i : ℝ)) ∅
  have hC₀ : MeasurableSet C₀ := hC.inter
    (measurableSet_thresholdPatternSet (E := E) S (fun i => (q i : ℝ)) ∅)
  have hcomp := IsLaplacePRM.lintegral_predictable_time_independent
    hN hNm (C₀.indicator qmark) (hqmark.indicator hC₀)
  simpa [C₀] using hcomp
theorem lintegral_double_iSup_eq
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {M : Ω → Measure α} {μ : Measure α}
    (f : ℕ → Ω → α → ℝ≥0∞)
    (hmono : ∀ ω, Monotone (fun n x => f n ω x))
    (hf : ∀ n ω, Measurable (f n ω))
    (hM : ∀ n, AEMeasurable (fun ω => ∫⁻ x, f n ω x ∂M ω) P)
    (hμ : ∀ n, AEMeasurable (fun ω => ∫⁻ x, f n ω x ∂μ) P)
    (hEq : ∀ n, ∫⁻ ω, ∫⁻ x, f n ω x ∂M ω ∂P =
      ∫⁻ ω, ∫⁻ x, f n ω x ∂μ ∂P) :
    ∫⁻ ω, ∫⁻ x, (⨆ n, f n ω x) ∂M ω ∂P =
      ∫⁻ ω, ∫⁻ x, (⨆ n, f n ω x) ∂μ ∂P := by
  have hMmono : Monotone (fun n ω => ∫⁻ x, f n ω x ∂M ω) := by
    intro n m hnm ω
    exact lintegral_mono (hmono ω hnm)
  have hμmono : Monotone (fun n ω => ∫⁻ x, f n ω x ∂μ) := by
    intro n m hnm ω
    exact lintegral_mono (hmono ω hnm)
  calc
    ∫⁻ ω, ∫⁻ x, (⨆ n, f n ω x) ∂M ω ∂P =
        ∫⁻ ω, ⨆ n, ∫⁻ x, f n ω x ∂M ω ∂P := by
      apply lintegral_congr_ae
      filter_upwards with ω
      exact lintegral_iSup (fun n => hf n ω) (hmono ω)
    _ = ⨆ n, ∫⁻ ω, ∫⁻ x, f n ω x ∂M ω ∂P :=
      lintegral_iSup' hM (Filter.Eventually.of_forall fun ω =>
        show Monotone (fun n => ∫⁻ x, f n ω x ∂M ω) from
          fun n m hnm => hMmono hnm ω)
    _ = ⨆ n, ∫⁻ ω, ∫⁻ x, f n ω x ∂μ ∂P := by
      congr 1
      funext n
      exact hEq n
    _ = ∫⁻ ω, ⨆ n, ∫⁻ x, f n ω x ∂μ ∂P :=
      (lintegral_iSup' hμ (Filter.Eventually.of_forall fun ω =>
        show Monotone (fun n => ∫⁻ x, f n ω x ∂μ) from
          fun n m hnm => hμmono hnm ω)).symm
    _ = ∫⁻ ω, ∫⁻ x, (⨆ n, f n ω x) ∂μ ∂P := by
      apply lintegral_congr_ae
      filter_upwards with ω
      exact (lintegral_iSup (fun n => hf n ω) (hmono ω)).symm
end LISPowerLaw.Proofs.PoissonTime

end
