module

public import LISPowerLaw.Proofs.PoissonTime.Stationarity

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonTime

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

theorem IsLaplacePRM.iIndepFun_time_slab_weight_count
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {N : Ω → Measure (ℝ≥0 × E)}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod μ))
    (hNm : AEMeasurable N P)
    (g : E → ℝ) (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y)
    (hgi : Integrable (fun y => 1 - Real.exp (-g y)) μ)
    (A : Set E) (hA : MeasurableSet A) (hAfin : μ A ≠ ⊤)
    (n : ℕ) (s t : Fin n → ℝ≥0) (hst : ∀ i, s i ≤ t i)
    (hdisj : ∀ i j, i ≠ j → t i ≤ s j ∨ t j ≤ s i) :
    iIndepFun (fun i ω =>
      ((∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ t i}, ENNReal.ofReal (g z.2) ∂N ω).toReal -
        (∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ s i}, ENNReal.ofReal (g z.2) ∂N ω).toReal,
       (N ω {z | z.1 ≤ t i ∧ z.2 ∈ A}).toReal -
        (N ω {z | z.1 ≤ s i ∧ z.2 ∈ A}).toReal)) P := by
  let B : Fin n → Set (ℝ≥0 × E) := fun i => {z | s i < z.1 ∧ z.1 ≤ t i}
  let φ : ℝ≥0 × E → ℝ≥0∞ := fun z => ENNReal.ofReal (g z.2)
  let G : Measure (ℝ≥0 × E) → ℝ × ℝ := fun m =>
    ((∫⁻ z, φ z ∂m).toReal, (m {z | z.2 ∈ A}).toReal)
  have hB : ∀ i, MeasurableSet (B i) := by
    intro i
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have hdisjB : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    change Disjoint (B i) (B j)
    rw [Set.disjoint_left]
    intro z hzi hzj
    rcases hdisj i j hij with h | h
    · exact (not_lt_of_ge (hzi.2.trans h)) hzj.1
    · exact (not_lt_of_ge (hzj.2.trans h)) hzi.1
  have hrestricted :=
    LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.iIndepFun_restrict hN hNm B hB hdisjB
  have hφ : Measurable φ := ENNReal.measurable_ofReal.comp (hg.comp measurable_snd)
  have hG : Measurable G := by
    dsimp [G]
    exact (ENNReal.measurable_toReal.comp (Measure.measurable_lintegral hφ)).prodMk
      (ENNReal.measurable_toReal.comp (Measure.measurable_coe
        (hA.preimage measurable_snd)))
  have hcomposed := hrestricted.comp (fun _ => G) (fun _ => hG)
  have hslabFinite (u : ℝ≥0) : ∀ᵐ ω ∂P,
      (∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ u}, φ z ∂N ω) ≠ ∞ := by
    let S : Set (ℝ≥0 × E) := {z | z.1 ≤ u}
    let f : ℝ≥0 × E → ℝ := S.indicator (fun z => g z.2)
    have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_const
    have hf : Measurable f := (hg.comp measurable_snd).indicator hS
    have hf0 : ∀ z, 0 ≤ f z := by
      intro z
      by_cases hz : z ∈ S <;> simp [f, hz, hg0]
    have htime : Integrable (Set.Iic u |>.indicator (fun _ : ℝ≥0 => (1 : ℝ)))
        lebesgueNNRealM := by
      rw [integrable_indicator_iff measurableSet_Iic]
      exact integrableOn_const
        (by rw [lebesgueNNRealM_Iic]; simp)
        (by finiteness)
    have hprod : Integrable (fun z : ℝ≥0 × E =>
        (Set.Iic u).indicator (fun _ => (1 : ℝ)) z.1 *
          (1 - Real.exp (-g z.2))) (lebesgueNNRealM.prod μ) :=
      htime.mul_prod hgi
    have hEq : (fun z : ℝ≥0 × E => 1 - Real.exp (-f z)) = fun z =>
        if z.1 ≤ u then 1 - Real.exp (-g z.2) else 0 := by
      funext z
      by_cases hz : z.1 ≤ u <;> simp [f, S, hz]
    have hfi : Integrable (fun z : ℝ≥0 × E => 1 - Real.exp (-f z))
        (lebesgueNNRealM.prod μ) := by
      have hprod' : Integrable (fun z : ℝ≥0 × E =>
          if z.1 ≤ u then 1 - Real.exp (-g z.2) else 0)
          (lebesgueNNRealM.prod μ) := by
        simpa [Set.indicator] using hprod
      simpa only [hEq] using hprod'
    have hLap := LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.laplace_of_integrable
      hN f hf hf0 hfi
    filter_upwards [hLap.1] with ω hω
    have hscale : (∫⁻ z, ENNReal.ofReal (f z) ∂N ω) =
        ∫⁻ z in S, φ z ∂N ω := by
      rw [← lintegral_indicator hS]
      apply lintegral_congr_ae
      filter_upwards with z
      by_cases hz : z ∈ S <;> simp [f, φ, S, hz]
    have hlt : (∫⁻ z, ENNReal.ofReal (f z) ∂N ω) < ∞ :=
      lt_top_iff_ne_top.mpr hω
    rw [hscale] at hlt
    exact ne_of_lt hlt
  have hcountFinite (u : ℝ≥0) : ∀ᵐ ω ∂P,
      N ω {z : ℝ≥0 × E | z.1 ≤ u ∧ z.2 ∈ A} ≠ ∞ := by
    let C : Set (ℝ≥0 × E) := Set.Iic u ×ˢ A
    have hC : MeasurableSet C := measurableSet_Iic.prod hA
    have hmean := LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.integral_measure_apply hN hNm hC
    have hprod : (lebesgueNNRealM.prod μ) C ≠ ∞ := by
      change (lebesgueNNRealM.prod μ) (Set.Iic u ×ˢ A) ≠ ∞
      rw [Measure.prod_prod]
      apply ENNReal.mul_ne_top
      · rw [lebesgueNNRealM_Iic]
        exact ENNReal.coe_ne_top
      · exact hAfin
    have hmeas : AEMeasurable (fun ω => N ω C) P :=
      (Measure.measurable_coe hC).comp_aemeasurable hNm
    have hCeq : C = {z : ℝ≥0 × E | z.1 ≤ u ∧ z.2 ∈ A} := by
      ext z
      simp [C, Set.mem_Iic]
    filter_upwards [ae_lt_top' hmeas (by rw [hmean]; exact hprod)] with ω hω
    rw [hCeq] at hω
    exact ne_of_lt hω
  let inc : Fin n → Ω → ℝ × ℝ := fun i ω =>
    ((∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ t i}, ENNReal.ofReal (g z.2) ∂N ω).toReal -
        (∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ s i}, ENNReal.ofReal (g z.2) ∂N ω).toReal,
     (N ω {z | z.1 ≤ t i ∧ z.2 ∈ A}).toReal -
        (N ω {z | z.1 ≤ s i ∧ z.2 ∈ A}).toReal)
  have hae : ∀ i, inc i =ᵐ[P]
      fun ω => G ((N ω).restrict (B i)) := by
    intro i
    have hfinite := hslabFinite (t i)
    have hct := hcountFinite (t i)
    have hcs := hcountFinite (s i)
    filter_upwards [hfinite, hct, hcs] with ω hω hωt hωs
    let C : Set (ℝ≥0 × E) := {z | z.1 ≤ t i}
    let D : Set (ℝ≥0 × E) := {z | z.1 ≤ s i}
    let J : Set (ℝ≥0 × E) := B i
    let CA : Set (ℝ≥0 × E) := {z | z.1 ≤ t i ∧ z.2 ∈ A}
    let DA : Set (ℝ≥0 × E) := {z | z.1 ≤ s i ∧ z.2 ∈ A}
    let IA : Set (ℝ≥0 × E) := {z | z.1 ∈ Set.Ioi (s i) ∧ z.1 ≤ t i ∧ z.2 ∈ A}
    have hUnion : C = D ∪ J := by
      ext z
      simp only [C, D, J, Set.mem_ofPred_eq, Set.mem_union, B]
      constructor
      · intro hz
        by_cases hs : z.1 ≤ s i
        · exact Or.inl hs
        · exact Or.inr ⟨lt_of_not_ge hs, hz⟩
      · rintro (hz | ⟨hzs, hzt⟩)
        · exact le_trans hz (hst i)
        · exact hzt
    have hdisj : Disjoint D J := by
      rw [Set.disjoint_left]
      intro z hzd hzi
      exact (not_lt_of_ge hzd) hzi.1
    have hIs : MeasurableSet J := hB i
    have hsum : ∫⁻ z in C, φ z ∂N ω =
        (∫⁻ z in D, φ z ∂N ω) + (∫⁻ z in J, φ z ∂N ω) := by
      rw [hUnion]
      exact lintegral_union hIs hdisj
    have hDfin : (∫⁻ z in D, φ z ∂N ω) ≠ ∞ := ne_top_of_le_ne_top hω
      (lintegral_mono_set (by
        intro z hz
        exact le_trans hz (hst i)))
    have hCfin : (∫⁻ z in C, φ z ∂N ω) ≠ ∞ := hω
    have hIfin : (∫⁻ z in J, φ z ∂N ω) ≠ ∞ := by
      apply ne_of_lt
      apply lt_of_le_of_lt (le_add_left le_rfl)
      rw [← hsum]
      exact lt_top_iff_ne_top.mpr hCfin
    have hreal : (∫⁻ z in C, φ z ∂N ω).toReal -
        (∫⁻ z in D, φ z ∂N ω).toReal = (∫⁻ z in J, φ z ∂N ω).toReal := by
      rw [hsum, ENNReal.toReal_add hDfin hIfin]
      ring
    have hAUnion : CA = DA ∪ IA := by
      ext z
      simp only [CA, DA, IA, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi]
      constructor
      · rintro ⟨hz, hza⟩
        by_cases hs : z.1 ≤ s i
        · exact Or.inl ⟨hs, hza⟩
        · exact Or.inr ⟨not_le.mp hs, hz, hza⟩
      · rintro (⟨hz, hza⟩ | ⟨hzs, hz, hza⟩)
        · exact ⟨le_trans hz (hst i), hza⟩
        · exact ⟨hz, hza⟩
    have hdisjA : Disjoint DA IA := by
      rw [Set.disjoint_left]
      intro z hzd hzi
      exact (not_lt_of_ge hzd.1) hzi.1
    have hIAmeas : MeasurableSet IA := by
      dsimp [IA]
      exact (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_le measurable_fst measurable_const).inter
          (hA.preimage measurable_snd))
    have hsumA : N ω CA = N ω DA + N ω IA := by
      rw [hAUnion]
      exact measure_union hdisjA hIAmeas
    have hDAfin : N ω DA ≠ ∞ := ne_top_of_le_ne_top hωt (measure_mono (by
      intro z hz
      exact ⟨le_trans hz.1 (hst i), hz.2⟩))
    have hIAfin : N ω IA ≠ ∞ := by
      apply ne_of_lt
      apply lt_of_le_of_lt (le_add_left le_rfl)
      rw [← hsumA]
      exact lt_top_iff_ne_top.mpr hωt
    have hrealA : (N ω CA).toReal - (N ω DA).toReal = (N ω IA).toReal := by
      rw [hsumA, ENNReal.toReal_add hDAfin hIAfin]
      ring
    have hsecond : ((N ω).restrict J) {z | z.2 ∈ A} = N ω IA := by
      rw [Measure.restrict_apply (by measurability)]
      congr 1
      ext z
      simp [J, IA, B, and_assoc, and_left_comm, and_comm]
    have hpair : G ((N ω).restrict J) =
        ((∫⁻ z in J, φ z ∂N ω).toReal, (N ω IA).toReal) := by
      change ((∫⁻ z, φ z ∂(N ω).restrict J).toReal,
        (((N ω).restrict J) {z | z.2 ∈ A}).toReal) = _
      rw [hsecond]
    dsimp [inc, C, D, CA, DA, J] at hreal hrealA ⊢
    rw [hpair]
    exact Prod.ext hreal hrealA
  exact (iIndepFun_congr hae).mpr hcomposed

end LISPowerLaw.Proofs.PoissonTime

end
