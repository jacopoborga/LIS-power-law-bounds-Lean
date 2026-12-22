module

public import LISPowerLaw.Proofs.PoissonRM.Moments
public import LISPowerLaw.Proofs.PoissonTime.Stationarity
public import Mathlib.Probability.HasLaw

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonTime

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

theorem integrable_nat_laplace_defect {E : Type*} [MeasurableSpace E]
    {μ : Measure E} (g : E → ℝ) (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y)
    (hgi : Integrable (fun y => 1 - Real.exp (-g y)) μ) (k : ℕ) :
    Integrable (fun y => 1 - Real.exp (-((k : ℝ) * g y))) μ := by
  let d : E → ℝ := fun y => 1 - Real.exp (-((k : ℝ) * g y))
  let d₁ : E → ℝ := fun y => 1 - Real.exp (-g y)
  have hdMeas : Measurable d := by
    dsimp [d]
    fun_prop
  have hpow (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
      1 - x ^ n ≤ (n : ℝ) * (1 - x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have hrec : 1 - x ^ n * x = (1 - x ^ n) + x ^ n * (1 - x) := by ring
      rw [hrec, Nat.cast_succ]
      have hpowLe : x ^ n ≤ 1 := pow_le_one₀ hx0 hx1
      calc
        (1 - x ^ n) + x ^ n * (1 - x)
            ≤ (n : ℝ) * (1 - x) + 1 * (1 - x) := by
                gcongr
        _ = ((n : ℝ) + 1) * (1 - x) := by ring
  have hbound (y : E) : ‖d y‖ ≤ (k : ℝ) * d₁ y := by
    have hexp0 : 0 ≤ Real.exp (-g y) := Real.exp_nonneg _
    have hexp1 : Real.exp (-g y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [hg0 y])
    have hd0 : 0 ≤ d y := by
      dsimp [d]
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (hg0 y))))
    have hineq : d y ≤ (k : ℝ) * d₁ y := by
      dsimp [d, d₁]
      have hexpPow : Real.exp (-((k : ℝ) * g y)) = Real.exp (-g y) ^ k := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring
      rw [hexpPow]
      exact hpow (Real.exp (-g y)) hexp0 hexp1 k
    rw [Real.norm_eq_abs, abs_of_nonneg hd0]
    exact hineq
  have hdDom : Integrable (fun y => (k : ℝ) * d₁ y) μ := by
    simpa only [d₁, mul_comm] using hgi.const_mul (k : ℝ)
  have hdInt := hdDom.mono' hdMeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ d y from by
        dsimp [d]
        exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (hg0 y)))))]
      simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ d y from by
        dsimp [d]
        exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (hg0 y)))))] using hbound y)
  simpa only [d] using hdInt

theorem integrable_time_slab_combo_defect {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [SigmaFinite μ]
    (g : E → ℝ) (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y)
    (hgi : Integrable (fun y => 1 - Real.exp (-g y)) μ)
    (A : Set E) [DecidablePred fun y : E => y ∈ A]
    (hA : MeasurableSet A) (hAfin : μ A ≠ ⊤)
    (u : ℝ≥0) (k l : ℕ) :
    Integrable (fun z : ℝ≥0 × E => if z.1 ≤ u then
      1 - Real.exp (-((k : ℝ) * g z.2 + (l : ℝ) * (if z.2 ∈ A then 1 else 0))) else 0)
      (lebesgueNNRealM.prod μ) := by
  classical
  let dA : E → ℝ := fun y => 1 - Real.exp (-((k : ℝ) * g y))
  let d : E → ℝ := fun y =>
    1 - Real.exp (-((k : ℝ) * g y + (l : ℝ) * (if y ∈ A then 1 else 0)))
  have hAint : Integrable (A.indicator fun _ : E => (1 : ℝ)) μ := by
    rw [integrable_indicator_iff hA]
    exact integrableOn_const hAfin (by finiteness)
  have hDA : Integrable dA μ := integrable_nat_laplace_defect g hg hg0 hgi k
  have hdANonneg (y : E) : 0 ≤ dA y := by
    dsimp [dA]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (hg0 y))))
  have hdMeas : Measurable d := by
    dsimp [d]
    have hInd : Measurable (fun y : E => if y ∈ A then (1 : ℝ) else 0) := by
      have hIndMeas : Measurable (A.indicator fun _ : E => (1 : ℝ)) :=
        (show Measurable (fun _ : E => (1 : ℝ)) from measurable_const).indicator hA
      have hEq : (A.indicator fun _ : E => (1 : ℝ)) = fun y =>
          if y ∈ A then (1 : ℝ) else 0 := by
        funext y
        simp [Set.indicator]
      rw [← hEq]
      exact hIndMeas
    exact measurable_const.sub (Real.continuous_exp.measurable.comp
      (measurable_neg.comp
        ((measurable_const.mul hg).add (measurable_const.mul hInd))))
  have hbound (y : E) : ‖d y‖ ≤ ‖dA y‖ + ‖A.indicator (fun _ : E => (1 : ℝ)) y‖ := by
    have ha : 0 ≤ (k : ℝ) * g y := mul_nonneg (Nat.cast_nonneg _) (hg0 y)
    have hb : 0 ≤ (l : ℝ) * (if y ∈ A then 1 else 0) := by positivity
    have hda : 0 ≤ dA y := by
      dsimp [dA]
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
    have hd0 : 0 ≤ d y := by
      dsimp [d]
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg ha hb)))
    have hsum : d y ≤ dA y + A.indicator (fun _ : E => (1 : ℝ)) y := by
      by_cases hy : y ∈ A
      · have hle : d y ≤ 1 := by
          dsimp [d]
          exact sub_le_self _ (Real.exp_nonneg _)
        have hsum' : d y ≤ dA y + 1 := by linarith [hdANonneg y]
        simpa [dA, Set.indicator, hy] using hsum'
      · simp [d, dA, Set.indicator, hy]
    have hInd0 : 0 ≤ A.indicator (fun _ : E => (1 : ℝ)) y := by
      by_cases hy : y ∈ A <;> simp [Set.indicator, hy]
    rw [Real.norm_eq_abs, abs_of_nonneg hd0, Real.norm_eq_abs, abs_of_nonneg hda,
      Real.norm_eq_abs, abs_of_nonneg hInd0]
    exact hsum
  have hdom : Integrable (fun y => dA y + A.indicator (fun _ : E => (1 : ℝ)) y) μ :=
    hDA.add hAint
  have hdInt := hdom.mono' hdMeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by
      have hd0 : 0 ≤ d y := by
        dsimp [d]
        exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hg0 y)) (by positivity))))
      have hInd0 : 0 ≤ A.indicator (fun _ : E => (1 : ℝ)) y := by
        by_cases hy : y ∈ A <;> simp [Set.indicator, hy]
      calc
        ‖d y‖ ≤ ‖dA y‖ + ‖A.indicator (fun _ : E => (1 : ℝ)) y‖ := hbound y
        _ = dA y + A.indicator (fun _ : E => (1 : ℝ)) y := by
          rw [Real.norm_eq_abs, abs_of_nonneg (hdANonneg y), Real.norm_eq_abs,
            abs_of_nonneg hInd0]
        )
  have htime : Integrable ((Set.Iic u).indicator fun _ : ℝ≥0 => (1 : ℝ))
      lebesgueNNRealM := by
    rw [integrable_indicator_iff measurableSet_Iic]
    exact integrableOn_const (by rw [lebesgueNNRealM_Iic]; simp) (by finiteness)
  have hprod : Integrable (fun z : ℝ≥0 × E =>
      (Set.Iic u).indicator (fun _ => (1 : ℝ)) z.1 * d z.2)
      (lebesgueNNRealM.prod μ) := htime.mul_prod hdInt
  have heq : (fun z : ℝ≥0 × E =>
      (Set.Iic u).indicator (fun _ => (1 : ℝ)) z.1 * d z.2) = fun z =>
        if z.1 ≤ u then d z.2 else 0 := by
    funext z
    by_cases hz : z.1 ≤ u <;> simp [hz]
  exact hprod.congr (Filter.Eventually.of_forall fun z => by
    simpa [d, dA] using congrFun heq z)

theorem lintegral_time_slab_combo_eq_add {E : Type*} [MeasurableSpace E]
    {m : Measure (ℝ≥0 × E)} (g : E → ℝ) (hg : Measurable g)
    (hg0 : ∀ y, 0 ≤ g y) (A : Set E)
    [DecidablePred fun y : E => y ∈ A] (u : ℝ≥0) (k l : ℕ)
    (hS : MeasurableSet {z : ℝ≥0 × E | z.1 ≤ u})
    (hC : MeasurableSet {z : ℝ≥0 × E | z.1 ≤ u ∧ z.2 ∈ A}) :
    ∫⁻ z, ENNReal.ofReal (if z.1 ≤ u then
      (k : ℝ) * g z.2 + (l : ℝ) * (if z.2 ∈ A then 1 else 0) else 0) ∂m =
      ENNReal.ofReal (k : ℝ) *
          (∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ u}, ENNReal.ofReal (g z.2) ∂m) +
        ENNReal.ofReal (l : ℝ) * m {z : ℝ≥0 × E | z.1 ≤ u ∧ z.2 ∈ A} := by
  classical
  let S : Set (ℝ≥0 × E) := {z | z.1 ≤ u}
  let C : Set (ℝ≥0 × E) := {z | z.1 ≤ u ∧ z.2 ∈ A}
  let a : ℝ≥0 × E → ℝ≥0∞ := S.indicator (fun z => ENNReal.ofReal (g z.2))
  let b : ℝ≥0 × E → ℝ≥0∞ := C.indicator (fun _ => ENNReal.ofReal (l : ℝ))
  have hpoint : (fun z : ℝ≥0 × E => ENNReal.ofReal
      (if z.1 ≤ u then (k : ℝ) * g z.2 + (l : ℝ) *
        (if z.2 ∈ A then 1 else 0) else 0)) = fun z =>
      ENNReal.ofReal (k : ℝ) * a z + b z := by
    funext z
    by_cases hz : z.1 ≤ u
    · by_cases ha : z.2 ∈ A
      · simp [a, b, S, C, hz, ha, ENNReal.ofReal_add,
          mul_nonneg (Nat.cast_nonneg _) (hg0 z.2)]
      · simp [a, b, S, C, hz, ha]
    · simp [a, b, S, C, hz]
  have hfg : Measurable (fun z : ℝ≥0 × E => ENNReal.ofReal (g z.2)) :=
    ENNReal.measurable_ofReal.comp (hg.comp measurable_snd)
  have hfirst : ∫⁻ z, ENNReal.ofReal (k : ℝ) * a z ∂m =
      ENNReal.ofReal (k : ℝ) * ∫⁻ z in S, ENNReal.ofReal (g z.2) ∂m := by
    dsimp [a]
    rw [lintegral_const_mul _ (hfg.indicator hS), lintegral_indicator hS]
  have hsecond : ∫⁻ z, b z ∂m =
      ENNReal.ofReal (l : ℝ) * m C := by
    dsimp [b]
    have heq : C.indicator (fun _ : ℝ≥0 × E => ENNReal.ofReal (l : ℝ)) =
        fun z => ENNReal.ofReal (l : ℝ) * C.indicator (fun _ => 1) z := by
      funext z
      by_cases hz : z ∈ C <;> simp [hz]
    rw [heq, lintegral_const_mul _ (measurable_const.indicator hC)]
    have hind : ∫⁻ z, C.indicator (fun _ : ℝ≥0 × E => (1 : ℝ≥0∞)) z ∂m = m C := by
      change ∫⁻ z, {z : ℝ≥0 × E | z.1 ≤ u ∧ z.2 ∈ A}.indicator
        (fun _ => (1 : ℝ≥0∞)) z ∂m = m {z : ℝ≥0 × E | z.1 ≤ u ∧ z.2 ∈ A}
      exact lintegral_indicator_one hC
    rw [hind]
  calc
    _ = ∫⁻ z, ENNReal.ofReal (k : ℝ) * a z + b z ∂m := by rw [hpoint]
    _ = (∫⁻ z, ENNReal.ofReal (k : ℝ) * a z ∂m) + ∫⁻ z, b z ∂m :=
      lintegral_add_left (measurable_const.mul (hfg.indicator hS)) b
    _ = _ := by rw [hfirst, hsecond]

theorem IsLaplacePRM.ae_time_slab_weight_lintegral_ne_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {N : Ω → Measure (ℝ≥0 × E)}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod μ))
    (_hNm : AEMeasurable N P)
    (g : E → ℝ) (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y)
    (hgi : Integrable (fun y => 1 - Real.exp (-g y)) μ) (u : ℝ≥0) :
    ∀ᵐ ω ∂P,
      (∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ u}, ENNReal.ofReal (g z.2) ∂N ω) ≠ ∞ := by
  let S : Set (ℝ≥0 × E) := {z | z.1 ≤ u}
  let f : ℝ≥0 × E → ℝ := S.indicator (fun z => g z.2)
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_const
  have hf : Measurable f := (hg.comp measurable_snd).indicator hS
  have hf0 : ∀ z, 0 ≤ f z := by
    intro z
    by_cases hz : z ∈ S <;> simp [f, hz, hg0]
  have htime : Integrable ((Set.Iic u).indicator fun _ : ℝ≥0 => (1 : ℝ))
      lebesgueNNRealM := by
    rw [integrable_indicator_iff measurableSet_Iic]
    exact integrableOn_const (by rw [lebesgueNNRealM_Iic]; simp) (by finiteness)
  have hprod : Integrable (fun z : ℝ≥0 × E =>
      (Set.Iic u).indicator (fun _ => (1 : ℝ)) z.1 *
        (1 - Real.exp (-g z.2))) (lebesgueNNRealM.prod μ) := htime.mul_prod hgi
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
      ∫⁻ z in S, ENNReal.ofReal (g z.2) ∂N ω := by
    rw [← lintegral_indicator hS]
    apply lintegral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ S <;> simp [f, S, hz]
  exact ne_of_lt (by rw [← hscale]; exact lt_top_iff_ne_top.mpr hω)

theorem IsLaplacePRM.ae_time_slab_count_ne_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {N : Ω → Measure (ℝ≥0 × E)}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod μ))
    (hNm : AEMeasurable N P)
    (A : Set E) (hA : MeasurableSet A) (hAfin : μ A ≠ ∞) (u : ℝ≥0) :
    ∀ᵐ ω ∂P, N ω {z : ℝ≥0 × E | z.1 ≤ u ∧ z.2 ∈ A} ≠ ∞ := by
  let C : Set (ℝ≥0 × E) := Set.Iic u ×ˢ A
  have hC : MeasurableSet C := MeasurableSet.prod measurableSet_Iic hA
  have hmean := LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.integral_measure_apply hN hNm hC
  have hfinite : (lebesgueNNRealM.prod μ) C ≠ ∞ := by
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
  filter_upwards [ae_lt_top' hmeas (by rw [hmean]; exact hfinite)] with ω hω
  rw [hCeq] at hω
  exact ne_of_lt hω

theorem IsLaplacePRM.ae_count_at_time_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {N : Ω → Measure (ℝ≥0 × E)}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod μ))
    (hNm : AEMeasurable N P) (A : Set E) (hA : MeasurableSet A)
    (s : ℝ≥0) : ∀ᵐ ω ∂P, N ω {z : ℝ≥0 × E | z.1 = s ∧ z.2 ∈ A} = 0 := by
  let C : Set (ℝ≥0 × E) := ({s} : Set ℝ≥0) ×ˢ A
  have hC : MeasurableSet C := MeasurableSet.prod (measurableSet_singleton s) hA
  have hnull : (lebesgueNNRealM.prod μ) C = 0 := by
    dsimp [C]
    rw [Measure.prod_prod, lebesgueNNRealM_singleton_zero]
    simp
  have hmean := LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.integral_measure_apply hN hNm hC
  have hmeas : AEMeasurable (fun ω => N ω C) P :=
    (Measure.measurable_coe hC).comp_aemeasurable hNm
  have hzero : ∫⁻ ω, N ω C ∂P = 0 := by rw [hmean, hnull]
  have hae : (fun ω => N ω C) =ᵐ[P] 0 :=
    (lintegral_eq_zero_iff' hmeas).mp hzero
  filter_upwards [hae] with ω hω
  have hCeq : C = {z : ℝ≥0 × E | z.1 = s ∧ z.2 ∈ A} := by
    ext z
    simp [C]
  simpa [hCeq] using hω

theorem IsLaplacePRM.ae_time_slab_count_increment_eq_shifted_slab
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {N : Ω → Measure (ℝ≥0 × E)}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod μ))
    (hNm : AEMeasurable N P)
    (A : Set E) (hA : MeasurableSet A) (hAfin : μ A ≠ ∞)
    (s t : ℝ≥0) :
    ∀ᵐ ω ∂P,
      (N ω {z : ℝ≥0 × E | z.1 ≤ s + t ∧ z.2 ∈ A}).toReal -
        (N ω {z : ℝ≥0 × E | z.1 ≤ s ∧ z.2 ∈ A}).toReal =
      ((((N ω).restrict (Set.Ici s ×ˢ Set.univ)).map
        (Prod.map (fun u : ℝ≥0 => u - s) (id : E → E)))
          {z : ℝ≥0 × E | z.1 ≤ t ∧ z.2 ∈ A}).toReal := by
  let B : Set (ℝ≥0 × E) := Set.Ici s ×ˢ Set.univ
  let T : (ℝ≥0 × E) → (ℝ≥0 × E) :=
    Prod.map (fun u : ℝ≥0 => u - s) (id : E → E)
  let C : Set (ℝ≥0 × E) := {z | z.1 ≤ s + t ∧ z.2 ∈ A}
  let D : Set (ℝ≥0 × E) := {z | z.1 ≤ s ∧ z.2 ∈ A}
  let J : Set (ℝ≥0 × E) := {z | s < z.1 ∧ z.1 ≤ s + t ∧ z.2 ∈ A}
  let K : Set (ℝ≥0 × E) := {z | z.1 ≤ t ∧ z.2 ∈ A}
  let Q : Set (ℝ≥0 × E) := ({s} : Set ℝ≥0) ×ˢ A
  have hC : MeasurableSet C := measurableSet_le measurable_fst measurable_const |>.inter
    (hA.preimage measurable_snd)
  have hD : MeasurableSet D := measurableSet_le measurable_fst measurable_const |>.inter
    (hA.preimage measurable_snd)
  have hJ : MeasurableSet J := (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter (hA.preimage measurable_snd))
  have hK : MeasurableSet K := measurableSet_le measurable_fst measurable_const |>.inter
    (hA.preimage measurable_snd)
  have hB : MeasurableSet B := MeasurableSet.prod measurableSet_Ici MeasurableSet.univ
  have hQ : MeasurableSet Q := MeasurableSet.prod (measurableSet_singleton s) hA
  have hT : Measurable T := (measurable_sub_const s).prodMap measurable_id
  have hfinite (u : ℝ≥0) : ∀ᵐ ω ∂P,
      N ω {z : ℝ≥0 × E | z.1 ≤ u ∧ z.2 ∈ A} ≠ ∞ :=
    IsLaplacePRM.ae_time_slab_count_ne_top hN hNm A hA hAfin u
  have hendpoint := IsLaplacePRM.ae_count_at_time_zero hN hNm A hA s
  filter_upwards [hfinite (s + t), hfinite s, hendpoint] with ω hbig hsmall hend
  have hUnion : C = D ∪ J := by
    ext z
    simp only [C, D, J, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨hz, hza⟩
      by_cases hs : z.1 ≤ s
      · exact Or.inl ⟨hs, hza⟩
      · exact Or.inr ⟨lt_of_not_ge hs, hz, hza⟩
    · rintro (⟨hz, hza⟩ | ⟨hzs, hz, hza⟩)
      · exact ⟨le_trans hz (le_add_of_nonneg_right t.2), hza⟩
      · exact ⟨hz, hza⟩
  have hdisj : Disjoint D J := by
    rw [Set.disjoint_left]
    intro z hzd hzj
    exact (not_lt_of_ge hzd.1) hzj.1
  have hsum : N ω C = N ω D + N ω J := by
    rw [hUnion]
    exact measure_union hdisj hJ
  have hDfin : N ω D ≠ ∞ := by simpa [D] using hsmall
  have hJfin : N ω J ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (le_add_left le_rfl)
    rw [← hsum]
    exact lt_top_iff_ne_top.mpr hbig
  have hreal : (N ω C).toReal - (N ω D).toReal = (N ω J).toReal := by
    rw [hsum, ENNReal.toReal_add hDfin hJfin]
    ring
  have hPre : T ⁻¹' K ∩ B = J ∪ Q := by
    ext z
    change (T z ∈ K ∧ z ∈ B) ↔ (z ∈ J ∨ z ∈ Q)
    simp only [T, K, B, J, Q, Set.mem_prod, Set.mem_Ici, Set.mem_univ,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hsub, hza⟩, hs⟩
      have hs' : s ≤ z.1 := hs.1
      have hsub' : z.1 - s ≤ t := by simpa [T] using hsub
      by_cases heq : z.1 = s
      · exact Or.inr ⟨heq, hza⟩
      · have hlt : s < z.1 := lt_of_le_of_ne hs' (Ne.symm heq)
        exact Or.inl ⟨hlt, by simpa [add_comm] using tsub_le_iff_right.mp hsub', hza⟩
    · rintro (⟨hlt, hu, hza⟩ | ⟨heq, hza⟩)
      · refine ⟨⟨by simpa [T, add_comm] using tsub_le_iff_right.mpr hu, hza⟩,
          ⟨le_of_lt hlt, trivial⟩⟩
      · have heq' : z.1 = s := by simpa using heq
        simp [heq', hza]
  have hshift : (((N ω).restrict B).map T) K = N ω J := by
    rw [Measure.map_apply_of_aemeasurable hT.aemeasurable hK,
      Measure.restrict_apply (by measurability), hPre]
    have hdisjJQ : Disjoint J Q := by
      rw [Set.disjoint_left]
      intro z hzj hzq
      have hzq' : z.1 = s := by simpa using hzq.1
      exact (ne_of_lt hzj.1) hzq'.symm
    have hQzero : N ω Q = 0 := by
      have hQeq : Q = {z : ℝ≥0 × E | z.1 = s ∧ z.2 ∈ A} := by
        ext z
        simp [Q]
      rw [hQeq]
      exact hend
    rw [measure_union hdisjJQ hQ, hQzero, add_zero]
  have hresult : (N ω C).toReal - (N ω D).toReal =
      ((((N ω).restrict B).map T) K).toReal := by rw [hreal, hshift]
  simpa [C, D, B, T, K] using hresult

theorem IsLaplacePRM.ae_time_slab_weight_at_time_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {N : Ω → Measure (ℝ≥0 × E)}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod μ))
    (hNm : AEMeasurable N P)
    (g : E → ℝ) (hg : Measurable g) (_hg0 : ∀ y, 0 ≤ g y) (s : ℝ≥0) :
    ∀ᵐ ω ∂P,
      ∫⁻ z in {z : ℝ≥0 × E | z.1 = s}, ENNReal.ofReal (g z.2) ∂N ω = 0 := by
  let Q : Set (ℝ≥0 × E) := ({s} : Set ℝ≥0) ×ˢ Set.univ
  let f : ℝ≥0 × E → ℝ≥0∞ := Q.indicator (fun z => ENNReal.ofReal (g z.2))
  have hQ : MeasurableSet Q := MeasurableSet.prod (measurableSet_singleton s) MeasurableSet.univ
  have hnull : (lebesgueNNRealM.prod μ) Q = 0 := by
    dsimp [Q]
    rw [Measure.prod_prod, lebesgueNNRealM_singleton_zero]
    simp
  have hf : Measurable f :=
    (ENNReal.measurable_ofReal.comp (hg.comp measurable_snd)).indicator hQ
  have hIntensity : ∫⁻ z, f z ∂(lebesgueNNRealM.prod μ) = 0 := by
    have hnot : ∀ᵐ z ∂(lebesgueNNRealM.prod μ), z ∉ Q :=
      measure_eq_zero_iff_ae_notMem.mp hnull
    have hzero : f =ᵐ[lebesgueNNRealM.prod μ] 0 :=
      hnot.mono fun z hz => by simp [f, hz]
    exact lintegral_eq_zero_of_ae_eq_zero hzero
  have hOuter : ∫⁻ ω, (∫⁻ z, f z ∂N ω) ∂P = 0 := by
    rw [LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.lintegral_lintegral hN hNm f hf]
    exact hIntensity
  have hOuterMeas : AEMeasurable (fun ω => ∫⁻ z, f z ∂N ω) P :=
    (Measure.measurable_lintegral hf).comp_aemeasurable hNm
  have hAE : (fun ω => ∫⁻ z, f z ∂N ω) =ᵐ[P] 0 :=
    (lintegral_eq_zero_iff' hOuterMeas).mp hOuter
  filter_upwards [hAE] with ω hω
  have hQeq : Q = {z : ℝ≥0 × E | z.1 = s} := by
    ext z
    simp [Q]
  rw [← hQeq, ← lintegral_indicator hQ]
  exact hω

theorem IsLaplacePRM.ae_time_slab_weight_increment_eq_shifted_slab
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {N : Ω → Measure (ℝ≥0 × E)}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod μ))
    (hNm : AEMeasurable N P)
    (g : E → ℝ) (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y)
    (hgi : Integrable (fun y => 1 - Real.exp (-g y)) μ) (s t : ℝ≥0) :
    ∀ᵐ ω ∂P,
      (∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ s + t}, ENNReal.ofReal (g z.2) ∂N ω).toReal -
        (∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ s}, ENNReal.ofReal (g z.2) ∂N ω).toReal =
      (∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ t}, ENNReal.ofReal (g z.2) ∂
        ((N ω).restrict (Set.Ici s ×ˢ Set.univ)).map
          (Prod.map (fun v : ℝ≥0 => v - s) (id : E → E))).toReal := by
  let C : Set (ℝ≥0 × E) := {z | z.1 ≤ s + t}
  let D : Set (ℝ≥0 × E) := {z | z.1 ≤ s}
  let J : Set (ℝ≥0 × E) := {z | s < z.1 ∧ z.1 ≤ s + t}
  let Q : Set (ℝ≥0 × E) := {z | z.1 = s}
  let φ : ℝ≥0 × E → ℝ≥0∞ := fun z => ENNReal.ofReal (g z.2)
  have hC : MeasurableSet C := measurableSet_le measurable_fst measurable_const
  have hD : MeasurableSet D := measurableSet_le measurable_fst measurable_const
  have hJ : MeasurableSet J := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_const)
  have hQ : MeasurableSet Q := measurableSet_eq_fun measurable_fst measurable_const
  have hfinite (u : ℝ≥0) : ∀ᵐ ω ∂P,
      (∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ u}, φ z ∂N ω) ≠ ∞ := by
    simpa [φ] using IsLaplacePRM.ae_time_slab_weight_lintegral_ne_top hN hNm g hg hg0 hgi u
  have hzero := IsLaplacePRM.ae_time_slab_weight_at_time_zero hN hNm g hg hg0 s
  filter_upwards [hfinite (s + t), hfinite s, hzero] with ω hbig hsmall hend
  have hUnion : C = D ∪ J := by
    ext z
    simp only [C, D, J, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hz
      by_cases hs : z.1 ≤ s
      · exact Or.inl hs
      · exact Or.inr ⟨lt_of_not_ge hs, hz⟩
    · rintro (hz | ⟨hzs, hz⟩)
      · exact le_trans hz (le_add_of_nonneg_right t.2)
      · exact hz
  have hdisj : Disjoint D J := by
    rw [Set.disjoint_left]
    intro z hzd hzj
    exact (not_lt_of_ge hzd) hzj.1
  have hsum : ∫⁻ z in C, φ z ∂N ω =
      (∫⁻ z in D, φ z ∂N ω) + (∫⁻ z in J, φ z ∂N ω) := by
    rw [hUnion]
    exact lintegral_union hJ hdisj
  have hDfin : (∫⁻ z in D, φ z ∂N ω) ≠ ∞ := by simpa [D, φ] using hsmall
  have hJfin : (∫⁻ z in J, φ z ∂N ω) ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (le_add_left le_rfl)
    rw [← hsum]
    exact lt_top_iff_ne_top.mpr (by simpa [C, φ] using hbig)
  have hreal : (∫⁻ z in C, φ z ∂N ω).toReal -
      (∫⁻ z in D, φ z ∂N ω).toReal = (∫⁻ z in J, φ z ∂N ω).toReal := by
    rw [hsum, ENNReal.toReal_add hDfin hJfin]
    ring
  have hclosed : {z : ℝ≥0 × E | s ≤ z.1 ∧ z.1 ≤ s + t} = Q ∪ J := by
    ext z
    simp only [Q, J, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨hs, ht⟩
      by_cases heq : z.1 = s
      · exact Or.inl heq
      · exact Or.inr ⟨lt_of_le_of_ne hs (Ne.symm heq), ht⟩
    · rintro (heq | ⟨hs, ht⟩)
      · exact ⟨le_of_eq heq.symm, by rw [heq]; exact le_add_of_nonneg_right t.2⟩
      · exact ⟨hs.le, ht⟩
  have hclosedInt : ∫⁻ z in {z : ℝ≥0 × E | s ≤ z.1 ∧ z.1 ≤ s + t}, φ z ∂N ω =
      ∫⁻ z in J, φ z ∂N ω := by
    rw [hclosed, lintegral_union hJ (by
      rw [Set.disjoint_left]
      intro z hq hj
      exact (not_lt_of_ge (le_of_eq hq)) hj.1), hend]
    simp
  have hshift := LISPowerLaw.Proofs.PoissonTime.lintegral_timeShift_restrict_slab
    (N ω) s t (fun y => ENNReal.ofReal (g y)) (ENNReal.measurable_ofReal.comp hg)
  have hresult : (∫⁻ z in C, φ z ∂N ω).toReal -
      (∫⁻ z in D, φ z ∂N ω).toReal =
      (∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ t}, ENNReal.ofReal (g z.2) ∂
        ((N ω).restrict (Set.Ici s ×ˢ Set.univ)).map
          (Prod.map (fun v : ℝ≥0 => v - s) (id : E → E))).toReal := by
    rw [hreal, ← hclosedInt, hshift]
  simpa [C, D, φ] using hresult

theorem IsLaplacePRM.hasLaw_time_slab_combo
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {N N' : Ω → Measure (ℝ≥0 × E)}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod μ))
    (hN' : IsLaplacePRM N' P (lebesgueNNRealM.prod μ))
    (hNm : AEMeasurable N P) (hN'm : AEMeasurable N' P)
    (g : E → ℝ) (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y)
    (hgi : Integrable (fun y => 1 - Real.exp (-g y)) μ)
    (A : Set E) (hA : MeasurableSet A) (hAfin : μ A ≠ ∞)
    (u : ℝ≥0) (k l : ℕ) :
    HasLaw (fun ω => (k : ℝ) *
        (∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ u}, ENNReal.ofReal (g z.2) ∂N ω).toReal +
        (l : ℝ) * (N ω {z | z.1 ≤ u ∧ z.2 ∈ A}).toReal)
      (P.map (fun ω => (k : ℝ) *
        (∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ u}, ENNReal.ofReal (g z.2) ∂N' ω).toReal +
        (l : ℝ) * (N' ω {z | z.1 ≤ u ∧ z.2 ∈ A}).toReal)) P := by
  classical
  let S : Set (ℝ≥0 × E) := {z | z.1 ≤ u}
  let C : Set (ℝ≥0 × E) := {z | z.1 ≤ u ∧ z.2 ∈ A}
  let f : ℝ≥0 × E → ℝ := S.indicator (fun z =>
    (k : ℝ) * g z.2 + (l : ℝ) * (if z.2 ∈ A then 1 else 0))
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_const
  have hC : MeasurableSet C := measurableSet_le measurable_fst measurable_const |>.inter
    (hA.preimage measurable_snd)
  have hInd : Measurable (fun y : E => if y ∈ A then (1 : ℝ) else 0) := by
    have hIndMeas : Measurable (A.indicator fun _ : E => (1 : ℝ)) :=
      (show Measurable (fun _ : E => (1 : ℝ)) from measurable_const).indicator hA
    have hEq : (A.indicator fun _ : E => (1 : ℝ)) = fun y =>
        if y ∈ A then (1 : ℝ) else 0 := by
      funext y
      simp [Set.indicator]
    rw [← hEq]
    exact hIndMeas
  have hf : Measurable f :=
    ((measurable_const.mul (hg.comp measurable_snd)).add
      (measurable_const.mul (hInd.comp measurable_snd))).indicator hS
  have hf0 : ∀ z, 0 ≤ f z := by
    intro z
    by_cases hz : z ∈ S
    ·
      have hmark : 0 ≤ (if z.2 ∈ A then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      simpa [f, hz] using add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hg0 z.2))
        (mul_nonneg (Nat.cast_nonneg _) hmark)
    · simp [f, hz]
  have hfi : ∀ n : ℕ, Integrable
      (fun z => 1 - Real.exp (-((n : ℝ) * f z))) (lebesgueNNRealM.prod μ) := by
    intro n
    have hbase := integrable_time_slab_combo_defect g hg hg0 hgi A hA hAfin u
      (n * k) (n * l)
    have heq : (fun z : ℝ≥0 × E => 1 - Real.exp (-((n : ℝ) * f z))) = fun z =>
        if z.1 ≤ u then 1 - Real.exp (-(((n * k : ℕ) : ℝ) * g z.2 +
          ((n * l : ℕ) : ℝ) * (if z.2 ∈ A then 1 else 0))) else 0 := by
      funext z
      by_cases hz : z.1 ≤ u
      · by_cases ha : z.2 ∈ A
        · simp [f, S, hz, ha]
          ring
        · simp [f, S, hz, ha]
          ring
      · simp [f, S, hz]
    exact hbase.congr (Filter.Eventually.of_forall fun z => (congrFun heq z).symm)
  have hNshiftLaw := IsLaplacePRM.hasLaw_lintegral_toReal_of_laplace_multiples
    hN hN' hNm hN'm f hf hf0 hfi
  have hfiniteN := IsLaplacePRM.ae_time_slab_weight_lintegral_ne_top
    hN hNm g hg hg0 hgi u
  have hcountN := IsLaplacePRM.ae_time_slab_count_ne_top hN hNm A hA hAfin u
  have hfiniteN' := IsLaplacePRM.ae_time_slab_weight_lintegral_ne_top
    hN' hN'm g hg hg0 hgi u
  have hcountN' := IsLaplacePRM.ae_time_slab_count_ne_top hN' hN'm A hA hAfin u
  have hsource : (fun ω => (∫⁻ z, ENNReal.ofReal (f z) ∂N ω).toReal) =ᵐ[P]
      fun ω => (k : ℝ) *
        (∫⁻ z in S, ENNReal.ofReal (g z.2) ∂N ω).toReal +
        (l : ℝ) * (N ω C).toReal := by
    filter_upwards [hfiniteN, hcountN] with ω hfin hcnt
    have hintegral : ∫⁻ z, ENNReal.ofReal (f z) ∂N ω =
        ∫⁻ z, ENNReal.ofReal (if z.1 ≤ u then
          (k : ℝ) * g z.2 + (l : ℝ) * (if z.2 ∈ A then 1 else 0) else 0) ∂N ω := by
      apply lintegral_congr_ae
      filter_upwards with z
      by_cases hz : z.1 ≤ u <;> simp [f, S, hz]
    rw [hintegral, lintegral_time_slab_combo_eq_add g hg hg0 A u k l hS hC]
    have hmul1 : ENNReal.ofReal (k : ℝ) *
        (∫⁻ z in S, ENNReal.ofReal (g z.2) ∂N ω) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.ofReal_ne_top) hfin
    have hmul2 : ENNReal.ofReal (l : ℝ) * N ω C ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcnt
    rw [ENNReal.toReal_add hmul1 hmul2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Nat.cast_nonneg k), ENNReal.toReal_ofReal (Nat.cast_nonneg l)]
  have htarget : (fun ω => (∫⁻ z, ENNReal.ofReal (f z) ∂N' ω).toReal) =ᵐ[P]
      fun ω => (k : ℝ) *
        (∫⁻ z in S, ENNReal.ofReal (g z.2) ∂N' ω).toReal +
        (l : ℝ) * (N' ω C).toReal := by
    filter_upwards [hfiniteN', hcountN'] with ω hfin hcnt
    have hintegral : ∫⁻ z, ENNReal.ofReal (f z) ∂N' ω =
        ∫⁻ z, ENNReal.ofReal (if z.1 ≤ u then
          (k : ℝ) * g z.2 + (l : ℝ) * (if z.2 ∈ A then 1 else 0) else 0) ∂N' ω := by
      apply lintegral_congr_ae
      filter_upwards with z
      by_cases hz : z.1 ≤ u <;> simp [f, S, hz]
    rw [hintegral, lintegral_time_slab_combo_eq_add g hg hg0 A u k l hS hC]
    have hmul1 : ENNReal.ofReal (k : ℝ) *
        (∫⁻ z in S, ENNReal.ofReal (g z.2) ∂N' ω) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.ofReal_ne_top) hfin
    have hmul2 : ENNReal.ofReal (l : ℝ) * N' ω C ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcnt
    rw [ENNReal.toReal_add hmul1 hmul2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Nat.cast_nonneg k), ENNReal.toReal_ofReal (Nat.cast_nonneg l)]
  refine ⟨?_, ?_⟩
  · exact hNshiftLaw.aemeasurable.congr hsource
  · calc
      P.map (fun ω => (k : ℝ) *
          (∫⁻ z in S, ENNReal.ofReal (g z.2) ∂N ω).toReal +
          (l : ℝ) * (N ω C).toReal) =
          P.map (fun ω => (∫⁻ z, ENNReal.ofReal (f z) ∂N ω).toReal) :=
        Measure.map_congr hsource.symm
      _ = P.map (fun ω => (∫⁻ z, ENNReal.ofReal (f z) ∂N' ω).toReal) := hNshiftLaw.map_eq
      _ = P.map (fun ω => (k : ℝ) *
          (∫⁻ z in S, ENNReal.ofReal (g z.2) ∂N' ω).toReal +
          (l : ℝ) * (N' ω C).toReal) := Measure.map_congr htarget


set_option linter.style.haveILetI false in
theorem hasLaw_pair_of_linear_combination_laws
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X : Ω → Fin 2 → ℝ) (Y : Ω' → Fin 2 → ℝ)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P')
    (hXnonneg : ∀ ω i, 0 ≤ X ω i) (hYnonneg : ∀ ω i, 0 ≤ Y ω i)
    (hcomb : ∀ k : Fin 2 → ℕ,
      HasLaw (fun ω => (k 0 : ℝ) * X ω 0 + (k 1 : ℝ) * X ω 1)
        (P'.map fun ω => (k 0 : ℝ) * Y ω 0 + (k 1 : ℝ) * Y ω 1) P) :
    HasLaw X (P'.map Y) P := by
  let U : Ω → Fin 2 → ℝ := fun ω i => Real.exp (-(X ω i))
  let V : Ω' → Fin 2 → ℝ := fun ω i => Real.exp (-(Y ω i))
  have hU : AEMeasurable U P := by
    apply aemeasurable_pi_iff.mpr
    intro i
    exact (Real.continuous_exp.measurable.comp measurable_neg).comp_aemeasurable
      ((measurable_pi_apply i).comp_aemeasurable hX)
  have hV : AEMeasurable V P' := by
    apply aemeasurable_pi_iff.mpr
    intro i
    exact (Real.continuous_exp.measurable.comp measurable_neg).comp_aemeasurable
      ((measurable_pi_apply i).comp_aemeasurable hY)
  have hUbounds (ω : Ω) : U ω ∈ Set.Icc (0 : Fin 2 → ℝ) 1 := by
    constructor
    · intro i
      exact Real.exp_nonneg _
    · intro i
      exact Real.exp_le_one_iff.mpr (by linarith [hXnonneg ω i])
  have hVbounds (ω : Ω') : V ω ∈ Set.Icc (0 : Fin 2 → ℝ) 1 := by
    constructor
    · intro i
      exact Real.exp_nonneg _
    · intro i
      exact Real.exp_le_one_iff.mpr (by linarith [hYnonneg ω i])
  have hpoly (k : Fin 2 → ℕ) :
      Measurable (fun z : Fin 2 → ℝ => ∏ i, z i ^ k i) := by fun_prop
  have hMom : ∀ k : Fin 2 → ℕ,
      ∫ z, ∏ i, z i ^ k i ∂P.map U =
        ∫ z, ∏ i, z i ^ k i ∂P'.map V := by
    intro k
    rw [integral_map hU (hpoly k).aestronglyMeasurable,
      integral_map hV (hpoly k).aestronglyMeasurable]
    let Z : Ω → ℝ := fun ω => (k 0 : ℝ) * X ω 0 + (k 1 : ℝ) * X ω 1
    let Z' : Ω' → ℝ := fun ω => (k 0 : ℝ) * Y ω 0 + (k 1 : ℝ) * Y ω 1
    have hPoint : ∀ ω, (∏ i, U ω i ^ k i) = Real.exp (-Z ω) := by
      intro ω
      rw [Fin.prod_univ_two]
      simp only [U]
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      dsimp [Z]
      ring
    have hPoint' : ∀ ω, (∏ i, V ω i ^ k i) = Real.exp (-Z' ω) := by
      intro ω
      rw [Fin.prod_univ_two]
      simp only [V]
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      dsimp [Z']
      ring
    have hZ : AEMeasurable Z P := by
      exact ((measurable_const.mul (measurable_pi_apply 0)).add
        (measurable_const.mul (measurable_pi_apply 1))).comp_aemeasurable hX
    have hZ' : AEMeasurable Z' P' := by
      exact ((measurable_const.mul (measurable_pi_apply 0)).add
        (measurable_const.mul (measurable_pi_apply 1))).comp_aemeasurable hY
    have hscalar := hcomb k
    calc
      _ = ∫ ω, Real.exp (-Z ω) ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hPoint
      _ = ∫ z, Real.exp (-z) ∂P.map Z :=
        (integral_map hZ (by fun_prop : AEStronglyMeasurable (fun z : ℝ => Real.exp (-z))
          (P.map Z))).symm
      _ = ∫ z, Real.exp (-z) ∂P'.map Z' := by rw [hscalar.map_eq]
      _ = ∫ ω, Real.exp (-Z' ω) ∂P' :=
        integral_map hZ' (by fun_prop : AEStronglyMeasurable (fun z : ℝ => Real.exp (-z))
          (P'.map Z'))
      _ = ∫ ω, ∏ i, V ω i ^ k i ∂P' := by
        apply integral_congr_ae
        filter_upwards with ω
        exact (hPoint' ω).symm
  let μU : Measure (Fin 2 → ℝ) := P.map U
  let μV : Measure (Fin 2 → ℝ) := P'.map V
  have hμU : IsFiniteMeasure μU := by dsimp [μU]; infer_instance
  have hμV : IsFiniteMeasure μV := by dsimp [μV]; infer_instance
  letI := hμU
  letI := hμV
  have hsupportU : μU (Set.Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hU (MeasurableSet.compl measurableSet_Icc)]
    apply (measure_eq_zero_iff_ae_notMem).2
    filter_upwards with ω
    exact fun hmem => hmem (hUbounds ω)
  have hsupportV : μV (Set.Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hV (MeasurableSet.compl measurableSet_Icc)]
    apply (measure_eq_zero_iff_ae_notMem).2
    filter_upwards with ω
    exact fun hmem => hmem (hVbounds ω)
  have hmapUV : μU = μV :=
    LISPowerLaw.Proofs.PoissonRM.measure_eq_of_moments_eq_pi hsupportU hsupportV hMom
  let Pos : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ : Fin 2 => Set.Ioi (0 : ℝ))
  have hPos : MeasurableSet Pos :=
    MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioi)
  let ePos : (Fin 2 → ℝ) ≃ᵐ Pos := MeasurableEquiv.mk
    { toFun := fun x => ⟨fun i => Real.exp (-x i), by
          intro i hi
          exact Real.exp_pos _⟩
      invFun := fun x i => -Real.log (x.1 i)
      left_inv := by intro x; funext i; simp
      right_inv := by
        intro x
        apply Subtype.ext
        funext i
        change Real.exp (-(-Real.log (x.1 i))) = x.1 i
        rw [neg_neg]
        exact Real.exp_log (x.2 i (Set.mem_univ i)) }
    (by
      apply Measurable.subtype_mk
      apply measurable_pi_iff.mpr
      intro i
      exact (Real.continuous_exp.measurable.comp measurable_neg).comp
        (measurable_pi_apply i))
    (by
      apply measurable_pi_iff.mpr
      intro i
      exact measurable_neg.comp
        (Real.measurable_log.comp ((measurable_pi_apply i).comp measurable_subtypeVal)))
  let ePosEmbed : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x => (ePos x).1
  have hePosEmbed : MeasurableEmbedding ePosEmbed :=
    (MeasurableEmbedding.subtypeVal hPos).comp ePos.measurableEmbedding
  have hMapExp : P.map (fun ω => ePosEmbed (X ω)) =
      P'.map (fun ω => ePosEmbed (Y ω)) := by
    simpa [μU, μV, ePosEmbed, ePos, U, V] using hmapUV
  have hMapExp' : (P.map X).map ePosEmbed = (P'.map Y).map ePosEmbed := by
    rw [AEMeasurable.map_map_of_aemeasurable hePosEmbed.measurable.aemeasurable hX,
      AEMeasurable.map_map_of_aemeasurable hePosEmbed.measurable.aemeasurable hY]
    exact hMapExp
  have hmapX : P.map X = P'.map Y := hePosEmbed.map_injective hMapExp'
  exact ⟨hX, hmapX⟩

set_option linter.style.haveILetI false in
theorem IsLaplacePRM.hasLaw_time_slab_pair_stationary
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {N : Ω → Measure (ℝ≥0 × E)}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod μ))
    (hNm : AEMeasurable N P)
    (g : E → ℝ) (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y)
    (hgi : Integrable (fun y => 1 - Real.exp (-g y)) μ)
    (A : Set E) (hA : MeasurableSet A) (hAfin : μ A ≠ ∞)
    (s u : ℝ≥0) :
    HasLaw (fun ω : Ω =>
      ((∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ u}, ENNReal.ofReal (g z.2) ∂
        ((N ω).restrict (Set.Ici s ×ˢ Set.univ)).map
          (Prod.map (fun v : ℝ≥0 => v - s) (id : E → E))).toReal,
       ((((N ω).restrict (Set.Ici s ×ˢ Set.univ)).map
          (Prod.map (fun v : ℝ≥0 => v - s) (id : E → E)))
          {z : ℝ≥0 × E | z.1 ≤ u ∧ z.2 ∈ A}).toReal))
      (P.map (fun ω : Ω =>
        ((∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ u}, ENNReal.ofReal (g z.2) ∂N ω).toReal,
        (N ω {z : ℝ≥0 × E | z.1 ≤ u ∧ z.2 ∈ A}).toReal))) P := by
  classical
  let S : Set (ℝ≥0 × E) := {z | z.1 ≤ u}
  let B : Set (ℝ≥0 × E) := Set.Ici s ×ˢ Set.univ
  let T : (ℝ≥0 × E) → (ℝ≥0 × E) :=
    Prod.map (fun v : ℝ≥0 => v - s) (id : E → E)
  let Nshift : Ω → Measure (ℝ≥0 × E) := fun ω => ((N ω).restrict B).map T
  let X : Ω → Fin 2 → ℝ := fun ω i => if i = 0 then
    (∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ u}, ENNReal.ofReal (g z.2) ∂Nshift ω).toReal
    else (Nshift ω {z | z.1 ≤ u ∧ z.2 ∈ A}).toReal
  let Y : Ω → Fin 2 → ℝ := fun ω i => if i = 0 then
    (∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ u}, ENNReal.ofReal (g z.2) ∂N ω).toReal
    else (N ω {z : ℝ≥0 × E | z.1 ≤ u ∧ z.2 ∈ A}).toReal
  have hC : MeasurableSet {z : ℝ≥0 × E | z.1 ≤ u ∧ z.2 ∈ A} :=
    (measurableSet_le measurable_fst measurable_const).inter (hA.preimage measurable_snd)
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_const
  have hLintFull : Measurable (fun m : Measure (ℝ≥0 × E) =>
      ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (g z.2)) z ∂m) :=
    Measure.measurable_lintegral
      ((ENNReal.measurable_ofReal.comp (hg.comp measurable_snd)).indicator
        hS)
  have hCountMeas : Measurable (fun m : Measure (ℝ≥0 × E) =>
      m {z : ℝ≥0 × E | z.1 ≤ u ∧ z.2 ∈ A}) := Measure.measurable_coe hC
  have hB : MeasurableSet B := MeasurableSet.prod measurableSet_Ici MeasurableSet.univ
  have hT : Measurable T := (measurable_sub_const s).prodMap measurable_id
  have hNshiftPRM : IsLaplacePRM Nshift P (lebesgueNNRealM.prod μ) := by
    simpa [Nshift, B, T] using IsLaplacePRM.timeShift_restrict hN s
  have hNrestrictedMeas : AEMeasurable (fun ω => (N ω).restrict B) P :=
    LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.aemeasurable_restrict hNm hB
  have hNshiftMeas : AEMeasurable Nshift P := by
    dsimp [Nshift]
    exact (Measure.measurable_map T hT).comp_aemeasurable hNrestrictedMeas
  have hX : AEMeasurable X P := by
    apply aemeasurable_pi_iff.mpr
    intro i
    by_cases hi : i = 0
    · subst i
      simp only [X, ite_eq_left rfl]
      have hfull : AEMeasurable (fun ω =>
          ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (g z.2)) z ∂Nshift ω) P :=
        hLintFull.comp_aemeasurable hNshiftMeas
      have heq : (fun ω => ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (g z.2)) z
          ∂Nshift ω) =ᵐ[P] fun ω =>
          ∫⁻ z in S, ENNReal.ofReal (g z.2) ∂Nshift ω := by
        filter_upwards with ω
        exact lintegral_indicator hS _
      exact ENNReal.measurable_toReal.comp_aemeasurable (hfull.congr heq)
    · simp only [X, ite_eq_right hi]
      exact ENNReal.measurable_toReal.comp_aemeasurable (hCountMeas.comp_aemeasurable hNshiftMeas)
  have hY : AEMeasurable Y P := by
    apply aemeasurable_pi_iff.mpr
    intro i
    by_cases hi : i = 0
    · subst i
      simp only [Y, ite_eq_left rfl]
      have hfull : AEMeasurable (fun ω =>
          ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (g z.2)) z ∂N ω) P :=
        hLintFull.comp_aemeasurable hNm
      have heq : (fun ω => ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (g z.2)) z
          ∂N ω) =ᵐ[P] fun ω =>
          ∫⁻ z in S, ENNReal.ofReal (g z.2) ∂N ω := by
        filter_upwards with ω
        exact lintegral_indicator hS _
      exact ENNReal.measurable_toReal.comp_aemeasurable (hfull.congr heq)
    · simp only [Y, ite_eq_right hi]
      exact ENNReal.measurable_toReal.comp_aemeasurable (hCountMeas.comp_aemeasurable hNm)
  have hXnonneg (ω : Ω) (i : Fin 2) : 0 ≤ X ω i := by
    by_cases hi : i = 0 <;> simp [X, hi]
  have hYnonneg (ω : Ω) (i : Fin 2) : 0 ≤ Y ω i := by
    by_cases hi : i = 0 <;> simp [Y, hi]
  have hcomb : ∀ k : Fin 2 → ℕ,
      HasLaw (fun ω => (k 0 : ℝ) * X ω 0 + (k 1 : ℝ) * X ω 1)
        (P.map fun ω => (k 0 : ℝ) * Y ω 0 + (k 1 : ℝ) * Y ω 1) P := by
    intro k
    have hscalar := IsLaplacePRM.hasLaw_time_slab_combo hNshiftPRM hN
      hNshiftMeas hNm g hg hg0 hgi A hA hAfin u (k 0) (k 1)
    simpa [X, Y, Nshift] using hscalar
  haveI : IsProbabilityMeasure P := ⟨hN.1.measure_univ⟩
  have hpair := hasLaw_pair_of_linear_combination_laws X Y hX hY
    hXnonneg hYnonneg hcomb
  let pairize : (Fin 2 → ℝ) → ℝ × ℝ := fun v => (v 0, v 1)
  have hpairize : Measurable pairize := by fun_prop
  have hmapLaw : HasLaw (fun ω => pairize (X ω))
      (P.map fun ω => pairize (Y ω)) P := by
    refine ⟨hpairize.comp_aemeasurable hpair.aemeasurable, ?_⟩
    calc
      P.map (fun ω => pairize (X ω)) = (P.map X).map pairize :=
        (hpairize.aemeasurable.map_map_of_aemeasurable hX).symm
      _ = (P.map Y).map pairize := congrArg (fun m => m.map pairize) hpair.map_eq
      _ = P.map (fun ω => pairize (Y ω)) :=
        hpairize.aemeasurable.map_map_of_aemeasurable hY
  simpa [pairize, X, Y, Nshift, B, T] using hmapLaw

theorem IsLaplacePRM.hasLaw_time_slab_increment_pair
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {N : Ω → Measure (ℝ≥0 × E)}
    (hN : IsLaplacePRM N P (lebesgueNNRealM.prod μ))
    (hNm : AEMeasurable N P)
    (g : E → ℝ) (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y)
    (hgi : Integrable (fun y => 1 - Real.exp (-g y)) μ)
    (A : Set E) (hA : MeasurableSet A) (hAfin : μ A ≠ ∞)
    (s t : ℝ≥0) :
    HasLaw (fun ω =>
      ((∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ s + t}, ENNReal.ofReal (g z.2) ∂N ω).toReal -
          (∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ s}, ENNReal.ofReal (g z.2) ∂N ω).toReal,
        (N ω {z | z.1 ≤ s + t ∧ z.2 ∈ A}).toReal -
          (N ω {z | z.1 ≤ s ∧ z.2 ∈ A}).toReal))
      (P.map (fun ω =>
        ((∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ t}, ENNReal.ofReal (g z.2) ∂N ω).toReal,
          (N ω {z | z.1 ≤ t ∧ z.2 ∈ A}).toReal))) P := by
  let B : Set (ℝ≥0 × E) := Set.Ici s ×ˢ Set.univ
  let T : (ℝ≥0 × E) → (ℝ≥0 × E) :=
    Prod.map (fun v : ℝ≥0 => v - s) (id : E → E)
  let Nshift : Ω → Measure (ℝ≥0 × E) := fun ω => ((N ω).restrict B).map T
  let F : Ω → ℝ × ℝ := fun ω =>
    ((∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ t}, ENNReal.ofReal (g z.2) ∂Nshift ω).toReal,
      (Nshift ω {z | z.1 ≤ t ∧ z.2 ∈ A}).toReal)
  let G : Ω → ℝ × ℝ := fun ω =>
    ((∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ t}, ENNReal.ofReal (g z.2) ∂N ω).toReal,
      (N ω {z | z.1 ≤ t ∧ z.2 ∈ A}).toReal)
  let incPair : Ω → ℝ × ℝ := fun ω =>
    ((∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ s + t}, ENNReal.ofReal (g z.2) ∂N ω).toReal -
        (∫⁻ z in {z : ℝ≥0 × E | z.1 ≤ s}, ENNReal.ofReal (g z.2) ∂N ω).toReal,
      (N ω {z | z.1 ≤ s + t ∧ z.2 ∈ A}).toReal -
        (N ω {z | z.1 ≤ s ∧ z.2 ∈ A}).toReal)
  have hpair := IsLaplacePRM.hasLaw_time_slab_pair_stationary
    hN hNm g hg hg0 hgi A hA hAfin s t
  have hweight := IsLaplacePRM.ae_time_slab_weight_increment_eq_shifted_slab
    hN hNm g hg hg0 hgi s t
  have hcount := IsLaplacePRM.ae_time_slab_count_increment_eq_shifted_slab
    hN hNm A hA hAfin s t
  have hI : incPair =ᵐ[P] F := by
    filter_upwards [hweight, hcount] with ω hw hc
    dsimp [incPair, F, Nshift, B, T]
    exact Prod.ext hw hc
  have hpair' : HasLaw F (P.map G) P := by
    simpa [F, G, Nshift, B, T] using hpair
  exact hpair'.congr hI


end LISPowerLaw.Proofs.PoissonTime

end
