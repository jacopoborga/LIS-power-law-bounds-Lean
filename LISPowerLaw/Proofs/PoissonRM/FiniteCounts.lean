module

public import LISPowerLaw.Proofs.PoissonRM.CountLaw


@[expose] public section

namespace LISPowerLaw.Proofs.PoissonRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {N : Ω → Measure α} {P : Measure Ω} {μ : Measure α} [SigmaFinite μ]

/-- On pairwise disjoint sets, the exponential defect of a finite sum splits into the sum
of the individual defects. -/
theorem one_sub_exp_neg_sum_indicator_of_pairwise_disjoint {α : Type*} {n : ℕ}
    (B : Fin n → Set α) (a : Fin n → ℝ)
    (hdisj : Pairwise (Function.onFun Disjoint B)) (x : α) :
    1 - Real.exp (-∑ i, (B i).indicator (fun _ => a i) x) =
      ∑ i, (B i).indicator (fun _ => 1 - Real.exp (-a i)) x := by
  classical
  by_cases hx : ∃ i, x ∈ B i
  · let i : Fin n := Classical.choose hx
    have hi : x ∈ B i := Classical.choose_spec hx
    have hmem : ∀ j, x ∈ B j ↔ j = i := by
      intro j
      constructor
      · intro hj
        by_contra hji
        exact (hdisj (Ne.symm hji)).le_bot ⟨hi, hj⟩
      · rintro rfl
        exact hi
    simp [Set.indicator, hmem]
  · have hnot : ∀ i, x ∉ B i := fun i hi => hx ⟨i, hi⟩
    simp [Set.indicator, hnot]

/-- Integrating the disjoint exponential defect gives the sum of the individual intensities. -/
theorem integral_one_sub_exp_neg_sum_indicator_of_pairwise_disjoint {α : Type*}
    [MeasurableSpace α] {n : ℕ} (μ : Measure α) (B : Fin n → Set α)
    (a : Fin n → ℝ) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) (hμ : ∀ i, μ (B i) < ∞) :
    ∫ x, 1 - Real.exp (-∑ i, (B i).indicator (fun _ => a i) x) ∂μ =
      ∑ i, (μ.real (B i)) * (1 - Real.exp (-a i)) := by
  classical
  let d : Fin n → α → ℝ := fun i x => (B i).indicator (fun _ => 1 - Real.exp (-a i)) x
  have hdInt : ∀ i, Integrable (d i) μ := by
    intro i
    rw [show d i = (B i).indicator (fun _ => 1 - Real.exp (-a i)) by rfl,
      integrable_indicator_iff (hB i), integrableOn_const_iff]
    exact Or.inr (hμ i)
  calc
    _ = ∫ x, ∑ i, d i x ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      simpa [d] using one_sub_exp_neg_sum_indicator_of_pairwise_disjoint B a hdisj x
    _ = ∑ i, ∫ x, d i x ∂μ := by
      simpa using integral_finsetSum (Finset.univ : Finset (Fin n))
        (fun i _ => hdInt i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [d]
      rw [integral_indicator_const _ (hB i), smul_eq_mul]

/-- Finite-intensity coefficients make the finite disjoint test function integrable. -/
theorem integrable_sum_indicator_const_of_finite {α : Type*} [MeasurableSpace α]
    {n : ℕ} (μ : Measure α) (B : Fin n → Set α) (a : Fin n → ℝ)
    (hB : ∀ i, MeasurableSet (B i)) (hμ : ∀ i, μ (B i) < ∞) :
    Integrable (fun x => ∑ i, (B i).indicator (fun _ => a i) x) μ := by
  classical
  simpa using integrable_finsetSum (Finset.univ : Finset (Fin n)) (fun i _ => by
    rw [integrable_indicator_iff (hB i), integrableOn_const_iff]
    exact Or.inr (hμ i))

/-- Measurability of the finite disjoint test function. -/
theorem measurable_sum_indicator_const {α : Type*} [MeasurableSpace α]
    {n : ℕ} (B : Fin n → Set α) (a : Fin n → ℝ)
    (hB : ∀ i, MeasurableSet (B i)) :
    Measurable (fun x => ∑ i, (B i).indicator (fun _ => a i) x) := by
  classical
  exact Finset.measurable_sum Finset.univ (by
    intro i hi
    exact measurable_const.indicator (hB i))

/-- The Laplace functional on a finite disjoint family of weighted indicators is the
product Poisson exponent. -/
theorem IsLaplacePRM.laplace_weighted_disjoint_fin (hN : IsLaplacePRM N P μ)
    {n : ℕ} (B : Fin n → Set α) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) (hμ : ∀ i, μ (B i) < ∞)
    (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∫ ω, Real.exp (-∫ x, ∑ i, (B i).indicator (fun _ => a i) x ∂N ω) ∂P =
      Real.exp (-∑ i, (μ.real (B i)) * (1 - Real.exp (-a i))) := by
  let f : α → ℝ := fun x => ∑ i, (B i).indicator (fun _ => a i) x
  have hf : Measurable f := by
    simpa [f] using measurable_sum_indicator_const B a hB
  have hf0 : ∀ x, 0 ≤ f x := by
    intro x
    dsimp [f]
    apply Finset.sum_nonneg
    intro i hi
    by_cases hx : x ∈ B i <;> simp [Set.indicator, hx, ha i]
  have hfi : Integrable f μ := by
    simpa [f] using integrable_sum_indicator_const_of_finite μ B a hB hμ
  have hLap := (hN.2 f hf hf0 hfi).2.2
  calc
    _ = ∫ ω, Real.exp (-∫ x, f x ∂N ω) ∂P := by simp [f]
    _ = Real.exp (-∫ x, 1 - Real.exp (-f x) ∂μ) := hLap
    _ = _ := by
      rw [integral_one_sub_exp_neg_sum_indicator_of_pairwise_disjoint μ B a hB hdisj hμ]

/-- Mixed moments of the exponentiated counts on a finite disjoint family. -/
theorem IsLaplacePRM.integral_mixed_exp_count_moment_fin (hN : IsLaplacePRM N P μ)
    {n : ℕ} (B : Fin n → Set α) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) (hμ : ∀ i, μ (B i) < ∞)
    (k : Fin n → ℕ) :
    ∫ ω, ∏ i, (Real.exp (-(N ω (B i)).toReal)) ^ k i ∂P =
      Real.exp (-∑ i, (μ.real (B i)) * (1 - Real.exp (-(k i : ℝ)))) := by
  classical
  let g : Fin n → α → ℝ := fun i x => (B i).indicator (fun _ => (k i : ℝ)) x
  let f : α → ℝ := fun x => ∑ i, g i x
  have hIntAll : ∀ᵐ ω ∂P, ∀ i, Integrable (g i) (N ω) := by
    rw [ae_all_iff]
    intro i
    have hgm : Measurable (g i) := by
      simp only [g]
      exact measurable_const.indicator (hB i)
    have hg0 : ∀ x, 0 ≤ g i x := by
      intro x
      by_cases hx : x ∈ B i <;> simp [g, hx]
    have hgi : Integrable (g i) μ := by
      rw [integrable_indicator_iff (hB i), integrableOn_const_iff]
      exact Or.inr (hμ i)
    exact (hN.2 (g i) hgm hg0 hgi).1
  have hIntSum (ω : Ω) (hω : ∀ i, Integrable (g i) (N ω)) :
      ∫ x, f x ∂N ω = ∑ i, (k i : ℝ) * (N ω (B i)).toReal := by
    calc
      _ = ∑ i, ∫ x, g i x ∂N ω := by
        dsimp [f]
        exact integral_finsetSum Finset.univ (fun i _ => hω i)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [g]
        rw [integral_indicator_const _ (hB i), smul_eq_mul, Measure.real_def]
        ring
  have hpoint : (fun ω => ∏ i, (Real.exp (-(N ω (B i)).toReal)) ^ k i) =ᵐ[P]
      fun ω => Real.exp (-∫ x, f x ∂N ω) := by
    filter_upwards [hIntAll] with ω hω
    rw [hIntSum ω hω]
    simp_rw [← Real.exp_natCast_mul]
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.sum_neg_distrib]
    congr 1
    funext i
    ring
  calc
    _ = ∫ ω, Real.exp (-∫ x, f x ∂N ω) ∂P := integral_congr_ae hpoint
    _ = Real.exp (-∑ i, (μ.real (B i)) * (1 - Real.exp (-((k i : ℝ)))) ) := by
      simpa [f, g] using IsLaplacePRM.laplace_weighted_disjoint_fin hN B hB hdisj hμ
        (fun i => (k i : ℝ)) (fun i => Nat.cast_nonneg (k i))

/-- The transformed joint law of finitely many disjoint counts is the product Poisson law. -/
theorem IsLaplacePRM.map_exp_counts_fin (hN : IsLaplacePRM N P μ)
    {n : ℕ} (B : Fin n → Set α) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) (hμ : ∀ i, μ (B i) < ∞) :
    P.map (fun ω : Ω => fun i : Fin n => Real.exp (-(N ω (B i)).toReal)) =
      (Measure.pi (fun i : Fin n => poissonMeasure (μ (B i)).toNNReal)).map
        (fun z : Fin n → ℕ => fun i => Real.exp (-(z i : ℝ))) := by
  classical
  let Y : Ω → Fin n → ℝ := fun ω i => Real.exp (-(N ω (B i)).toReal)
  let Z : (Fin n → ℕ) → Fin n → ℝ := fun z i => Real.exp (-(z i : ℝ))
  let Q : Measure (Fin n → ℕ) := Measure.pi (fun i : Fin n => poissonMeasure (μ (B i)).toNNReal)
  have hcount : ∀ i, AEMeasurable (fun ω => N ω (B i)) P := by
    intro i
    exact (IsLaplacePRM.hasLaw_count hN (hB i) (ne_of_lt (hμ i))).aemeasurable
  have hT : Measurable (fun x : ℝ≥0∞ => Real.exp (-x.toReal)) := by fun_prop
  have hY : AEMeasurable Y P := by
    apply aemeasurable_pi_iff.mpr
    intro i
    exact hT.comp_aemeasurable (hcount i)
  have hZ : Measurable Z := by fun_prop
  have hYbounds (ω : Ω) : Y ω ∈ Set.Icc 0 1 := by
    change (0 ≤ Y ω) ∧ (Y ω ≤ 1)
    constructor
    · intro i
      exact Real.exp_nonneg _
    · intro i
      simp [Y, Real.exp_le_one_iff]
  have hZbounds (z : Fin n → ℕ) : Z z ∈ Set.Icc 0 1 := by
    change (0 ≤ Z z) ∧ (Z z ≤ 1)
    constructor
    · intro i
      exact Real.exp_nonneg _
    · intro i
      simp [Z, Real.exp_le_one_iff]
  have hpoly (k : Fin n → ℕ) : Measurable (fun x : Fin n → ℝ => ∏ i, x i ^ k i) := by
    fun_prop
  have hMom : ∀ k : Fin n → ℕ,
      ∫ x, ∏ i, x i ^ k i ∂P.map Y = ∫ x, ∏ i, x i ^ k i ∂Q.map Z := by
    intro k
    rw [integral_map hY (hpoly k).aestronglyMeasurable,
      integral_map hZ.aemeasurable (hpoly k).aestronglyMeasurable]
    calc
      ∫ ω, ∏ i, (Real.exp (-(N ω (B i)).toReal)) ^ k i ∂P =
          Real.exp (-∑ i, (μ.real (B i)) * (1 - Real.exp (-(k i : ℝ)))) :=
        IsLaplacePRM.integral_mixed_exp_count_moment_fin hN B hB hdisj hμ k
      _ = ∫ z : Fin n → ℕ, ∏ i, (Real.exp (-(z i : ℝ))) ^ k i ∂Q := by
        symm
        dsimp [Q]
        have hcoord (i : Fin n) :
            (∫ x : ℕ, (Real.exp (-(x : ℝ))) ^ k i ∂poissonMeasure (μ (B i)).toNNReal) =
              Real.exp (-(μ.real (B i)) * (1 - Real.exp (-(k i : ℝ)))) := by
          calc
            _ = ∫ x : ℕ, Real.exp (-(k i : ℝ) * (x : ℝ)) ∂poissonMeasure (μ (B i)).toNNReal := by
              apply integral_congr_ae
              filter_upwards with x
              rw [← Real.exp_natCast_mul]
              congr 1
              ring
            _ = Real.exp (-(((μ (B i)).toNNReal : ℝ)) *
                (1 - Real.exp (-(k i : ℝ)))) := by
              rw [integral_exp_neg_poissonMeasure]
            _ = _ := by
              have hcoef : (((μ (B i)).toNNReal : ℝ)) = μ.real (B i) := by
                rw [ENNReal.coe_toNNReal_eq_toReal, Measure.real_def]
              rw [hcoef]
        calc
          _ = ∏ i, ∫ x : ℕ, (Real.exp (-(x : ℝ))) ^ k i ∂poissonMeasure (μ (B i)).toNNReal :=
            MeasureTheory.integral_fintype_prod_eq_prod _
          _ = ∏ i, Real.exp (-(μ.real (B i)) * (1 - Real.exp (-(k i : ℝ)))) := by
            apply Finset.prod_congr rfl
            intro i hi
            exact hcoord i
          _ = _ := by
            rw [← Real.exp_sum]
            congr 1
            calc
              ∑ i, -μ.real (B i) * (1 - Real.exp (-(k i : ℝ))) =
                  ∑ i, -(μ.real (B i) * (1 - Real.exp (-(k i : ℝ)))) := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    ring
              _ = -∑ i, μ.real (B i) * (1 - Real.exp (-(k i : ℝ))) :=
                by rw [Finset.sum_neg_distrib]
  have hsupportY : (P.map Y) (Set.Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hY (MeasurableSet.compl measurableSet_Icc)]
    apply (measure_eq_zero_iff_ae_notMem).2
    filter_upwards with ω
    exact fun hm => hm (hYbounds ω)
  have hsupportZ : (Q.map Z) (Set.Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hZ.aemeasurable
      (MeasurableSet.compl measurableSet_Icc)]
    apply (measure_eq_zero_iff_ae_notMem).2
    filter_upwards with z
    exact fun hm => hm (hZbounds z)
  have huniq : P.map Y = Q.map Z := by
    have hPprob : IsProbabilityMeasure P := hN.1
    have hQprob : IsProbabilityMeasure Q := by
      dsimp [Q]
      infer_instance
    exact measure_eq_of_moments_eq_pi hsupportY hsupportZ hMom
  simpa [Y, Z, Q] using huniq

/-- The joint law of finitely many disjoint counts is the product of their Poisson laws. -/
theorem IsLaplacePRM.map_counts_fin (hN : IsLaplacePRM N P μ)
    {n : ℕ} (B : Fin n → Set α) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) (hμ : ∀ i, μ (B i) < ∞) :
    P.map (fun ω : Ω => fun i : Fin n => N ω (B i)) =
      (Measure.pi (fun i : Fin n => poissonMeasure (μ (B i)).toNNReal)).map
        (fun z : Fin n → ℕ => fun i => (z i : ℝ≥0∞)) := by
  classical
  let T : ℝ≥0∞ → ℝ := fun x => Real.exp (-x.toReal)
  let U : ℝ → ℝ≥0∞ := fun y =>
    if y = 0 then ∞ else ENNReal.ofReal (-Real.log y)
  let Y : Ω → Fin n → ℝ := fun ω i => T (N ω (B i))
  let Z : (Fin n → ℕ) → Fin n → ℝ := fun z i => Real.exp (-(z i : ℝ))
  let V : (Fin n → ℝ) → Fin n → ℝ≥0∞ := fun x i => U (x i)
  let W : (Fin n → ℕ) → Fin n → ℝ≥0∞ := fun z i => (z i : ℝ≥0∞)
  let Q : Measure (Fin n → ℕ) := Measure.pi (fun i : Fin n => poissonMeasure (μ (B i)).toNNReal)
  have hY : AEMeasurable Y P := by
    apply aemeasurable_pi_iff.mpr
    intro i
    have hcount := (IsLaplacePRM.hasLaw_count hN (hB i) (ne_of_lt (hμ i))).aemeasurable
    have hT : Measurable T := by
      exact Real.continuous_exp.measurable.comp
        (measurable_neg.comp ENNReal.measurable_toReal)
    exact hT.comp_aemeasurable hcount
  have hZ : Measurable Z := by fun_prop
  have hU : Measurable U := by
    apply Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const
    exact ENNReal.measurable_ofReal.comp (measurable_neg.comp Real.measurable_log)
  have hV : Measurable V := by
    apply measurable_pi_iff.mpr
    intro i
    exact hU.comp (measurable_pi_apply i)
  have hW : Measurable W := by fun_prop
  have hFinite : ∀ᵐ ω ∂P, ∀ i, N ω (B i) ≠ ∞ := by
    rw [ae_all_iff]
    intro i
    let g : α → ℝ := (B i).indicator (fun _ => (1 : ℝ))
    have hgm : Measurable g := measurable_const.indicator (hB i)
    have hg0 : ∀ x, 0 ≤ g x := by
      intro x
      by_cases hx : x ∈ B i <;> simp [g, hx]
    have hgi : Integrable g μ := by
      rw [integrable_indicator_iff (hB i), integrableOn_const_iff]
      exact Or.inr (hμ i)
    have hae := (hN.2 g hgm hg0 hgi).1
    filter_upwards [hae] with ω hω
    have hOn : IntegrableOn (fun _ : α => (1 : ℝ)) (B i) (N ω) :=
      (integrable_indicator_iff (hB i)).mp hω
    have hfin := (integrableOn_const_iff (μ := N ω) (s := B i)
      (C := (1 : ℝ))).mp hOn
    have hone : ‖(1 : ℝ)‖ₑ ≠ 0 := by simp
    rcases hfin with hzero | hfin
    · exact (hone hzero).elim
    · exact (lt_top_iff_ne_top).mp hfin
  have hUinv (x : ℝ≥0∞) (hx : x ≠ ∞) : U (T x) = x := by
    have hxpos : Real.exp (-x.toReal) ≠ 0 := Real.exp_ne_zero _
    simp [U, T, hxpos, ENNReal.ofReal_toReal hx, Real.log_exp]
  have hSourceAE : (V ∘ Y) =ᵐ[P] (fun ω i => N ω (B i)) := by
    filter_upwards [hFinite] with ω hω
    funext i
    simp only [Function.comp_apply, V, Y]
    exact hUinv _ (hω i)
  have hSourceMap : P.map (fun ω i => N ω (B i)) = (P.map Y).map V := by
    calc
      _ = P.map (V ∘ Y) := (Measure.map_congr hSourceAE).symm
      _ = (P.map Y).map V :=
        (AEMeasurable.map_map_of_aemeasurable hV.aemeasurable hY).symm
  have hTargetAE : (V ∘ Z) =ᵐ[Q] W := by
    filter_upwards with z
    funext i
    dsimp [V, W, Z, U, T]
    have hexp : Real.exp (-(z i : ℝ)) ≠ 0 := Real.exp_ne_zero _
    simp [hexp, ENNReal.ofReal_natCast, Real.log_exp]
  have hTargetMap : Q.map W = (Q.map Z).map V := by
    calc
      _ = Q.map (V ∘ Z) := Measure.map_congr hTargetAE.symm
      _ = (Q.map Z).map V :=
        (AEMeasurable.map_map_of_aemeasurable hV.aemeasurable hZ.aemeasurable).symm
  have hVectorLaw : P.map Y = Q.map Z := IsLaplacePRM.map_exp_counts_fin hN B hB hdisj hμ
  have hPush : Q.map W = Measure.pi (fun i : Fin n =>
      (poissonMeasure (μ (B i)).toNNReal).map (fun k : ℕ => (k : ℝ≥0∞))) := by
    change (Measure.pi (fun i : Fin n => poissonMeasure (μ (B i)).toNNReal)).map
      (fun z i => (fun k : ℕ => (k : ℝ≥0∞)) (z i)) = _
    exact Measure.pi_map_pi (fun i =>
      (show AEMeasurable (fun k : ℕ => (k : ℝ≥0∞)) _ from by fun_prop))
  rw [hSourceMap, hVectorLaw, hTargetMap.symm, hPush]

/-- Counts on a finite pairwise disjoint family are independent. -/
theorem IsLaplacePRM.iIndepFun_count_fin (hN : IsLaplacePRM N P μ)
    {n : ℕ} (B : Fin n → Set α) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) (hμ : ∀ i, μ (B i) < ∞) :
    iIndepFun (fun i ω => N ω (B i)) P := by
  classical
  have hcount : ∀ i, AEMeasurable (fun ω => N ω (B i)) P := by
    intro i
    exact (IsLaplacePRM.hasLaw_count hN (hB i) (ne_of_lt (hμ i))).aemeasurable
  have hvec : AEMeasurable (fun ω i => N ω (B i)) P := aemeasurable_pi_iff.mpr hcount
  have hLaw := IsLaplacePRM.map_counts_fin hN B hB hdisj hμ
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let R : Fin n → Set ℝ≥0∞ := fun i => if i ∈ S then sets i else Set.univ
  have hR : ∀ i, MeasurableSet (R i) := by
    intro i
    by_cases hi : i ∈ S
    · simp [R, hi, hsets i hi]
    · simp [R, hi]
  have hpre :
      (fun ω i => N ω (B i)) ⁻¹' Set.univ.pi R =
        ⋂ i ∈ S, (fun ω => N ω (B i)) ⁻¹' sets i := by
    ext ω
    simp [R, Set.mem_pi]
  let ν : Fin n → Measure ℝ≥0∞ := fun i =>
    (poissonMeasure (μ (B i)).toNNReal).map (fun k : ℕ => (k : ℝ≥0∞))
  calc
    P (⋂ i ∈ S, (fun ω => N ω (B i)) ⁻¹' sets i) =
        (P.map (fun ω i => N ω (B i))) (Set.univ.pi R) := by
          rw [← hpre, Measure.map_apply_of_aemeasurable hvec (MeasurableSet.univ_pi hR)]
    _ = (Measure.pi ν) (Set.univ.pi R) := by
      rw [hLaw, Measure.pi_map_pi (fun i =>
        (show Measurable (fun k : ℕ => (k : ℝ≥0∞)) from by fun_prop).aemeasurable)]
    _ = ∏ i ∈ S, P ((fun ω => N ω (B i)) ⁻¹' sets i) := by
      rw [Measure.pi_pi]
      calc
        ∏ i, ν i (R i) = ∏ i, if i ∈ S then ν i (sets i) else 1 := by
          apply Finset.prod_congr rfl
          intro i hi
          by_cases his : i ∈ S
          · simp [R, his]
          · have hνuniv : ν i Set.univ = 1 := by
              dsimp [ν]
              rw [Measure.map_apply_of_aemeasurable (by fun_prop) MeasurableSet.univ]
              simp
            simp [R, his, hνuniv]
        _ = ∏ i ∈ S, ν i (sets i) := Finset.prod_ite_mem_eq S _
        _ = ∏ i ∈ S, P ((fun ω => N ω (B i)) ⁻¹' sets i) := by
          apply Finset.prod_congr rfl
          intro i hi
          change ((poissonMeasure (μ (B i)).toNNReal).map
            (fun k : ℕ => (k : ℝ≥0∞))) (sets i) = _
          rw [← (IsLaplacePRM.hasLaw_count hN (hB i) (ne_of_lt (hμ i))).map_eq,
            Measure.map_apply_of_aemeasurable (hcount i) (hsets i hi)]
end LISPowerLaw.Proofs.PoissonRM

end
