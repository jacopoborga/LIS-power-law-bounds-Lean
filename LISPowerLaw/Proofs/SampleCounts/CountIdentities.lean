module

public import Mathlib

/-! Finite-cardinality normal forms used by the sample-count estimates. -/

@[expose] public section

namespace LISPowerLaw.Proofs.SampleCounts

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem ncard_finset_filter_eq_sum_indicator {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (Set.ncard {j : Fin n | p j} : ℕ) = ∑ j : Fin n, if p j then 1 else 0 := by
  classical
  rw [Set.ncard_eq_toFinset_card]
  simp
theorem exp_ncard_finset_filter_eq_chernoff_prod {n : ℕ} (p : Fin n → Prop)
    [DecidablePred p] :
    Real.exp ((Set.ncard {j : Fin n | p j} : ℕ) : ℝ) =
      ∏ j : Fin n, (1 + (Real.exp 1 - 1) * if p j then 1 else 0) := by
  rw [ncard_finset_filter_eq_sum_indicator]
  push_cast
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j hj
  by_cases hp : p j <;> simp [hp]

theorem exp_neg_ncard_finset_filter_eq_prod {n : ℕ} (p : Fin n → Prop)
    [DecidablePred p] :
    Real.exp (-((Set.ncard {j : Fin n | p j} : ℕ) : ℝ)) =
      ∏ j : Fin n, (1 - (1 - Real.exp (-1)) * if p j then 1 else 0) := by
  rw [ncard_finset_filter_eq_sum_indicator]
  push_cast
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j hj
  by_cases hp : p j <;> simp [hp]

theorem integral_finPi_prod_eq_prod_integral {n : ℕ} (f : I → ℝ)
    :
    ∫ w : Fin n → I, ∏ j : Fin n, f (w j) ∂Measure.pi (fun _ : Fin n => (volume : Measure I)) =
      (∫ t : I, f t ∂(volume : Measure I)) ^ n := by
  rw [MeasureTheory.integral_fintype_prod_eq_prod (fun _ : Fin n => f)]
  simp [Finset.prod_const, Fintype.card_fin]

theorem integral_infinitePi_fin_prod_eq_pow {n : ℕ} (f : I → ℝ) (hf : Measurable f) :
    ∫ w : ℕ → I, ∏ j : Fin n, f (w j) ∂
      Measure.infinitePi (fun _ : ℕ => (volume : Measure I)) =
      (∫ t : I, f t ∂(volume : Measure I)) ^ n := by
  let ev : (ℕ → I) → (Fin n → I) := fun w j => w j
  have hev : Measurable ev := by fun_prop
  have hmap : (Measure.infinitePi (fun _ : ℕ => (volume : Measure I))).map ev =
      Measure.pi (fun _ : Fin n => (volume : Measure I)) := by
    dsimp [ev]
    rw [Measure.map_infinitePi_infinitePi_of_inj
      (f := fun j : Fin n => (j : ℕ)) Fin.val_injective,
      Measure.infinitePi_eq_pi]
  let g : (Fin n → I) → ℝ := fun w => ∏ j : Fin n, f (w j)
  have hg : AEStronglyMeasurable g
      ((Measure.infinitePi (fun _ : ℕ => (volume : Measure I))).map ev) := by
    rw [hmap]
    exact (by fun_prop : Measurable g).aestronglyMeasurable
  change ∫ w, g (ev w) ∂Measure.infinitePi (fun _ : ℕ => (volume : Measure I)) = _
  rw [← MeasureTheory.integral_map hev.aemeasurable hg, hmap]
  exact integral_finPi_prod_eq_prod_integral f

theorem integral_one_add_const_indicator {B : Set I} (hB : MeasurableSet B) (c : ℝ) :
    ∫ t : I, 1 + c * B.indicator (fun _ => 1) t ∂(volume : Measure I) =
      1 + c * (volume B).toReal := by
  have hconst : Integrable (fun _ : I => (1 : ℝ)) (volume : Measure I) := integrable_const _
  have hind : Integrable (B.indicator (fun _ : I => (1 : ℝ))) (volume : Measure I) := by
    rw [integrable_indicator_iff hB]
    exact integrable_const _
  rw [integral_add hconst (hind.const_mul c), integral_const_mul,
    integral_indicator_const (1 : ℝ) hB]
  simp [Measure.real_def]

theorem integral_one_sub_const_indicator {B : Set I} (hB : MeasurableSet B) (c : ℝ) :
    ∫ t : I, 1 - c * B.indicator (fun _ => 1) t ∂(volume : Measure I) =
      1 - c * (volume B).toReal := by
  have hconst : Integrable (fun _ : I => (1 : ℝ)) (volume : Measure I) := integrable_const _
  have hind : Integrable (B.indicator (fun _ : I => (1 : ℝ))) (volume : Measure I) := by
    rw [integrable_indicator_iff hB]
    exact integrable_const _
  rw [integral_sub hconst (hind.const_mul c), integral_const_mul,
    integral_indicator_const (1 : ℝ) hB]
  simp [Measure.real_def]

theorem integral_exp_iid_count_le {B : Set I} (hB : MeasurableSet B) (n : ℕ) :
    ∫ w : ℕ → I, Real.exp ((Set.ncard {j : Fin n | w j ∈ B} : ℕ) : ℝ) ∂
      Measure.infinitePi (fun _ : ℕ => (volume : Measure I)) ≤
      Real.exp ((Real.exp 1 - 1) * n * (volume B).toReal) := by
  classical
  let c : ℝ := Real.exp 1 - 1
  let f : I → ℝ := fun t => 1 + c * B.indicator (fun _ => 1) t
  have hf : Measurable f := by
    exact measurable_const.add (measurable_const.mul (measurable_const.indicator hB))
  have hpoint : ∀ w : ℕ → I,
      Real.exp ((Set.ncard {j : Fin n | w j ∈ B} : ℕ) : ℝ) =
        ∏ j : Fin n, f (w j) := by
    intro w
    simpa [f, c, Set.indicator_apply] using
      (exp_ncard_finset_filter_eq_chernoff_prod (n := n) (fun j => w j ∈ B))
  calc
    _ = ∫ w : ℕ → I, ∏ j : Fin n, f (w j) ∂
        Measure.infinitePi (fun _ : ℕ => (volume : Measure I)) := by
          apply integral_congr_ae
          exact ae_of_all _ hpoint
    _ = (∫ t : I, f t ∂(volume : Measure I)) ^ n :=
          integral_infinitePi_fin_prod_eq_pow f hf
    _ = (1 + c * (volume B).toReal) ^ n := by
          rw [integral_one_add_const_indicator hB c]
    _ ≤ Real.exp ((Real.exp 1 - 1) * n * (volume B).toReal) := by
          have hp : 0 ≤ c * (volume B).toReal := by
            dsimp [c]
            exact mul_nonneg (by nlinarith [Real.add_one_le_exp (1 : ℝ)]) (by positivity)
          have hbase : 0 ≤ 1 + c * (volume B).toReal := by positivity
          have hle : 1 + c * (volume B).toReal ≤ Real.exp (c * (volume B).toReal) := by
            simpa [add_comm] using Real.add_one_le_exp (c * (volume B).toReal)
          calc
            _ ≤ Real.exp (c * (volume B).toReal) ^ n := pow_le_pow_left₀ hbase hle n
            _ = Real.exp ((n : ℝ) * (c * (volume B).toReal)) := by rw [Real.exp_natCast_mul]
            _ = Real.exp ((Real.exp 1 - 1) * n * (volume B).toReal) := by
                  congr 1
                  simp [c, mul_assoc, mul_comm]

theorem integral_exp_neg_iid_count_le {B : Set I} (hB : MeasurableSet B) (n : ℕ) :
    ∫ w : ℕ → I, Real.exp (-((Set.ncard {j : Fin n | w j ∈ B} : ℕ) : ℝ)) ∂
      Measure.infinitePi (fun _ : ℕ => (volume : Measure I)) ≤
      Real.exp (-(1 - Real.exp (-1)) * n * (volume B).toReal) := by
  classical
  let a : ℝ := 1 - Real.exp (-1)
  let f : I → ℝ := fun t => 1 - a * B.indicator (fun _ => 1) t
  have hf : Measurable f := by
    exact measurable_const.sub (measurable_const.mul (measurable_const.indicator hB))
  have hpoint (w : ℕ → I) :
      Real.exp (-((Set.ncard {j : Fin n | w j ∈ B} : ℕ) : ℝ)) =
        ∏ j : Fin n, f (w j) := by
    simpa [f, a, Set.indicator_apply] using
      (exp_neg_ncard_finset_filter_eq_prod (n := n) (fun j => w j ∈ B))
  calc
    _ = ∫ w : ℕ → I, ∏ j : Fin n, f (w j) ∂
        Measure.infinitePi (fun _ : ℕ => (volume : Measure I)) := by
          apply integral_congr_ae
          exact ae_of_all _ hpoint
    _ = (∫ t : I, f t ∂(volume : Measure I)) ^ n :=
          integral_infinitePi_fin_prod_eq_pow f hf
    _ = (1 - a * (volume B).toReal) ^ n := by
          rw [integral_one_sub_const_indicator hB a]
    _ ≤ Real.exp (-(1 - Real.exp (-1)) * n * (volume B).toReal) := by
          have ha0 : 0 ≤ a := by
            dsimp [a]
            have he : Real.exp (-1) ≤ 1 := by
              calc Real.exp (-1) ≤ Real.exp 0 := Real.exp_le_exp_of_le (by norm_num)
                _ = 1 := Real.exp_zero
            linarith
          have ha1 : a ≤ 1 := by
            dsimp [a]
            linarith [Real.exp_pos (-1)]
          have hp0 : 0 ≤ (volume B).toReal := ENNReal.toReal_nonneg
          have hp1 : (volume B).toReal ≤ 1 := measureReal_le_one
          have hy1 : a * (volume B).toReal ≤ 1 := by
            calc
              a * (volume B).toReal ≤ 1 * (volume B).toReal :=
                mul_le_mul_of_nonneg_right ha1 hp0
              _ ≤ 1 := by simpa using hp1
          have hbase : 0 ≤ 1 - a * (volume B).toReal := by linarith
          have hle : 1 - a * (volume B).toReal ≤ Real.exp (-a * (volume B).toReal) := by
            simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-a * (volume B).toReal)
          calc
            _ ≤ Real.exp (-a * (volume B).toReal) ^ n := pow_le_pow_left₀ hbase hle n
            _ = Real.exp ((n : ℝ) * (-a * (volume B).toReal)) := by rw [Real.exp_natCast_mul]
            _ = Real.exp (-(1 - Real.exp (-1)) * n * (volume B).toReal) := by
                  congr 1
                  simp [a, mul_assoc, mul_comm]

theorem measure_iid_count_ge_le {B : Set I} (hB : MeasurableSet B) (n : ℕ) (x : ℝ) :
    (Measure.infinitePi (fun _ : ℕ => (volume : Measure I)))
      {w | x ≤ ((Set.ncard {j : Fin n | w j ∈ B} : ℕ) : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-x) *
        Real.exp ((Real.exp 1 - 1) * n * (volume B).toReal)) := by
  classical
  let N : (ℕ → I) → ℕ := fun w => ∑ j : Fin n, if w j ∈ B then 1 else 0
  let Y : (ℕ → I) → ℝ := fun w => Real.exp (N w : ℝ)
  let μ := Measure.infinitePi (fun _ : ℕ => (volume : Measure I))
  have hN_eq (w : ℕ → I) :
      N w = Set.ncard {j : Fin n | w j ∈ B} := by
    exact (ncard_finset_filter_eq_sum_indicator (fun j => w j ∈ B)).symm
  have hN_le (w : ℕ → I) : N w ≤ n := by
    dsimp [N]
    calc
      (∑ j : Fin n, if w j ∈ B then 1 else 0) ≤ ∑ _j : Fin n, 1 :=
        Finset.sum_le_sum fun j _ => by split_ifs <;> omega
      _ = n := by simp
  have hN_meas : Measurable N := by
    dsimp [N]
    refine Finset.measurable_sum _ ?_
    intro j hj
    exact Measurable.ite (hB.preimage (measurable_pi_apply (j : ℕ)))
      measurable_const measurable_const
  have hY_meas : Measurable Y := by
    dsimp [Y]
    exact Real.measurable_exp.comp (by fun_prop)
  have hY_int : Integrable Y μ := by
    refine Integrable.mono' (integrable_const (Real.exp (n : ℝ))) hY_meas.aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp_of_le (by exact_mod_cast hN_le w)
  have hY_moment :
      ∫ w, Y w ∂μ ≤ Real.exp ((Real.exp 1 - 1) * n * (volume B).toReal) := by
    have h := integral_exp_iid_count_le hB n
    simpa only [Y, hN_eq] using h
  have hY_nonneg : 0 ≤ᵐ[μ] Y := ae_of_all _ (fun w => Real.exp_nonneg _)
  have hlin :
      ∫⁻ w, ENNReal.ofReal (Y w) ∂μ ≤
        ENNReal.ofReal (Real.exp ((Real.exp 1 - 1) * n * (volume B).toReal)) := by
    calc
      _ = ENNReal.ofReal (∫ w, Y w ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hY_int hY_nonneg).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hY_moment
  have hmark := mul_meas_ge_le_lintegral₀ (μ := μ)
    (ENNReal.measurable_ofReal.comp_aemeasurable hY_meas.aemeasurable)
    (ENNReal.ofReal (Real.exp x))
  have hset :
      {w | ENNReal.ofReal (Real.exp x) ≤ ENNReal.ofReal (Y w)} =
        {w | x ≤ ((Set.ncard {j : Fin n | w j ∈ B} : ℕ) : ℝ)} := by
    ext w
    simp only [Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _),
      Real.exp_le_exp, Y, hN_eq]
  have hmark' := hmark
  change ENNReal.ofReal (Real.exp x) * μ {w | ENNReal.ofReal (Real.exp x) ≤ ENNReal.ofReal (Y w)} ≤
    ∫⁻ w, ENNReal.ofReal (Y w) ∂μ at hmark'
  rw [hset] at hmark'
  have hprod := hmark'.trans hlin
  have hpos : ENNReal.ofReal (Real.exp x) ≠ 0 := by positivity
  have hprod' :
      μ {w | x ≤ ((Set.ncard {j : Fin n | w j ∈ B} : ℕ) : ℝ)} *
        ENNReal.ofReal (Real.exp x) ≤
          ENNReal.ofReal (Real.exp ((Real.exp 1 - 1) * n * (volume B).toReal)) := by
    calc
      _ = ENNReal.ofReal (Real.exp x) *
          μ {w | x ≤ ((Set.ncard {j : Fin n | w j ∈ B} : ℕ) : ℝ)} := mul_comm _ _
      _ ≤ _ := hprod
  have hdiv := (ENNReal.le_div_iff_mul_le (Or.inl hpos)
    (Or.inl ENNReal.ofReal_ne_top)).2 hprod'
  have hconvert :
      ENNReal.ofReal (Real.exp ((Real.exp 1 - 1) * n * (volume B).toReal)) /
          ENNReal.ofReal (Real.exp x) =
        ENNReal.ofReal (Real.exp (-x) *
          Real.exp ((Real.exp 1 - 1) * n * (volume B).toReal)) := by
    rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos x)]
    congr 1
    rw [Real.exp_neg]
    ring
  rw [hconvert] at hdiv
  exact hdiv

theorem measure_iid_count_lt_le {B : Set I} (hB : MeasurableSet B)
    (q : ℝ) (hq : q ≤ (volume B).toReal) (n : ℕ) (x : ℝ) :
    (Measure.infinitePi (fun _ : ℕ => (volume : Measure I)))
      {w | ((Set.ncard {j : Fin n | w j ∈ B} : ℕ) : ℝ) < x} ≤
      ENNReal.ofReal (Real.exp x * Real.exp (-(1 - Real.exp (-1)) * n * q)) := by
  classical
  let N : (ℕ → I) → ℕ := fun w => ∑ j : Fin n, if w j ∈ B then 1 else 0
  let Y : (ℕ → I) → ℝ := fun w => Real.exp (-((N w : ℕ) : ℝ))
  let μ := Measure.infinitePi (fun _ : ℕ => (volume : Measure I))
  have hN_eq (w : ℕ → I) :
      N w = Set.ncard {j : Fin n | w j ∈ B} := by
    exact (ncard_finset_filter_eq_sum_indicator (fun j => w j ∈ B)).symm
  have hN_meas : Measurable N := by
    dsimp [N]
    refine Finset.measurable_sum _ ?_
    intro j hj
    exact Measurable.ite (hB.preimage (measurable_pi_apply (j : ℕ)))
      measurable_const measurable_const
  have hY_meas : Measurable Y := by
    dsimp [Y]
    fun_prop
  have hY_int : Integrable Y μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hY_meas.aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    calc
      Real.exp (-((N w : ℕ) : ℝ)) ≤ Real.exp 0 :=
        Real.exp_le_exp_of_le (by simp)
      _ = 1 := Real.exp_zero
  have hY_moment :
      ∫ w, Y w ∂μ ≤ Real.exp (-(1 - Real.exp (-1)) * n * (volume B).toReal) := by
    have h := integral_exp_neg_iid_count_le hB n
    simpa only [Y, hN_eq] using h
  have hY_nonneg : 0 ≤ᵐ[μ] Y := ae_of_all _ (fun w => Real.exp_nonneg _)
  have hlin :
      ∫⁻ w, ENNReal.ofReal (Y w) ∂μ ≤
        ENNReal.ofReal (Real.exp (-(1 - Real.exp (-1)) * n * (volume B).toReal)) := by
    calc
      _ = ENNReal.ofReal (∫ w, Y w ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hY_int hY_nonneg).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hY_moment
  have hmark := mul_meas_ge_le_lintegral₀ (μ := μ)
    (ENNReal.measurable_ofReal.comp_aemeasurable hY_meas.aemeasurable)
    (ENNReal.ofReal (Real.exp (-x)))
  have hlow :
      {w | ((Set.ncard {j : Fin n | w j ∈ B} : ℕ) : ℝ) < x} ⊆
        {w | ENNReal.ofReal (Real.exp (-x)) ≤ ENNReal.ofReal (Y w)} := by
    intro w hw
    apply (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).2
    rw [Real.exp_le_exp]
    have hN : ((Set.ncard {j : Fin n | w j ∈ B} : ℕ) : ℝ) = N w := by
      rw [hN_eq]
    change ((Set.ncard {j : Fin n | w j ∈ B} : ℕ) : ℝ) < x at hw
    rw [hN] at hw
    linarith
  have hpos : ENNReal.ofReal (Real.exp (-x)) ≠ 0 := by positivity
  have hmark' := hmark
  change ENNReal.ofReal (Real.exp (-x)) *
      μ {w | ENNReal.ofReal (Real.exp (-x)) ≤ ENNReal.ofReal (Y w)} ≤
    ∫⁻ w, ENNReal.ofReal (Y w) ∂μ at hmark'
  have hdiv := (ENNReal.le_div_iff_mul_le (Or.inl hpos)
    (Or.inl ENNReal.ofReal_ne_top)).2 (by
      calc
        _ = ENNReal.ofReal (Real.exp (-x)) *
            μ {w | ENNReal.ofReal (Real.exp (-x)) ≤ ENNReal.ofReal (Y w)} := mul_comm _ _
        _ ≤ _ := hmark'.trans hlin)
  have hprob := (measure_mono hlow).trans hdiv
  have hconvert :
      ENNReal.ofReal (Real.exp (-(1 - Real.exp (-1)) * n * (volume B).toReal)) /
          ENNReal.ofReal (Real.exp (-x)) =
        ENNReal.ofReal (Real.exp x *
          Real.exp (-(1 - Real.exp (-1)) * n * (volume B).toReal)) := by
    rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos (-x))]
    congr 1
    simp [Real.exp_neg, mul_comm]
  rw [hconvert] at hprob
  have hexp :
      Real.exp (-(1 - Real.exp (-1)) * n * (volume B).toReal) ≤
        Real.exp (-(1 - Real.exp (-1)) * n * q) := by
    apply Real.exp_le_exp_of_le
    have hc : 0 ≤ (1 - Real.exp (-1)) * n := by
      apply mul_nonneg
      · have he : Real.exp (-1) ≤ 1 := by
          calc Real.exp (-1) ≤ Real.exp 0 := Real.exp_le_exp_of_le (by norm_num)
            _ = 1 := Real.exp_zero
        linarith
      · exact Nat.cast_nonneg n
    simpa [mul_assoc] using neg_le_neg (mul_le_mul_of_nonneg_left hq hc)
  apply le_trans hprob
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg _)

theorem map_joint_eq_prod {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → β) (W : ℕ → Ω → I)
    (hX : AEMeasurable X P)
    (hW : HasLaw (fun ω i => W i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hXW : IndepFun X (fun ω i => W i ω) P) :
    P.map (fun ω => (X ω, fun i => W i ω)) =
      (P.map X).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) := by
  calc
    P.map (fun ω => (X ω, fun i => W i ω)) =
        (P.map X).prod (P.map (fun ω i => W i ω)) :=
      hXW.map_prod_eq_prod_map_map hX hW.aemeasurable
    _ = (P.map X).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) := by
      rw [hW.map_eq]

theorem measure_prod_count_ge_le {β : Type*} [MeasurableSpace β]
    {μ : Measure β} [IsProbabilityMeasure μ] (A : Set (β × I)) (hA : MeasurableSet A)
    (q : ℝ) (hq : ∀ᵐ b ∂μ, (volume {t : I | (b, t) ∈ A}).toReal ≤ q)
    (n : ℕ) (x : ℝ) :
    (μ.prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I)))
      {z | x ≤ ((Set.ncard {j : Fin n | (z.1, z.2 j) ∈ A} : ℕ) : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-x) * Real.exp ((Real.exp 1 - 1) * n * q)) := by
  classical
  let μW := Measure.infinitePi (fun _ : ℕ => (volume : Measure I))
  let C : β × (ℕ → I) → ℕ := fun z =>
    ∑ j : Fin n, if (z.1, z.2 j) ∈ A then 1 else 0
  let E : Set (β × (ℕ → I)) :=
    {z | x ≤ ((Set.ncard {j : Fin n | (z.1, z.2 j) ∈ A} : ℕ) : ℝ)}
  have hCmeas : Measurable C := by
    dsimp [C]
    refine Finset.measurable_sum _ ?_
    intro j hj
    exact Measurable.ite (hA.preimage
      (measurable_fst.prodMk ((measurable_pi_apply (j : ℕ)).comp measurable_snd)))
      measurable_const measurable_const
  have hCeq (z : β × (ℕ → I)) :
      C z = Set.ncard {j : Fin n | (z.1, z.2 j) ∈ A} := by
    exact (ncard_finset_filter_eq_sum_indicator (fun j => (z.1, z.2 j) ∈ A)).symm
  have hEmeas : MeasurableSet E := by
    have hEeq : E = {z | x ≤ (C z : ℝ)} := by
      ext z
      simp only [E, Set.mem_ofPred_eq, hCeq]
    rw [hEeq]
    exact measurableSet_le measurable_const (by fun_prop)
  rw [Measure.prod_apply hEmeas]
  calc
    _ ≤ ∫⁻ b, ENNReal.ofReal (Real.exp (-x) * Real.exp ((Real.exp 1 - 1) * n * q)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hq] with b hb
      let B : Set I := {t | (b, t) ∈ A}
      have hB : MeasurableSet B := hA.preimage (measurable_const.prodMk measurable_id)
      have hsection :
          μW {w | x ≤ ((Set.ncard {j : Fin n | w j ∈ B} : ℕ) : ℝ)} ≤
            ENNReal.ofReal (Real.exp (-x) *
              Real.exp ((Real.exp 1 - 1) * n * (volume B).toReal)) := by
        exact measure_iid_count_ge_le hB n x
      have hset : Prod.mk b ⁻¹' E =
          {w | x ≤ ((Set.ncard {j : Fin n | w j ∈ B} : ℕ) : ℝ)} := by
        ext w
        simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, B]
      rw [hset]
      have hc : 0 ≤ (Real.exp 1 - 1) * n := by
        apply mul_nonneg
        · linarith [Real.add_one_le_exp (1 : ℝ)]
        · exact Nat.cast_nonneg n
      have hexp :
          Real.exp ((Real.exp 1 - 1) * n * (volume B).toReal) ≤
            Real.exp ((Real.exp 1 - 1) * n * q) := by
        apply Real.exp_le_exp_of_le
        exact mul_le_mul_of_nonneg_left hb hc
      calc
        μW {w | x ≤ ((Set.ncard {j : Fin n | w j ∈ B} : ℕ) : ℝ)} ≤
            ENNReal.ofReal (Real.exp (-x) *
              Real.exp ((Real.exp 1 - 1) * n * (volume B).toReal)) := hsection
        _ ≤ ENNReal.ofReal (Real.exp (-x) * Real.exp ((Real.exp 1 - 1) * n * q)) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg _)
    _ = _ := by simp

theorem measure_prod_inter_count_lt_le {β : Type*} [MeasurableSpace β]
    {μ : Measure β} [IsProbabilityMeasure μ] (A : Set (β × I)) (hA : MeasurableSet A)
    (G : Set β) (hG : MeasurableSet G) (q : ℝ)
    (hq : ∀ᵐ b ∂μ, b ∈ G → q ≤ (volume {t : I | (b, t) ∈ A}).toReal)
    (n : ℕ) (x : ℝ) :
    (μ.prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I)))
      ({z | z.1 ∈ G} ∩ {z | ((Set.ncard {j : Fin n | (z.1, z.2 j) ∈ A} : ℕ) : ℝ) < x}) ≤
        ENNReal.ofReal (Real.exp x * Real.exp (-(1 - Real.exp (-1)) * n * q)) * μ G := by
  classical
  let μW := Measure.infinitePi (fun _ : ℕ => (volume : Measure I))
  let C : β × (ℕ → I) → ℕ := fun z =>
    ∑ j : Fin n, if (z.1, z.2 j) ∈ A then 1 else 0
  let E : Set (β × (ℕ → I)) :=
    {z | z.1 ∈ G} ∩ {z | ((Set.ncard {j : Fin n | (z.1, z.2 j) ∈ A} : ℕ) : ℝ) < x}
  let K : ℝ≥0∞ := ENNReal.ofReal
    (Real.exp x * Real.exp (-(1 - Real.exp (-1)) * n * q))
  have hCmeas : Measurable C := by
    dsimp [C]
    refine Finset.measurable_sum _ ?_
    intro j hj
    exact Measurable.ite (hA.preimage
      (measurable_fst.prodMk ((measurable_pi_apply (j : ℕ)).comp measurable_snd)))
      measurable_const measurable_const
  have hCeq (z : β × (ℕ → I)) :
      C z = Set.ncard {j : Fin n | (z.1, z.2 j) ∈ A} := by
    exact (ncard_finset_filter_eq_sum_indicator (fun j => (z.1, z.2 j) ∈ A)).symm
  have hEmeas : MeasurableSet E := by
    have hEeq : E = {z | z.1 ∈ G ∧ ((C z : ℕ) : ℝ) < x} := by
      ext z
      simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, hCeq]
    rw [hEeq]
    exact (hG.preimage measurable_fst).inter
      (measurableSet_lt
        ((measurable_from_nat : Measurable (fun k : ℕ => (k : ℝ))).comp hCmeas)
        measurable_const)
  rw [Measure.prod_apply hEmeas]
  calc
    _ ≤ ∫⁻ b, G.indicator (fun _ => K) b ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hq] with b hb
      by_cases hbg : b ∈ G
      · let B : Set I := {t | (b, t) ∈ A}
        have hB : MeasurableSet B := hA.preimage (measurable_const.prodMk measurable_id)
        have hsection :
            μW {w | ((Set.ncard {j : Fin n | w j ∈ B} : ℕ) : ℝ) < x} ≤
              ENNReal.ofReal
                (Real.exp x * Real.exp (-(1 - Real.exp (-1)) * n * q)) := by
          exact measure_iid_count_lt_le hB q (hb hbg) n x
        have hset : Prod.mk b ⁻¹' E =
            {w | ((Set.ncard {j : Fin n | w j ∈ B} : ℕ) : ℝ) < x} := by
          ext w
          simp only [E, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, hbg, true_and,
            B]
        rw [hset]
        simpa only [K, Set.indicator_of_mem hbg] using hsection
      · have hset : Prod.mk b ⁻¹' E = ∅ := by
          ext w
          simp [E, hbg]
        rw [hset]
        simp [hbg, K]
    _ = K * μ G := by
      rw [lintegral_indicator_const hG]

theorem measure_count_ge_le {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → β) (W : ℕ → Ω → I)
    (hX : AEMeasurable X P)
    (hW : HasLaw (fun ω i => W i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hXW : IndepFun X (fun ω i => W i ω) P)
    (A : Set (β × I)) (hA : MeasurableSet A) (q : ℝ)
    (hq : ∀ᵐ ω ∂P, (volume {t : I | (X ω, t) ∈ A}).toReal ≤ q) (n : ℕ) (x : ℝ) :
    P {ω | x ≤ ((Set.ncard {j : Fin n | (X ω, W j ω) ∈ A} : ℕ) : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-x) * Real.exp ((Real.exp 1 - 1) * n * q)) := by
  classical
  let μW := Measure.infinitePi (fun _ : ℕ => (volume : Measure I))
  let Ψ : Ω → β × (ℕ → I) := fun ω => (X ω, fun i => W i ω)
  let E : Set (β × (ℕ → I)) :=
    {z | x ≤ ((Set.ncard {j : Fin n | (z.1, z.2 j) ∈ A} : ℕ) : ℝ)}
  let v : β → ℝ := fun b => (volume {t : I | (b, t) ∈ A}).toReal
  have hv : Measurable v := by
    exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hA)
  have hqmap : ∀ᵐ b ∂P.map X, v b ≤ q := by
    apply (ae_map_iff hX (measurableSet_le hv measurable_const)).2
    exact hq
  have hCmeas : Measurable (fun z : β × (ℕ → I) =>
      ∑ j : Fin n, if (z.1, z.2 j) ∈ A then 1 else 0) := by
    refine Finset.measurable_sum _ ?_
    intro j hj
    exact Measurable.ite (hA.preimage
      (measurable_fst.prodMk ((measurable_pi_apply (j : ℕ)).comp measurable_snd)))
      measurable_const measurable_const
  have hCeq (z : β × (ℕ → I)) :
      (∑ j : Fin n, if (z.1, z.2 j) ∈ A then 1 else 0) =
        Set.ncard {j : Fin n | (z.1, z.2 j) ∈ A} := by
    exact (ncard_finset_filter_eq_sum_indicator (fun j => (z.1, z.2 j) ∈ A)).symm
  have hEmeas : MeasurableSet E := by
    have hEeq : E = {z | x ≤
        ((∑ j : Fin n, if (z.1, z.2 j) ∈ A then 1 else 0 : ℕ) : ℝ)} := by
      ext z
      simp only [E, Set.mem_ofPred_eq, hCeq]
    rw [hEeq]
    exact measurableSet_le measurable_const (by fun_prop)
  have hΨ : AEMeasurable Ψ P := hX.prodMk hW.aemeasurable
  have hpre : Ψ ⁻¹' E =
      {ω | x ≤ ((Set.ncard {j : Fin n | (X ω, W j ω) ∈ A} : ℕ) : ℝ)} := by
    ext ω
    simp only [Ψ, E, Set.mem_preimage, Set.mem_ofPred_eq]
  calc
    P {ω | x ≤ ((Set.ncard {j : Fin n | (X ω, W j ω) ∈ A} : ℕ) : ℝ)} =
        (P.map Ψ) E := by
          rw [← hpre]
          symm
          exact Measure.map_apply_of_aemeasurable hΨ hEmeas
    _ = ((P.map X).prod μW) E := by
          rw [map_joint_eq_prod X W hX hW hXW]
    _ ≤ ENNReal.ofReal (Real.exp (-x) * Real.exp ((Real.exp 1 - 1) * n * q)) := by
          have hE : E = {z | x ≤
              ((Set.ncard {j : Fin n | (z.1, z.2 j) ∈ A} : ℕ) : ℝ)} := rfl
          rw [hE]
          exact measure_prod_count_ge_le A hA q hqmap n x

theorem measure_inter_count_lt_le {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → β) (W : ℕ → Ω → I)
    (hX : AEMeasurable X P)
    (hW : HasLaw (fun ω i => W i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hXW : IndepFun X (fun ω i => W i ω) P)
    (A : Set (β × I)) (hA : MeasurableSet A) (G : Set β) (hG : MeasurableSet G) (q : ℝ)
    (hq : ∀ᵐ ω ∂P, X ω ∈ G → q ≤ (volume {t : I | (X ω, t) ∈ A}).toReal)
    (n : ℕ) (x : ℝ) :
    P ({ω | X ω ∈ G} ∩
        {ω | ((Set.ncard {j : Fin n | (X ω, W j ω) ∈ A} : ℕ) : ℝ) < x}) ≤
      ENNReal.ofReal (Real.exp x * Real.exp (-(1 - Real.exp (-1)) * n * q)) *
        P {ω | X ω ∈ G} := by
  classical
  let μW := Measure.infinitePi (fun _ : ℕ => (volume : Measure I))
  let Ψ : Ω → β × (ℕ → I) := fun ω => (X ω, fun i => W i ω)
  let E : Set (β × (ℕ → I)) :=
    {z | z.1 ∈ G} ∩
      {z | ((Set.ncard {j : Fin n | (z.1, z.2 j) ∈ A} : ℕ) : ℝ) < x}
  let v : β → ℝ := fun b => (volume {t : I | (b, t) ∈ A}).toReal
  have hv : Measurable v :=
    ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hA)
  have hpred : MeasurableSet {b : β | b ∈ G → q ≤ v b} := by
    have heq : {b : β | b ∈ G → q ≤ v b} = Gᶜ ∪ {b | q ≤ v b} := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
      tauto
    rw [heq]
    exact hG.compl.union (measurableSet_le measurable_const hv)
  have hqmap : ∀ᵐ b ∂P.map X, b ∈ G → q ≤ v b := by
    apply (ae_map_iff hX hpred).2
    exact hq
  have hCmeas : Measurable (fun z : β × (ℕ → I) =>
      ∑ j : Fin n, if (z.1, z.2 j) ∈ A then 1 else 0) := by
    refine Finset.measurable_sum _ ?_
    intro j hj
    exact Measurable.ite (hA.preimage
      (measurable_fst.prodMk ((measurable_pi_apply (j : ℕ)).comp measurable_snd)))
      measurable_const measurable_const
  have hCeq (z : β × (ℕ → I)) :
      (∑ j : Fin n, if (z.1, z.2 j) ∈ A then 1 else 0) =
        Set.ncard {j : Fin n | (z.1, z.2 j) ∈ A} := by
    exact (ncard_finset_filter_eq_sum_indicator (fun j => (z.1, z.2 j) ∈ A)).symm
  have hEmeas : MeasurableSet E := by
    have hEeq : E = {z | z.1 ∈ G ∧
        ((∑ j : Fin n, if (z.1, z.2 j) ∈ A then 1 else 0 : ℕ) : ℝ) < x} := by
      ext z
      simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, hCeq]
    rw [hEeq]
    exact (hG.preimage measurable_fst).inter
      (measurableSet_lt
        ((measurable_from_nat : Measurable (fun k : ℕ => (k : ℝ))).comp hCmeas)
        measurable_const)
  have hΨ : AEMeasurable Ψ P := hX.prodMk hW.aemeasurable
  have hpre : Ψ ⁻¹' E =
      {ω | X ω ∈ G} ∩
        {ω | ((Set.ncard {j : Fin n | (X ω, W j ω) ∈ A} : ℕ) : ℝ) < x} := by
    ext ω
    simp only [Ψ, E, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
  calc
    P ({ω | X ω ∈ G} ∩
        {ω | ((Set.ncard {j : Fin n | (X ω, W j ω) ∈ A} : ℕ) : ℝ) < x}) =
        (P.map Ψ) E := by
          rw [← hpre]
          symm
          exact Measure.map_apply_of_aemeasurable hΨ hEmeas
    _ = ((P.map X).prod μW) E := by
          rw [map_joint_eq_prod X W hX hW hXW]
    _ ≤ ENNReal.ofReal (Real.exp x * Real.exp (-(1 - Real.exp (-1)) * n * q)) *
        P {ω | X ω ∈ G} := by
          have hE : E = {z | z.1 ∈ G} ∩
              {z | ((Set.ncard {j : Fin n | (z.1, z.2 j) ∈ A} : ℕ) : ℝ) < x} := rfl
          have hmapG : P {ω | X ω ∈ G} = (P.map X) G :=
            (Measure.map_apply_of_aemeasurable hX hG).symm
          rw [hE, hmapG]
          exact measure_prod_inter_count_lt_le A hA G hG q hqmap n x

end LISPowerLaw.Proofs.SampleCounts

end
