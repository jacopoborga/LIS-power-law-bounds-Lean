module

public import LISPowerLaw.Proofs.Paper.Lemma25Exact.Mean
public import LISPowerLaw.Proofs.Paper.Lemma25Exact.Resolvent

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Lemma25Exact

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
  LISPowerLaw.Proofs.Lemma25
open scoped unitInterval ENNReal NNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {η : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))} {d : ℝ≥0}
  {a b x k : ℝ}

open Set Renewal

/-- The weighted tail can be written as an exponential average of interval masses. -/
theorem tail_layer (U : Measure ℝ) [SFinite U] (hk : 0 < k) (x : ℝ) :
    ENNReal.ofReal (Real.exp (k*x)) * (∫⁻ z in Ioi x, ENNReal.ofReal (Real.exp (-k*z)) ∂U) =
      ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (k * Real.exp (-k*t)) * U (Ioc x (x+t)) := by
  let f (z t : ℝ) := (Ici (z-x)).indicator (fun s => ENNReal.ofReal (k * Real.exp (-k*s))) t
  have hf : Measurable (Function.uncurry f) := by
    simp only [f, indicator, mem_Ici]
    apply Measurable.ite (measurableSet_le (measurable_fst.sub measurable_const)
      measurable_snd) <;> fun_prop
  have h1 (z : ℝ) (hz : x < z) :
      (∫⁻ t in Ioi (0 : ℝ), f z t) = ENNReal.ofReal (Real.exp (k*x)) *
        ENNReal.ofReal (Real.exp (-k*z)) := by
    unfold f
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_self_of_subset_left (show Ici (z-x) ⊆ Ioi 0 from
        fun _ ht => lt_of_lt_of_le (sub_pos.mpr hz) ht),
      ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    simp_rw [ENNReal.ofReal_mul hk.le]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_decay hk,
      ← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add, mul_div_cancel₀ _ hk.ne']
    congr 2
    ring
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine Eq.trans (setLIntegral_congr_fun measurableSet_Ioi (fun z hz => (h1 z hz).symm))
    ((lintegral_lintegral_swap (f := f) hf.aemeasurable).trans ?_)
  apply lintegral_congr
  intro t
  have he : (fun z => f z t) =
      (Iic (x+t)).indicator (fun _ => ENNReal.ofReal (k * Real.exp (-k*t))) := by
    ext z
    simp only [f, indicator, mem_Ici, mem_Iic, sub_le_iff_le_add, add_comm x]
  rw [he, lintegral_indicator_const measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
    inter_comm, Ioi_inter_Iic]

theorem linear_increment {U : Measure ℝ} (hfin : ∀ x, U (Iic x) < ⊤)
    {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x, U.real (Iic (x+1)) - U.real (Iic x) ≤ C)
    (x t : ℝ) (ht : 0 ≤ t) : U.real (Ioc x (x+t)) ≤ (t+1)*C := by
  have hm := cumulative_mono hfin
  have hN (n : ℕ) : U.real (Iic (x+n)) - U.real (Iic x) ≤ n*C := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      linarith [hb (x+n)]
  rw [← cumulative_difference hfin x t ht]
  have hle := hm (add_le_add_right (Nat.le_ceil t) x)
  refine le_trans ?_ ((hN ⌈t⌉₊).trans
    (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one ht).le hc))
  gcongr
def kernel (U : Measure ℝ) (k x t : ℝ) :=
  k * Real.exp (-k*t) * U.real (Ioc x (x+t))

theorem weighted_limit {U : Measure ℝ} [SFinite U] {m : ℝ} (hm : 0 < m)
    (hfin : ∀ x, U (Iic x) < ⊤) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x, U.real (Iic (x+1)) - U.real (Iic x) ≤ C)
    (hl : ∀ t : ℝ, 0 < t → Tendsto (fun x => U (Ioc x (x+t))) atTop
      (𝓝 (ENNReal.ofReal (t/m)))) (hk : 0 < k) :
    Tendsto (fun x => Real.exp (k*x) *
      (∫⁻ z in Ioi x, ENNReal.ofReal (Real.exp (-k*z)) ∂U).toReal)
      atTop (𝓝 (1/(k*m))) := by
  let B (t : ℝ) := (t * Real.exp (-k*t) + Real.exp (-k*t)) * (k*C)
  have hi : IntegrableOn B (Ioi 0) := ((first_moment_integrable hk).add
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) 0)).mul_const _
  have hme (x) : Measurable (kernel U k x) := by
    have hmo : Monotone (fun t => U (Ioc x (x+t))) := fun _ _ hab =>
      measure_mono (Ioc_subset_Ioc_right (by gcongr))
    exact (measurable_const.mul (measurable_const.mul measurable_id).exp).mul
      hmo.measurable.ennreal_toReal
  have hbd (x) : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖kernel U k x t‖ ≤ B t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    unfold kernel B
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (linear_increment hfin hc hb x t (le_of_lt ht))
      (by positivity : 0 ≤ k * Real.exp (-k*t))).trans_eq ?_
    ring
  have he (x) : Real.exp (k*x) *
      (∫⁻ z in Ioi x, ENNReal.ofReal (Real.exp (-k*z)) ∂U).toReal =
      ∫ t in Ioi 0, kernel U k x t := by
    have hint : IntegrableOn (kernel U k x) (Ioi 0) :=
      hi.mono' (hme x).aestronglyMeasurable (hbd x)
    rw [← ENNReal.toReal_ofReal (Real.exp_nonneg (k*x)), ← ENNReal.toReal_mul,
      tail_layer U hk, integral_eq_lintegral_of_nonneg_ae
        (show 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] kernel U k x from
          ae_of_all _ fun t => mul_nonneg (by positivity) measureReal_nonneg)
        hint.aestronglyMeasurable]
    congr 1
    apply lintegral_congr
    intro t
    unfold kernel
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ k * Real.exp (-k*t)), measureReal_def,
      ENNReal.ofReal_toReal (ne_of_lt ((measure_mono Ioc_subset_Iic_self).trans_lt (hfin _)))]
  let g (t : ℝ) := t * Real.exp (-k*t) * (k/m)
  have hg : (∫ t in Ioi 0, g t) = 1/(k*m) := by
    unfold g
    rw [integral_mul_const, first_moment_decay hk]
    field_simp
  simp_rw [he]
  rw [← hg]
  refine tendsto_integral_filter_of_dominated_convergence (bound := B)
    (Eventually.of_forall fun x => (hme x).aestronglyMeasurable)
    (Eventually.of_forall hbd) hi ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hlim := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (hl t ht)
  rw [ENNReal.toReal_ofReal (div_nonneg (le_of_lt ht) hm.le)] at hlim
  have heq : g t = k * Real.exp (-k*t) * (t/m) := by unfold g; ring
  rw [heq]
  exact hlim.const_mul _

end

end LISPowerLaw.Proofs.Paper.Lemma25Exact

end

