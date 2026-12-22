module

public import LISPowerLaw.Proofs.P2Mirror.Defs
public import LISPowerLaw.Proofs.Subordinator.KilledMarkovPathFactor

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- `e^{-X/2}` for a killed path (`⊤ ↦ 0`). -/
noncomputable def halfExp (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then 0 else ENNReal.ofReal (Real.exp (-x.toReal / 2))
theorem halfExp_measurable : Measurable halfExp := by
  change Measurable (fun x : ℝ≥0∞ =>
    if x = ⊤ then 0 else ENNReal.ofReal (Real.exp (-x.toReal / 2)))
  exact Measurable.ite (measurableSet_singleton ⊤) measurable_const <|
    ENNReal.measurable_ofReal.comp <|
      Real.measurable_exp.comp <|
        (measurable_neg.div_const 2).comp ENNReal.measurable_toReal

theorem halfExp_pos_of_ne_top {x : ℝ≥0∞} (hx : x ≠ ⊤) : 0 < halfExp x := by
  rw [halfExp]
  split_ifs with h
  · exact (hx h).elim
  · exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem halfExp_le_one (x : ℝ≥0∞) : halfExp x ≤ 1 := by
  by_cases hx : x = ⊤
  · simp [halfExp, hx]
  have hx0 : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  have hexp : Real.exp (-x.toReal / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  simpa [halfExp, hx] using ENNReal.ofReal_le_ofReal hexp

theorem halfExp_add (x y : ℝ≥0∞) : halfExp (x + y) = halfExp x * halfExp y := by
  by_cases hx : x = ⊤
  · simp [halfExp, hx]
  by_cases hy : y = ⊤
  · simp [halfExp, hy]
  have hxy : x + y ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hx, hy⟩
  simp only [halfExp, hx, hy, hxy, ↓reduceIte]
  rw [ENNReal.toReal_add hx hy]
  have harg : -(x.toReal + y.toReal) / 2 = -x.toReal / 2 + -y.toReal / 2 := by ring
  rw [harg, Real.exp_add, ← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (-x.toReal / 2))]

theorem halfExp_antitone : Antitone halfExp := by
  intro x y hxy
  by_cases hy : y = ⊤
  · simp [halfExp, hy]
  have hx : x ≠ ⊤ := by
    intro hx
    exact hy (top_unique (by simpa [hx] using hxy))
  simp [halfExp, hx, hy]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hreal := ENNReal.toReal_mono hy hxy
  linarith
/-- Rational right-limit version for a time function that decreases with time. -/
noncomputable def rationalRightSup (y : ℝ≥0 → ℝ≥0∞) (s : ℝ≥0) : ℝ≥0∞ :=
  ⨆ q : ℚ, if 0 < q ∧ (s : ℝ) < q then y (Real.toNNReal q) else 0

theorem measurable_rationalRightSup :
    Measurable (fun p : ℝ≥0 × (ℝ≥0 → ℝ≥0∞) => rationalRightSup p.2 p.1) := by
  apply Measurable.iSup
  intro q
  let A : Set (ℝ≥0 × (ℝ≥0 → ℝ≥0∞)) :=
    {p | 0 < q ∧ (p.1 : ℝ) < q}
  have hA : MeasurableSet A := by
    by_cases hq : 0 < q
    · simpa [A, hq] using measurableSet_lt
        (measurable_coe_nnreal_real.comp measurable_fst) measurable_const
    · simp [A, hq]
  have hpath : Measurable (fun p : ℝ≥0 × (ℝ≥0 → ℝ≥0∞) =>
      p.2 (Real.toNNReal q)) :=
    (measurable_pi_apply (Real.toNNReal q)).comp measurable_snd
  exact Measurable.ite hA hpath measurable_const

theorem measurable_rationalRightSup_integral
    (f : ℝ≥0∞ → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun x : ℝ≥0 → ℝ≥0∞ =>
      ∫⁻ s : ℝ≥0, f (rationalRightSup x s) ∂lebesgueNNRealM) := by
  have hjoint : Measurable (fun p : (ℝ≥0 → ℝ≥0∞) × ℝ≥0 =>
      f (rationalRightSup p.1 p.2)) := by
    exact hf.comp (measurable_rationalRightSup.comp measurable_swap)
  exact hjoint.lintegral_prod_right

theorem rationalRightSup_eq_rightLim {y : ℝ≥0 → ℝ≥0∞}
    (hy : Antitone y) (s : ℝ≥0) :
    rationalRightSup y s = sSup (y '' Set.Ioi s) := by
  unfold rationalRightSup
  apply le_antisymm
  · apply iSup_le
    intro q
    by_cases hq : 0 < q ∧ (s : ℝ) < q
    · have hq0 : 0 ≤ (q : ℝ) := le_trans (NNReal.coe_nonneg s) hq.2.le
      have hqcoe : ((Real.toNNReal q : ℝ≥0) : ℝ) = q := Real.coe_toNNReal q hq0
      have hmem : y (Real.toNNReal q) ∈ y '' Set.Ioi s := by
        refine ⟨Real.toNNReal q, ?_, rfl⟩
        change s < Real.toNNReal q
        rw [← NNReal.coe_lt_coe, hqcoe]
        exact hq.2
      simpa [hq] using (le_sSup hmem)
    · simp [hq]
  · apply sSup_le
    intro z hz
    rcases hz with ⟨t, ht, rfl⟩
    obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn (show (s : ℝ) < (t : ℝ) by exact_mod_cast ht)
    have hsq' : (s : ℝ) < (q : ℝ) := by exact_mod_cast hsq
    have hqt' : (q : ℝ) < (t : ℝ) := by exact_mod_cast hqt
    have hq0Real : (0 : ℝ) < (q : ℝ) :=
      lt_of_le_of_lt (NNReal.coe_nonneg s) hsq'
    have hq0 : 0 < q := by exact_mod_cast hq0Real
    have hqcoe : ((Real.toNNReal q : ℝ≥0) : ℝ) = q :=
      Real.coe_toNNReal (q : ℝ) hq0Real.le
    have hqmem : 0 < q ∧ (s : ℝ) < q := ⟨hq0, hsq'⟩
    have hleq : y t ≤ rationalRightSup y s := by
      have hle : y t ≤ y (Real.toNNReal q) := hy (by
        rw [← NNReal.coe_le_coe, hqcoe]
        exact le_of_lt hqt')
      exact hle.trans (le_iSup_of_le q (by simp [hqmem]))
    exact hleq

theorem rationalRightSup_ae_eq {y : ℝ≥0 → ℝ≥0∞}
    (hy : Antitone y) : (fun s => rationalRightSup y s) =ᵐ[lebesgueNNRealM] y := by
  let N : Set ℝ≥0 := {s | ¬ContinuousAt y s}
  have hNcount : N.Countable := by simpa [N] using hy.countable_not_continuousAt
  have hsingle (s : ℝ≥0) : lebesgueNNRealM {s} = 0 := by
    rw [lebesgueNNRealM, measurableEmbedding_nnreal_toReal.comap_apply]
    simp
  have hNzero : lebesgueNNRealM N = 0 := by
    apply (measure_null_iff_singleton hNcount).2
    intro s hs
    exact hsingle s
  have hgood : ∀ᵐ s ∂lebesgueNNRealM, ContinuousAt y s := by
    rw [ae_iff]
    simpa [N] using hNzero
  filter_upwards [hgood] with s hs
  have hright : Function.rightLim y s = sSup (y '' Set.Ioi s) :=
    rightLim_eq_of_tendsto (hy.tendsto_nhdsGT s)
  calc
    rationalRightSup y s = sSup (y '' Set.Ioi s) := rationalRightSup_eq_rightLim hy s
    _ = Function.rightLim y s := hright.symm
    _ = y s := by
      have hcont : Tendsto y (𝓝[>] s) (𝓝 (y s)) := hs.continuousWithinAt.tendsto
      exact rightLim_eq_of_tendsto hcont
theorem ennreal_rpow_eq_ofReal_real_rpow {x : ℝ≥0∞} (hx : 0 < x) (hxtop : x ≠ ⊤)
    (t : ℝ) : x ^ t = ENNReal.ofReal (x.toReal ^ t) := by
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.rpow_ne_top_of_ne_zero hx.ne' hxtop) ENNReal.ofReal_ne_top).1
  rw [← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (Real.rpow_nonneg ENNReal.toReal_nonneg _)]

theorem continuousAt_ennreal_rpow_exponent {x : ℝ≥0∞} (hx : 0 < x) (hxtop : x ≠ ⊤)
    (s : ℝ) : ContinuousAt (fun t : ℝ => x ^ t) s := by
  have hxreal : 0 < x.toReal := ENNReal.toReal_pos hx.ne' hxtop
  have hcont : ContinuousAt (fun t : ℝ => ENNReal.ofReal (x.toReal ^ t)) s :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_const_rpow (ne_of_gt hxreal))
  have heq : (fun t : ℝ => x ^ t) = fun t => ENNReal.ofReal (x.toReal ^ t) := by
    funext t
    exact ennreal_rpow_eq_ofReal_real_rpow hx hxtop t
  rw [heq]
  exact hcont
/-- The rational right-supremum has the expected value when the paths are
antitone almost everywhere. -/
theorem lintegral_rationalRightSup_moment_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℝ≥0 → Ω → ℝ≥0∞) (hYm : ∀ t, Measurable (Y t))
    (hYanti : ∀ᵐ ω ∂P, Antitone fun t => Y t ω)
    (m : ℝ≥0∞) (hmom : ∀ t, ∫⁻ ω, Y t ω ∂P = m ^ (t : ℝ))
    (hmle : m ≤ 1) (hmpos : 0 < m) (hmtop : m ≠ ⊤) (s : ℝ≥0) :
    ∫⁻ ω, rationalRightSup (fun t => Y t ω) s ∂P = m ^ (s : ℝ) := by
  obtain ⟨q, hqanti, hqabove, hqtend⟩ :=
    Real.exists_seq_rat_strictAnti_tendsto (s : ℝ)
  let t : ℕ → ℝ≥0 := fun n => Real.toNNReal (q n)
  have htcoe (n : ℕ) : (t n : ℝ) = q n := by
    apply Real.coe_toNNReal
    have hsqn : (s : ℝ) < (q n : ℝ) := by exact_mod_cast hqabove n
    exact le_of_lt (lt_of_le_of_lt (NNReal.coe_nonneg s) hsqn)
  have htgt (n : ℕ) : s < t n := by
    rw [← NNReal.coe_lt_coe, htcoe]
    exact_mod_cast hqabove n
  have htanti : Antitone t := by
    intro n k hnk
    rw [← NNReal.coe_le_coe, htcoe, htcoe]
    rcases lt_or_eq_of_le hnk with hlt | heq
    · exact_mod_cast (le_of_lt (hqanti hlt))
    · subst k
      exact le_rfl
  have hseqmeas : ∀ n, Measurable (fun ω => Y (t n) ω) := fun n => hYm (t n)
  have hseqmono : ∀ n, ∀ᵐ ω ∂P, Y (t n) ω ≤ Y (t n.succ) ω := by
    intro n
    filter_upwards [hYanti] with ω hω
    exact hω (htanti (Nat.le_succ n))
  have hsup_ae : (fun ω => rationalRightSup (fun r => Y r ω) s) =ᵐ[P]
      fun ω => ⨆ n, Y (t n) ω := by
    filter_upwards [hYanti] with ω hω
    apply le_antisymm
    · apply iSup_le
      intro r
      by_cases hr : 0 < r ∧ (s : ℝ) < r
      · have hrreal : (s : ℝ) < (r : ℝ) := by exact_mod_cast hr.2
        rw [ite_eq_left hr]
        have hqevent : ∀ᶠ n : ℕ in atTop, (q n : ℝ) < r :=
          hqtend.eventually (Iio_mem_nhds hrreal)
        obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 hqevent
        have hn' := hn n le_rfl
        have hrreal0 : (0 : ℝ) ≤ (r : ℝ) :=
          le_of_lt (lt_of_le_of_lt (NNReal.coe_nonneg s) hrreal)
        have htnle : t n ≤ Real.toNNReal r := by
          rw [← NNReal.coe_le_coe, htcoe n, Real.coe_toNNReal r
            hrreal0]
          exact le_of_lt hn'
        have hval : Y (Real.toNNReal r) ω ≤ Y (t n) ω := hω htnle
        exact hval.trans (show Y (t n) ω ≤ (⨆ k, Y (t k) ω) from
          le_iSup_of_le n (le_rfl : Y (t n) ω ≤ Y (t n) ω))
      · simp [hr]
    · apply iSup_le
      intro n
      have hsqn : (s : ℝ) < (q n : ℝ) := by exact_mod_cast hqabove n
      have hqposReal : (0 : ℝ) < (q n : ℝ) :=
        lt_of_le_of_lt (by positivity) hsqn
      have hqpos : 0 < q n := by exact_mod_cast hqposReal
      have hmem : 0 < q n ∧ (s : ℝ) < q n := ⟨hqpos, by exact_mod_cast hqabove n⟩
      exact le_iSup_of_le (q n) (by simp [hmem, t])
  have hlin := lintegral_iSup_ae hseqmeas hseqmono
  rw [lintegral_congr_ae hsup_ae, hlin]
  let g : ℝ → ℝ≥0∞ := fun r => m ^ r
  have hganti : Antitone g := by
    intro u v huv
    exact ENNReal.rpow_le_rpow_of_exponent_ge hmle huv
  have hgcont : ContinuousAt g s := by
    simpa only [g] using continuousAt_ennreal_rpow_exponent hmpos hmtop (s : ℝ)
  have hgtend : Tendsto (fun n => g (t n)) atTop (𝓝 (g s)) := by
    apply hgcont.tendsto.comp
    simpa only [htcoe] using hqtend
  have hgm : Monotone (fun n => g (t n)) := by
    intro n k hnk
    exact hganti (by exact_mod_cast htanti hnk)
  have hsup : (⨆ n, g (t n)) = g s := by
    exact tendsto_nhds_unique (tendsto_atTop_iSup hgm) hgtend
  simpa only [hmom, g] using hsup

end LISPowerLaw.Proofs.Subordinator

end
