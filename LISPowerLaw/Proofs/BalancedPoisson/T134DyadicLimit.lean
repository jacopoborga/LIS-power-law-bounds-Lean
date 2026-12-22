module

public import LISPowerLaw.Proofs.BalancedPoisson.T134DyadicIndependence
public import LISPowerLaw.Proofs.BalancedPoisson.Band
public import LISPowerLaw.Proofs.Analytic.ExponentialIntegrability
public import LISPowerLaw.Frozen.S41_kappaStar_spec
public import LISPowerLaw.Proofs.GateStatements.INT

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- Monotonicity propagates any strict level crossing to a dyadic endpoint,
so the sampled first-crossing index is finite on each mesh. -/
theorem dyadicSampledFirstCrossing_finite
    (ξ : ℝ≥0 → ℝ) (a : ℝ) (hmono : Monotone ξ)
    {S : ℝ≥0∞} (hS : S = firstPassageTime ξ a) (hfinite : S ≠ ⊤) :
    ∀ j : ℕ,
      Function.hittingAfter
        (fun n => ξ (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j))
        {x : ℝ | a < x} 0 ≠ ⊤ := by
  intro j
  have hScoe : (S.toNNReal : ℝ≥0∞) = S := ENNReal.coe_toNNReal hfinite
  have hcrossing : firstPassageTime ξ a <
      ((S.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) := by
    rw [← hS, ← hScoe]
    exact ENNReal.coe_lt_coe.mpr
      (lt_add_of_pos_right _ (show (0 : ℝ≥0) < 1 by norm_num))
  obtain ⟨s, hspos, hsa, _hsbound⟩ :=
    (firstPassageTime_lt_iff_exists_crossing ξ a
      ((S.toNNReal + 1 : ℝ≥0) : ℝ≥0∞)).mp hcrossing
  let q : ℝ≥0 :=
    (((Nat.ceil (s * (2 : ℝ≥0) ^ j) + 1 : ℕ) : ℝ≥0) /
      (2 : ℝ≥0) ^ j)
  have hsleq : s ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by positivity)]
    calc
      s * (2 : ℝ≥0) ^ j ≤ (Nat.ceil (s * (2 : ℝ≥0) ^ j) : ℝ≥0) := by
        exact_mod_cast (Nat.le_ceil (s * (2 : ℝ≥0) ^ j))
      _ ≤ (Nat.ceil (s * (2 : ℝ≥0) ^ j) + 1 : ℕ) := by
        calc
          (Nat.ceil (s * (2 : ℝ≥0) ^ j) : ℝ≥0) ≤
              (Nat.ceil (s * (2 : ℝ≥0) ^ j) : ℝ≥0) + 1 :=
            le_add_of_nonneg_right (by positivity)
          _ = (Nat.ceil (s * (2 : ℝ≥0) ^ j) + 1 : ℕ) := by norm_cast
  have hsample : a < ξ q := lt_of_lt_of_le hsa (hmono hsleq)
  have hτle : Function.hittingAfter
      (fun n => ξ (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j))
      {x : ℝ | a < x} 0 ≤ (Nat.ceil (s * (2 : ℝ≥0) ^ j) : WithTop ℕ) := by
    apply Function.hittingAfter_le_of_mem (show (0 : ℕ) ≤ _ by omega)
    simpa [q, Nat.cast_add, Nat.cast_one] using hsample
  exact ne_top_of_le_ne_top (WithTop.coe_ne_top) hτle

/-- Every finite dyadic sampled crossing occurs no earlier than the actual
first-passage time. -/
theorem dyadicSampledFirstCrossingTime_lower
    (ξ : ℝ≥0 → ℝ) (a : ℝ) (hmono : Monotone ξ)
    (_hright : ∀ t : ℝ≥0, ContinuousWithinAt ξ (Set.Ici t) t)
    {S : ℝ≥0∞} (hS : S = firstPassageTime ξ a) (hfinite : S ≠ ⊤) :
    ∀ j : ℕ,
      S.toNNReal ≤ (((Function.hittingAfter
        (fun n => ξ (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j))
        {x : ℝ | a < x} 0).untopA + 1 : ℕ) : ℝ≥0) /
          (2 : ℝ≥0) ^ j := by
  intro j
  have hτfinite := dyadicSampledFirstCrossing_finite ξ a hmono hS hfinite j
  have hcross := Function.hittingAfter_mem_of_ne_top
    (f := fun n => ξ (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j))
    (A := {x : ℝ | a < x}) (t₀ := 0) hτfinite
  have hTpos : 0 < (((Function.hittingAfter
      (fun n => ξ (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j))
      {x : ℝ | a < x} 0).untopA + 1 : ℕ) : ℝ≥0) /
        (2 : ℝ≥0) ^ j := by positivity
  have hpass := firstPassageTime_le_of_above ξ a hTpos hcross
  have hScoe : (S.toNNReal : ℝ≥0∞) = S := ENNReal.coe_toNNReal hfinite
  rw [← hS, ← hScoe] at hpass
  exact_mod_cast hpass

/-- The first crossing time observed on right endpoints of dyadic intervals
converges to a finite first-passage time for a monotone right-continuous path. -/
theorem tendsto_dyadicSampledFirstCrossingTime
    (ξ : ℝ≥0 → ℝ) (a : ℝ)
    (hmono : Monotone ξ)
    (_hright : ∀ t : ℝ≥0, ContinuousWithinAt ξ (Set.Ici t) t)
    {S : ℝ≥0∞} (hS : S = firstPassageTime ξ a) (hfinite : S ≠ ⊤) :
    Tendsto (fun j : ℕ =>
      (((Function.hittingAfter
        (fun n => ξ (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j))
        {x : ℝ | a < x} 0).untopA + 1 : ℕ) : ℝ≥0) /
          (2 : ℝ≥0) ^ j)
      Filter.atTop (𝓝 S.toNNReal) := by
  let τ : ℕ → WithTop ℕ := fun j => Function.hittingAfter
    (fun n => ξ (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j))
    {x : ℝ | a < x} 0
  let T : ℕ → ℝ≥0 := fun j => (((τ j).untopA + 1 : ℕ) : ℝ≥0) /
    (2 : ℝ≥0) ^ j
  have hScoe : (S.toNNReal : ℝ≥0∞) = S := ENNReal.coe_toNNReal hfinite
  have hTfinite : ∀ j, τ j ≠ ⊤ :=
    dyadicSampledFirstCrossing_finite ξ a hmono hS hfinite
  have hTlower : ∀ j, S.toNNReal ≤ T j := by
    intro j
    exact dyadicSampledFirstCrossingTime_lower ξ a hmono _hright hS hfinite j
  apply (tendsto_order).2
  constructor
  · intro b hb
    filter_upwards [Filter.Eventually.of_forall hTlower] with j hj
    exact lt_of_lt_of_le hb hj
  · intro b hb
    have hbExt : S < (b : ℝ≥0∞) := by
      rw [← hScoe]
      exact_mod_cast hb
    obtain ⟨s, _hspos, hsa, hsb⟩ :=
      (firstPassageTime_lt_iff_exists_crossing ξ a (b : ℝ≥0∞)).mp
        (by simpa [hS] using hbExt)
    let c : ℕ → ℝ≥0 := fun j =>
      (⌈s * (2 : ℝ≥0) ^ j⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ j
    let δ : ℕ → ℝ≥0 := fun j => (1 / 2 : ℝ≥0) ^ j
    let q : ℕ → ℝ≥0 := fun j =>
      (((Nat.ceil (s * (2 : ℝ≥0) ^ j) + 1 : ℕ) : ℝ≥0) /
        (2 : ℝ≥0) ^ j)
    have hδ : Tendsto δ Filter.atTop (𝓝 0) := by
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hδeq : ∀ j, δ j = (1 : ℝ≥0) / (2 : ℝ≥0) ^ j := by
      intro j
      dsimp [δ]
      exact one_div_pow 2 j
    have hqeq : ∀ j, q j = c j + δ j := by
      intro j
      dsimp [q, c]
      rw [Nat.cast_add, Nat.cast_one, add_div, ← hδeq j]
    have hq : Tendsto q Filter.atTop (𝓝 s) := by
      have hc := tendsto_dyadicCeilingTime s
      have hsum := hc.add hδ
      have hqfun : q = fun j => c j + δ j := funext hqeq
      rw [hqfun]
      simpa using hsum
    have hsample_cross : ∀ j,
        a < ξ (((Nat.ceil (s * (2 : ℝ≥0) ^ j) + 1 : ℕ) : ℝ≥0) /
          (2 : ℝ≥0) ^ j) := by
      intro j
      have hsle : s ≤ (((Nat.ceil (s * (2 : ℝ≥0) ^ j) + 1 : ℕ) : ℝ≥0) /
          (2 : ℝ≥0) ^ j) := by
        rw [le_div_iff₀ (by positivity)]
        calc
          s * (2 : ℝ≥0) ^ j ≤ (Nat.ceil (s * (2 : ℝ≥0) ^ j) : ℝ≥0) := by
            exact_mod_cast (Nat.le_ceil (s * (2 : ℝ≥0) ^ j))
          _ ≤ (Nat.ceil (s * (2 : ℝ≥0) ^ j) + 1 : ℕ) := by
            calc
              (Nat.ceil (s * (2 : ℝ≥0) ^ j) : ℝ≥0) ≤
                  (Nat.ceil (s * (2 : ℝ≥0) ^ j) : ℝ≥0) + 1 :=
                le_add_of_nonneg_right (by positivity)
              _ = (Nat.ceil (s * (2 : ℝ≥0) ^ j) + 1 : ℕ) := by norm_cast
      exact lt_of_lt_of_le hsa (hmono hsle)
    have hτle : ∀ j, τ j ≤ (Nat.ceil (s * (2 : ℝ≥0) ^ j) : WithTop ℕ) := by
      intro j
      apply Function.hittingAfter_le_of_mem (show (0 : ℕ) ≤ _ by omega)
      simpa [τ, Nat.cast_add, Nat.cast_one] using hsample_cross j
    have hTleq : ∀ j, T j ≤ q j := by
      intro j
      have hnat := WithTop.untopA_le (hτle j)
      dsimp [T, q]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.add_le_add_right hnat 1
    have hqeventually : ∀ᶠ j : ℕ in Filter.atTop, q j < b :=
      (tendsto_order.1 hq).2 b (by exact_mod_cast hsb)
    filter_upwards [hqeventually, Filter.Eventually.of_forall hTleq] with j hqj hTj
    exact lt_of_le_of_lt hTj hqj

/-- Any right-continuous companion process converges at the sampled crossing
times, once its paths are right-continuous at the actual passage time. -/
theorem tendsto_process_at_dyadicSampledFirstCrossingTime
    (ξ f : ℝ≥0 → ℝ) (a : ℝ)
    (hmono : Monotone ξ)
    (hrightξ : ∀ t : ℝ≥0, ContinuousWithinAt ξ (Set.Ici t) t)
    {S : ℝ≥0∞} (hS : S = firstPassageTime ξ a) (hfinite : S ≠ ⊤)
    (hrightf : ContinuousWithinAt f (Set.Ici S.toNNReal) S.toNNReal) :
    Tendsto (fun j : ℕ => f ((((Function.hittingAfter
        (fun n => ξ (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j))
        {x : ℝ | a < x} 0).untopA + 1 : ℕ) : ℝ≥0) /
          (2 : ℝ≥0) ^ j))
      Filter.atTop (𝓝 (f S.toNNReal)) := by
  let T : ℕ → ℝ≥0 := fun j => (((Function.hittingAfter
    (fun n => ξ (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j))
    {x : ℝ | a < x} 0).untopA + 1 : ℕ) : ℝ≥0) /
      (2 : ℝ≥0) ^ j
  have htime : Tendsto T Filter.atTop (𝓝 S.toNNReal) := by
    simpa [T] using tendsto_dyadicSampledFirstCrossingTime
      ξ a hmono hrightξ hS hfinite
  have hlower : ∀ j, S.toNNReal ≤ T j := by
    intro j
    exact dyadicSampledFirstCrossingTime_lower ξ a hmono hrightξ hS hfinite j
  exact tendsto_process_of_continuousWithinAt_of_approach_from_above
    f T hrightf htime hlower

/-- The two coordinates of an additive process converge jointly along the
dyadic sampled first-crossing times. -/
theorem tendsto_pair_at_dyadicSampledFirstCrossingTime
    (ξ X C : ℝ≥0 → ℝ) (a : ℝ)
    (hmono : Monotone ξ)
    (hrightξ : ∀ t : ℝ≥0, ContinuousWithinAt ξ (Set.Ici t) t)
    {S : ℝ≥0∞} (hS : S = firstPassageTime ξ a) (hfinite : S ≠ ⊤)
    (hXright : ContinuousWithinAt X (Set.Ici S.toNNReal) S.toNNReal)
    (hCright : ContinuousWithinAt C (Set.Ici S.toNNReal) S.toNNReal) :
    Tendsto (fun j : ℕ =>
      (X ((((Function.hittingAfter
        (fun n => ξ (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j))
        {x : ℝ | a < x} 0).untopA + 1 : ℕ) : ℝ≥0) /
          (2 : ℝ≥0) ^ j),
       C ((((Function.hittingAfter
        (fun n => ξ (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j))
        {x : ℝ | a < x} 0).untopA + 1 : ℕ) : ℝ≥0) /
          (2 : ℝ≥0) ^ j)))
      Filter.atTop (𝓝 (X S.toNNReal, C S.toNNReal)) := by
  have hX := tendsto_process_at_dyadicSampledFirstCrossingTime
    ξ X a hmono hrightξ hS hfinite hXright
  have hC := tendsto_process_at_dyadicSampledFirstCrossingTime
    ξ C a hmono hrightξ hS hfinite hCright
  exact hX.prodMk_nhds hC

/-- The exponential martingale values along the sampled crossings converge to
the value at the actual passage time. -/
theorem tendsto_exp_linear_at_dyadicSampledFirstCrossingTime
    (ξ X C : ℝ≥0 → ℝ) (a κ γ : ℝ)
    (hmono : Monotone ξ)
    (hrightξ : ∀ t : ℝ≥0, ContinuousWithinAt ξ (Set.Ici t) t)
    {S : ℝ≥0∞} (hS : S = firstPassageTime ξ a) (hfinite : S ≠ ⊤)
    (hXright : ContinuousWithinAt X (Set.Ici S.toNNReal) S.toNNReal)
    (hCright : ContinuousWithinAt C (Set.Ici S.toNNReal) S.toNNReal) :
    Tendsto (fun j : ℕ => Real.exp
      (κ * X ((((Function.hittingAfter
        (fun n => ξ (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j))
        {x : ℝ | a < x} 0).untopA + 1 : ℕ) : ℝ≥0) /
          (2 : ℝ≥0) ^ j) +
       γ * C ((((Function.hittingAfter
        (fun n => ξ (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j))
        {x : ℝ | a < x} 0).untopA + 1 : ℕ) : ℝ≥0) /
          (2 : ℝ≥0) ^ j)))
      Filter.atTop (𝓝 (Real.exp (κ * X S.toNNReal + γ * C S.toNNReal))) := by
  have hpair := tendsto_pair_at_dyadicSampledFirstCrossingTime
    ξ X C a hmono hrightξ hS hfinite hXright hCright
  have hexp : Continuous fun z : ℝ × ℝ => Real.exp (κ * z.1 + γ * z.2) := by
    fun_prop
  exact (hexp.tendsto (X S.toNNReal, C S.toNNReal)).comp hpair

/-- The ENNReal-valued exponential weights inherit the same sampled-time
limit by continuity of `ENNReal.ofReal`. -/
theorem tendsto_ennreal_exp_linear_at_dyadicSampledFirstCrossingTime
    (ξ X C : ℝ≥0 → ℝ) (a κ γ : ℝ)
    (hmono : Monotone ξ)
    (hrightξ : ∀ t : ℝ≥0, ContinuousWithinAt ξ (Set.Ici t) t)
    {S : ℝ≥0∞} (hS : S = firstPassageTime ξ a) (hfinite : S ≠ ⊤)
    (hXright : ContinuousWithinAt X (Set.Ici S.toNNReal) S.toNNReal)
    (hCright : ContinuousWithinAt C (Set.Ici S.toNNReal) S.toNNReal) :
    Tendsto (fun j : ℕ => ENNReal.ofReal (Real.exp
      (κ * X ((((Function.hittingAfter
        (fun n => ξ (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j))
        {x : ℝ | a < x} 0).untopA + 1 : ℕ) : ℝ≥0) /
          (2 : ℝ≥0) ^ j) +
       γ * C ((((Function.hittingAfter
        (fun n => ξ (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j))
        {x : ℝ | a < x} 0).untopA + 1 : ℕ) : ℝ≥0) /
          (2 : ℝ≥0) ^ j))))
      Filter.atTop (𝓝 (ENNReal.ofReal
        (Real.exp (κ * X S.toNNReal + γ * C S.toNNReal)))) := by
  exact (ENNReal.continuous_ofReal.tendsto
    (Real.exp (κ * X S.toNNReal + γ * C S.toNNReal))).comp
      (tendsto_exp_linear_at_dyadicSampledFirstCrossingTime
        ξ X C a κ γ hmono hrightξ hS hfinite hXright hCright)

/-- Fatou passes uniform bounds through a limit on finite stopping times,
with the infinite-time contribution explicitly set to zero. -/
theorem lintegral_finitePart_le_of_ae_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → Ω → ℝ≥0∞) (hf : ∀ j, Measurable (f j))
    (S : Ω → ℝ≥0∞) (g : Ω → ℝ≥0∞) (C : ℝ≥0∞)
    (hbound : ∀ j, ∫⁻ ω, f j ω ∂P ≤ C)
    (hlim : ∀ᵐ ω ∂P, S ω ≠ ⊤ →
      Tendsto (fun j => f j ω) Filter.atTop (𝓝 (g ω))) :
    ∫⁻ ω, (if S ω = ⊤ then 0 else g ω) ∂P ≤ C := by
  apply lintegral_le_of_le_liminf_uniform_bound P f hf _ C hbound
  filter_upwards [hlim] with ω hω
  by_cases htop : S ω = ⊤
  · simp [htop]
  · simp only [ite_eq_right htop]
    exact (hω htop).liminf_eq.ge
/-- Pathwise monotonicity and right continuity yield the almost-sure sampled
exponential limit at the random first-passage time. -/
theorem ae_tendsto_ennreal_exp_linear_at_dyadicSampledFirstCrossingTime
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ X C : ℝ≥0 → Ω → ℝ) (a κ γ : ℝ)
    (hreg : ∀ᵐ ω ∂P,
      Monotone (fun t => ξ t ω) ∧
      (∀ t : ℝ≥0, ContinuousWithinAt (fun u => ξ u ω) (Set.Ici t) t) ∧
      (∀ t : ℝ≥0, ContinuousWithinAt (fun u => X u ω) (Set.Ici t) t) ∧
      (∀ t : ℝ≥0, ContinuousWithinAt (fun u => C u ω) (Set.Ici t) t)) :
    ∀ᵐ ω ∂P,
      firstPassageTime (fun t => ξ t ω) a ≠ ⊤ →
      Tendsto (fun j : ℕ => ENNReal.ofReal (Real.exp
        (κ * X ((((Function.hittingAfter
          (fun n => ξ (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω)
          {x : ℝ | a < x} 0).untopA + 1 : ℕ) : ℝ≥0) /
            (2 : ℝ≥0) ^ j) ω +
         γ * C ((((Function.hittingAfter
          (fun n => ξ (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω)
          {x : ℝ | a < x} 0).untopA + 1 : ℕ) : ℝ≥0) /
            (2 : ℝ≥0) ^ j) ω)))
        Filter.atTop (𝓝 (ENNReal.ofReal (Real.exp
          (κ * X (firstPassageTime (fun t => ξ t ω) a).toNNReal ω +
           γ * C (firstPassageTime (fun t => ξ t ω) a).toNNReal ω)))) := by
  filter_upwards [hreg] with ω hω
  rcases hω with ⟨hmono, hξright, hXright, hCright⟩
  intro hfinite
  exact tendsto_ennreal_exp_linear_at_dyadicSampledFirstCrossingTime
    (fun t => ξ t ω) (fun t => X t ω) (fun t => C t ω) a κ γ
    hmono hξright rfl hfinite
    (hXright (firstPassageTime (fun t => ξ t ω) a).toNNReal)
    (hCright (firstPassageTime (fun t => ξ t ω) a).toNNReal)

/-- Uniform dyadic stopped-weight estimates pass to the continuous
first-passage exponential, with infinite passage time assigned zero. -/
theorem lintegral_finitePassage_exp_linear_le_of_dyadic_bounds
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ X C : ℝ≥0 → Ω → ℝ) (a κ γ : ℝ)
    (hreg : ∀ᵐ ω ∂P,
      Monotone (fun t => ξ t ω) ∧
      (∀ t : ℝ≥0, ContinuousWithinAt (fun u => ξ u ω) (Set.Ici t) t) ∧
      (∀ t : ℝ≥0, ContinuousWithinAt (fun u => X u ω) (Set.Ici t) t) ∧
      (∀ t : ℝ≥0, ContinuousWithinAt (fun u => C u ω) (Set.Ici t) t))
    (f : ℕ → Ω → ℝ≥0∞)
    (hf : ∀ j, Measurable (f j))
    (hident : ∀ᵐ ω ∂P, ∀ j,
      firstPassageTime (fun t => ξ t ω) a ≠ ⊤ →
      f j ω = ENNReal.ofReal (Real.exp
      (κ * X ((((Function.hittingAfter
        (fun n => ξ (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω)
        {x : ℝ | a < x} 0).untopA + 1 : ℕ) : ℝ≥0) /
          (2 : ℝ≥0) ^ j) ω +
       γ * C ((((Function.hittingAfter
        (fun n => ξ (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω)
        {x : ℝ | a < x} 0).untopA + 1 : ℕ) : ℝ≥0) /
          (2 : ℝ≥0) ^ j) ω)))
    (K : ℝ≥0∞) (hbound : ∀ j, ∫⁻ ω, f j ω ∂P ≤ K) :
    ∫⁻ ω, (if firstPassageTime (fun t => ξ t ω) a = ⊤ then 0 else
      ENNReal.ofReal (Real.exp
        (κ * X (firstPassageTime (fun t => ξ t ω) a).toNNReal ω +
         γ * C (firstPassageTime (fun t => ξ t ω) a).toNNReal ω))) ∂P ≤ K := by
  let S : Ω → ℝ≥0∞ := fun ω => firstPassageTime (fun t => ξ t ω) a
  let g : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp
    (κ * X (S ω).toNNReal ω + γ * C (S ω).toNNReal ω))
  have hlim : ∀ᵐ ω ∂P, S ω ≠ ⊤ →
      Tendsto (fun j => f j ω) Filter.atTop (𝓝 (g ω)) := by
    filter_upwards [ae_tendsto_ennreal_exp_linear_at_dyadicSampledFirstCrossingTime
      P ξ X C a κ γ hreg, hident] with ω hω hid
    intro hfinite
    have hω' := hω hfinite
    apply hω'.congr'
    filter_upwards [Filter.Eventually.of_forall fun j => hid j hfinite] with j hj
    exact hj.symm
  have hresult := lintegral_finitePart_le_of_ae_tendsto
    P f hf S g K hbound hlim
  simpa only [S, g] using hresult

/-- At a finite passage time, the negative count exponential is bounded by
the combined height/count exponential, so its finite-part integral inherits
the height estimate. -/
theorem lintegral_finitePart_count_exp_le_of_height
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Ω → ℝ≥0∞) (X C : ℝ≥0 → Ω → ℝ) (a κ γ : ℝ)
    (hκ : 0 ≤ κ)
    (hlevel : ∀ᵐ ω ∂P, S ω ≠ ⊤ → a ≤ X (S ω).toNNReal ω)
    (K : ℝ≥0∞)
    (hbound : ∫⁻ ω, (if S ω = ⊤ then 0 else ENNReal.ofReal
      (Real.exp (κ * X (S ω).toNNReal ω + γ * C (S ω).toNNReal ω))) ∂P ≤ K) :
    ∫⁻ ω, (if S ω = ⊤ then 0 else ENNReal.ofReal
      (Real.exp (γ * C (S ω).toNNReal ω))) ∂P ≤
        ENNReal.ofReal (Real.exp (-κ * a)) * K := by
  let A : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-κ * a))
  have hAfinite : A ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpoint : ∀ᵐ ω ∂P,
      (if S ω = ⊤ then 0 else ENNReal.ofReal
        (Real.exp (γ * C (S ω).toNNReal ω))) ≤
      A * (if S ω = ⊤ then 0 else ENNReal.ofReal
        (Real.exp (κ * X (S ω).toNNReal ω + γ * C (S ω).toNNReal ω))) := by
    filter_upwards [hlevel] with ω hω
    by_cases htop : S ω = ⊤
    · simp [htop]
    · have hweight := exp_count_le_height_count_weight
        (κ := κ) (γ := γ) (x := a)
        (ξ := X (S ω).toNNReal ω) (n := C (S ω).toNNReal ω)
        hκ (hω htop)
      have hmul : A * ENNReal.ofReal
          (Real.exp (κ * X (S ω).toNNReal ω + γ * C (S ω).toNNReal ω)) =
          ENNReal.ofReal (Real.exp (-κ * a) *
            Real.exp (κ * X (S ω).toNNReal ω + γ * C (S ω).toNNReal ω)) := by
        change ENNReal.ofReal (Real.exp (-κ * a)) * _ = _
        rw [ENNReal.ofReal_mul (by positivity)]
      simp only [ite_eq_right htop]
      rw [hmul]
      exact ENNReal.ofReal_le_ofReal hweight
  calc
    ∫⁻ ω, (if S ω = ⊤ then 0 else ENNReal.ofReal
        (Real.exp (γ * C (S ω).toNNReal ω))) ∂P ≤
      ∫⁻ ω, A * (if S ω = ⊤ then 0 else ENNReal.ofReal
        (Real.exp (κ * X (S ω).toNNReal ω + γ * C (S ω).toNNReal ω))) ∂P :=
      lintegral_mono_ae hpoint
    _ = A * ∫⁻ ω, (if S ω = ⊤ then 0 else ENNReal.ofReal
          (Real.exp (κ * X (S ω).toNNReal ω + γ * C (S ω).toNNReal ω))) ∂P :=
      lintegral_const_mul' _ _ hAfinite
    _ ≤ A * K := mul_le_mul_of_nonneg_left hbound (by positivity)

/-- Chernoff's bound applies to a count restricted to finite passage times;
the null infinite-time part is filled with zero before applying the global
count inequality. -/
theorem measure_finitePart_natCount_le_of_exp_moment_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Ω → ℝ≥0∞) (hSmeas : Measurable S) (N : Ω → ℕ) (hN : Measurable N)
    (hSfinite : ∀ᵐ ω ∂P, S ω ≠ ⊤) (m : ℕ) {γ A : ℝ}
    (hγ : γ < 0) (hA : 0 ≤ A)
    (hMoment : ∫⁻ ω, (if S ω = ⊤ then 0 else ENNReal.ofReal
      (Real.exp (γ * (N ω : ℝ)))) ∂P ≤ ENNReal.ofReal A) :
    P {ω | S ω ≠ ⊤ ∧ (N ω : ℝ) ≤ m} ≤
      ENNReal.ofReal (Real.exp (-(γ * (m : ℝ))) * A) := by
  let N' : Ω → ℕ := fun ω => if S ω = ⊤ then 0 else N ω
  have hN'meas : Measurable N' := by
    apply Measurable.ite
      (measurableSet_eq_fun hSmeas measurable_const)
    · exact measurable_const
    · exact hN
  have hMoment' : ∫⁻ ω, ENNReal.ofReal
      (Real.exp (γ * (N' ω : ℝ))) ∂P ≤ ENNReal.ofReal A := by
    have hcongr : (fun ω => ENNReal.ofReal
        (Real.exp (γ * (N' ω : ℝ)))) =ᵐ[P]
        (fun ω => if S ω = ⊤ then 0 else ENNReal.ofReal
          (Real.exp (γ * (N ω : ℝ)))) := by
      filter_upwards [hSfinite] with ω hfinite
      simp [N', hfinite]
    rw [lintegral_congr_ae hcongr]
    exact hMoment
  have hprob := measure_natCount_le_of_exp_moment_le P N' hN'meas m hγ hA hMoment'
  apply le_trans (measure_mono ?_) hprob
  intro ω hω
  rcases hω with ⟨hfinite, hcount⟩
  change (N' ω : ℝ) ≤ (m : ℝ)
  simpa [N', hfinite] using hcount

/-- The optional-stopping moment bound yields the finite-passage Chernoff
estimate after the passage height has reached its threshold. -/
theorem measure_finitePart_natCount_le_of_stopped_exp_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Ω → ℝ≥0∞) (hSmeas : Measurable S) (N : Ω → ℕ) (hN : Measurable N)
    (X C : ℝ≥0 → Ω → ℝ) (a κ γ : ℝ)
    (hκ : 0 ≤ κ) (hγ : γ < 0)
    (hSfinite : ∀ᵐ ω ∂P, S ω ≠ ⊤)
    (hlevel : ∀ᵐ ω ∂P, S ω ≠ ⊤ → a ≤ X (S ω).toNNReal ω)
    (hNvalue : ∀ᵐ ω ∂P, S ω ≠ ⊤ →
      (N ω : ℝ) = C (S ω).toNNReal ω)
    (hstop : ∫⁻ ω, (if S ω = ⊤ then 0 else ENNReal.ofReal
      (Real.exp (κ * X (S ω).toNNReal ω + γ * C (S ω).toNNReal ω))) ∂P ≤ 1)
    (m : ℕ) :
    P {ω | S ω ≠ ⊤ ∧ (N ω : ℝ) ≤ m} ≤
      ENNReal.ofReal (Real.exp (-(γ * (m : ℝ))) * Real.exp (-κ * a)) := by
  have hcountMoment := lintegral_finitePart_count_exp_le_of_height
    P S X C a κ γ hκ hlevel 1 hstop
  have hcountMoment' : ∫⁻ ω, (if S ω = ⊤ then 0 else ENNReal.ofReal
      (Real.exp (γ * C (S ω).toNNReal ω))) ∂P ≤
      ENNReal.ofReal (Real.exp (-κ * a)) := by
    simpa using hcountMoment
  have hcountMomentN : ∫⁻ ω, (if S ω = ⊤ then 0 else ENNReal.ofReal
      (Real.exp (γ * (N ω : ℝ)))) ∂P ≤
      ENNReal.ofReal (Real.exp (-κ * a)) := by
    have hcongr : (fun ω => if S ω = ⊤ then 0 else ENNReal.ofReal
        (Real.exp (γ * C (S ω).toNNReal ω))) =ᵐ[P]
        (fun ω => if S ω = ⊤ then 0 else ENNReal.ofReal
          (Real.exp (γ * (N ω : ℝ)))) := by
      filter_upwards [hNvalue] with ω hvalue
      by_cases htop : S ω = ⊤
      · simp [htop]
      · simp only [ite_eq_right htop]
        rw [hvalue htop]
    rw [← lintegral_congr_ae hcongr]
    exact hcountMoment'
  exact measure_finitePart_natCount_le_of_exp_moment_le
    P S hSmeas N hN hSfinite m (γ := γ) (A := Real.exp (-κ * a))
    hγ (Real.exp_pos _).le hcountMomentN

/-- At the logarithmic threshold, the finite-passage Chernoff estimate has
the desired power of the cell-size parameter. -/
theorem measure_finitePart_natCount_le_of_stopped_exp_bound_log
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Ω → ℝ≥0∞) (hSmeas : Measurable S) (N : Ω → ℕ) (hN : Measurable N)
    (X C : ℝ≥0 → Ω → ℝ) (ε κ γ : ℝ)
    (hε : 0 < ε) (hκ : 0 ≤ κ) (hγ : γ < 0)
    (hSfinite : ∀ᵐ ω ∂P, S ω ≠ ⊤)
    (hlevel : ∀ᵐ ω ∂P, S ω ≠ ⊤ → Real.log (1 / ε) ≤ X (S ω).toNNReal ω)
    (hNvalue : ∀ᵐ ω ∂P, S ω ≠ ⊤ →
      (N ω : ℝ) = C (S ω).toNNReal ω)
    (hstop : ∫⁻ ω, (if S ω = ⊤ then 0 else ENNReal.ofReal
      (Real.exp (κ * X (S ω).toNNReal ω + γ * C (S ω).toNNReal ω))) ∂P ≤ 1)
    (m : ℕ) :
    P {ω | S ω ≠ ⊤ ∧ (N ω : ℝ) ≤ m} ≤
      ENNReal.ofReal (Real.exp (-(γ * (m : ℝ))) * ε ^ κ) := by
  simpa only [exp_neg_kappa_log_inv_eq_rpow hε] using
    (measure_finitePart_natCount_le_of_stopped_exp_bound
      P S hSmeas N hN X C (Real.log (1 / ε)) κ γ hκ hγ
      hSfinite hlevel hNvalue hstop m)

set_option linter.style.haveILetI false
/-- The discrete dyadic exponential supermartingales yield the continuous
finite-passage exponential bound. -/
theorem HasStatIndepIncrements.dyadicExpIncrementProduct_finitePassage_lintegral_le
    {Ω : Type*} [MeasurableSpace Ω]
    (X C : ℝ≥0 → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hXC : HasStatIndepIncrements (fun t ω => (X t ω, C t ω)) P)
    (a κ γ : ℝ)
    (hXzero : ∀ ω, X 0 ω = 0) (hCzero : ∀ ω, C 0 ω = 0)
    (hreg : ∀ᵐ ω ∂P,
      Monotone (fun t => X t ω) ∧
      (∀ t : ℝ≥0, ContinuousWithinAt (fun u => X u ω) (Set.Ici t) t) ∧
      (∀ t : ℝ≥0, ContinuousWithinAt (fun u => C u ω) (Set.Ici t) t))
    (hDstrong : ∀ j n, StronglyMeasurable (dyadicPairIncrement X C j n))
    (hRint : ∀ j n, Integrable (dyadicExpIncrementFactor X C j κ γ n) P)
    (hMInt : ∀ j n, Integrable (dyadicExpIncrementProduct X C j κ γ n) P)
    (hMoment : ∀ j : ℕ, ∫ z, Real.exp (κ * z.1 + γ * z.2) ∂
      (P.map (fun ω => (X ((1 : ℝ≥0) / (2 : ℝ≥0) ^ j) ω,
        C ((1 : ℝ≥0) / (2 : ℝ≥0) ^ j) ω))) ≤ 1)
    (hSigma : ∀ j : ℕ, SigmaFiniteFiltration P
      (Filtration.natural (dyadicPairIncrement X C j) (hDstrong j)))
    (f : ℕ → Ω → ℝ≥0∞)
    (hf : ∀ j, Measurable (f j))
    (hfeq : ∀ j ω, f j ω = if dyadicSampledFirstCrossing X j a ω = ⊤ then 0 else
      ENNReal.ofReal (Real.exp
        (κ * X ((((dyadicSampledFirstCrossing X j a ω).untopA + 1 : ℕ) : ℝ≥0) /
          (2 : ℝ≥0) ^ j) ω +
         γ * C ((((dyadicSampledFirstCrossing X j a ω).untopA + 1 : ℕ) : ℝ≥0) /
          (2 : ℝ≥0) ^ j) ω))) :
    ∫⁻ ω, (if firstPassageTime (fun t => X t ω) a = ⊤ then 0 else
      ENNReal.ofReal (Real.exp
        (κ * X (firstPassageTime (fun t => X t ω) a).toNNReal ω +
         γ * C (firstPassageTime (fun t => X t ω) a).toNNReal ω))) ∂P ≤ 1 := by
  have hbound : ∀ j, ∫⁻ ω, f j ω ∂P ≤ 1 := by
    intro j
    haveI : SigmaFiniteFiltration P
        (Filtration.natural (dyadicPairIncrement X C j) (hDstrong j)) := hSigma j
    have hstop := HasStatIndepIncrements.dyadicExpIncrementProduct_firstCrossing_finite_lintegral_le
      X C P hXC j κ γ a hXzero hCzero (hDstrong j) (hRint j) (hMInt j)
      (hMoment j)
    have heq : f j = fun ω =>
        (if dyadicSampledFirstCrossing X j a ω = ⊤ then 0 else
          ENNReal.ofReal (dyadicExpIncrementProduct X C j κ γ
            (dyadicSampledFirstCrossing X j a ω).untopA ω)) := by
      funext ω
      rw [hfeq]
      by_cases htop : dyadicSampledFirstCrossing X j a ω = ⊤
      · simp [htop]
      · simp only [ite_eq_right htop]
        congr 2
        exact (dyadicExpIncrementProduct_eq_exp_endpoint_of_zero
          X C j (dyadicSampledFirstCrossing X j a ω).untopA κ γ
          hXzero hCzero ω).symm
    calc
      ∫⁻ ω, f j ω ∂P = ∫⁻ ω, (if dyadicSampledFirstCrossing X j a ω = ⊤ then 0 else
          ENNReal.ofReal (dyadicExpIncrementProduct X C j κ γ
            (dyadicSampledFirstCrossing X j a ω).untopA ω)) ∂P := by
        rw [heq]
      _ ≤ ∫⁻ ω, ENNReal.ofReal
          (dyadicExpIncrementProduct X C j κ γ 0 ω) ∂P := hstop
      _ ≤ 1 := by
        have hmean := HasStatIndepIncrements.dyadic_expIncrement_mean_le_one
          X C P hXC j κ γ (hMoment j) 0
        have hlintegral : ∫⁻ ω, ENNReal.ofReal
            (dyadicExpIncrementFactor X C j κ γ 0 ω) ∂P ≤ 1 := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hRint j 0)
            (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)]
          exact (ENNReal.ofReal_le_ofReal hmean).trans (by simp)
        simpa [dyadicExpIncrementProduct] using hlintegral
  have hident : ∀ᵐ ω ∂P, ∀ j,
      firstPassageTime (fun t => X t ω) a ≠ ⊤ →
      f j ω = ENNReal.ofReal (Real.exp
        (κ * X ((((Function.hittingAfter
          (fun n => X (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω)
          {x : ℝ | a < x} 0).untopA + 1 : ℕ) : ℝ≥0) /
            (2 : ℝ≥0) ^ j) ω +
         γ * C ((((Function.hittingAfter
          (fun n => X (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω)
          {x : ℝ | a < x} 0).untopA + 1 : ℕ) : ℝ≥0) /
            (2 : ℝ≥0) ^ j) ω)) := by
    filter_upwards [hreg] with ω hω
    rcases hω with ⟨hmono, hXright, _hCright⟩
    intro j hfinite
    have hτfinite := dyadicSampledFirstCrossing_finite
      (fun t => X t ω) a hmono rfl hfinite j
    have hfeq' := hfeq j ω
    rw [dyadicSampledFirstCrossing] at hfeq'
    rw [ite_eq_right hτfinite] at hfeq'
    exact hfeq'
  have hreg' : ∀ᵐ ω ∂P,
      Monotone (fun t => X t ω) ∧
      (∀ t : ℝ≥0, ContinuousWithinAt (fun u => X u ω) (Set.Ici t) t) ∧
      (∀ t : ℝ≥0, ContinuousWithinAt (fun u => X u ω) (Set.Ici t) t) ∧
      (∀ t : ℝ≥0, ContinuousWithinAt (fun u => C u ω) (Set.Ici t) t) := by
    filter_upwards [hreg] with ω hω
    exact ⟨hω.1, hω.2.1, hω.2.1, hω.2.2⟩
  exact lintegral_finitePassage_exp_linear_le_of_dyadic_bounds
    P X X C a κ γ hreg' f hf hident 1 hbound
set_option linter.style.haveILetI true
/-- The inverse-ratio term in S41 is the negative of the closed-band Lévy
mass, in the normalization used by the Poisson exponential formula. -/
theorem inverseRatio_eq_neg_bandMass_factor
    (r : Set.Ioo (1 / 2 : ℝ) 1) :
    ((r : ℝ)⁻¹ - 2) / Real.sqrt ((r : ℝ)⁻¹ - 1) =
      -((2 * (r : ℝ) - 1) /
        Real.sqrt ((r : ℝ) * (1 - (r : ℝ)))) := by
  have hr0 : 0 < (r : ℝ) := by linarith [r.2.1]
  have hr1 : 0 < 1 - (r : ℝ) := by linarith [r.2.2]
  have hnum : (r : ℝ)⁻¹ - 2 = -(2 * (r : ℝ) - 1) / (r : ℝ) := by
    field_simp
    ring
  have hdenArg : (r : ℝ)⁻¹ - 1 = (1 - (r : ℝ)) / (r : ℝ) := by
    field_simp
  rw [hnum, hdenArg, Real.sqrt_div hr1.le]
  have hsqrt : Real.sqrt ((r : ℝ) * (1 - (r : ℝ))) =
      Real.sqrt (r : ℝ) * Real.sqrt (1 - (r : ℝ)) := by
    rw [Real.sqrt_mul hr0.le]
  rw [hsqrt]
  field_simp [Real.sqrt_ne_zero'.mpr hr0, Real.sqrt_ne_zero'.mpr hr1]
  rw [Real.sq_sqrt hr0.le]
  ring

/-- At the S41 value of `κ`, the full Lévy exponential drift balances the
closed-band correction rate. -/
theorem kappaStar_phiGamma_eq_neg_bandMass
    (p : Set.Ioo (0 : ℝ) 1) (γ : Set.Iio (0 : ℝ))
    (r : Set.Ioo (1 / 2 : ℝ) 1) :
    PhiGamma ⟨-kappaStar p γ r,
      neg_lt_neg ((kappaStar_spec p γ r).choose.2)⟩ =
      -((1 - Real.exp (γ : ℝ)) * (1 - (p : ℝ)) *
        (levyMeasureTagged {x : Set.Ioi (0 : ℝ) |
          -Real.log (r : ℝ) ≤ (x : ℝ) ∧
            (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}).toReal) := by
  let B : Set (Set.Ioi (0 : ℝ)) :=
    {x | -Real.log (r : ℝ) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
  have hspec := (kappaStar_spec p γ r).choose_spec
  have hband := levyMeasureTagged_band r
  have hrnum : 0 < 2 * (r : ℝ) - 1 := by nlinarith [r.2.1]
  have hdenpos : 0 < Real.sqrt ((r : ℝ) * (1 - (r : ℝ))) :=
    Real.sqrt_pos.2 (mul_pos (by linarith [r.2.1]) (by linarith [r.2.2]))
  have hmassNonneg : 0 ≤
      2 * Real.sqrt (2 / Real.pi) * (2 * (r : ℝ) - 1) /
        Real.sqrt ((r : ℝ) * (1 - (r : ℝ))) := by positivity
  have hmass : (levyMeasureTagged B).toReal =
      2 * Real.sqrt (2 / Real.pi) * (2 * (r : ℝ) - 1) /
        Real.sqrt ((r : ℝ) * (1 - (r : ℝ))) := by
    rw [hband]
    rw [ENNReal.toReal_ofReal hmassNonneg]
  have hratio := inverseRatio_eq_neg_bandMass_factor r
  have hcoef :
      2 * (1 - (p : ℝ)) * (1 - Real.exp (γ : ℝ)) *
        Real.sqrt (2 / Real.pi) *
        ((r : ℝ)⁻¹ - 2) / Real.sqrt ((r : ℝ)⁻¹ - 1) =
      -((1 - Real.exp (γ : ℝ)) * (1 - (p : ℝ)) *
        (2 * Real.sqrt (2 / Real.pi) * (2 * (r : ℝ) - 1) /
          Real.sqrt ((r : ℝ) * (1 - (r : ℝ))))) := by
    calc
      _ = 2 * (1 - (p : ℝ)) * (1 - Real.exp (γ : ℝ)) *
          Real.sqrt (2 / Real.pi) *
            (((r : ℝ)⁻¹ - 2) / Real.sqrt ((r : ℝ)⁻¹ - 1)) := by ring
      _ = 2 * (1 - (p : ℝ)) * (1 - Real.exp (γ : ℝ)) *
          Real.sqrt (2 / Real.pi) *
            (-(2 * (r : ℝ) - 1) /
              Real.sqrt ((r : ℝ) * (1 - (r : ℝ)))) := by
        rw [hratio]
        ring
      _ = -((1 - Real.exp (γ : ℝ)) * (1 - (p : ℝ)) *
          (2 * Real.sqrt (2 / Real.pi) * (2 * (r : ℝ) - 1) /
            Real.sqrt ((r : ℝ) * (1 - (r : ℝ))))) := by ring
  rw [sub_eq_zero] at hspec
  calc
    PhiGamma ⟨-kappaStar p γ r,
        neg_lt_neg ((kappaStar_spec p γ r).choose.2)⟩ =
        2 * (1 - (p : ℝ)) * (1 - Real.exp (γ : ℝ)) *
          Real.sqrt (2 / Real.pi) *
          ((r : ℝ)⁻¹ - 2) / Real.sqrt ((r : ℝ)⁻¹ - 1) := hspec
    _ = -((1 - Real.exp (γ : ℝ)) * (1 - (p : ℝ)) *
          (levyMeasureTagged B).toReal) := by
      rw [hcoef, hmass]

end LISPowerLaw.Proofs.BalancedPoisson

end
