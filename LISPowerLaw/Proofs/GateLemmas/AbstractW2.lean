module

public import Mathlib
public import LISPowerLaw.Frozen.D04_permLIS
public import LISPowerLaw.Frozen.D05_inducedPerm

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal

namespace LISPowerLaw.Proofs.GateLemmas

open LISPowerLaw

theorem card_le_permLIS_inducedPerm {n : ℕ} (z : Fin n → I × I) (A : Finset (Fin n))
    (hinj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (z a).1 ≠ (z b).1)
    (hmono : ∀ a ∈ A, ∀ b ∈ A, (z a).1 < (z b).1 → (z a).2 < (z b).2) :
    A.card ≤ permLIS (inducedPerm z) := by
  classical
  let x : Fin n → I := fun i => (z i).1
  let y : Fin n → I := fun i => (z i).2
  let sx : Equiv.Perm (Fin n) := Tuple.sort x
  let sy : Equiv.Perm (Fin n) := Tuple.sort y
  let B : Finset (Fin n) := A.image sx.symm
  have hcard : B.card = A.card := Finset.card_image_iff.mpr sx.symm.injective.injOn
  have hB : ∀ i ∈ B, ∀ j ∈ B, i < j → inducedPerm z i < inducedPerm z j := by
    intro i hi j hj hij
    rcases Finset.mem_image.mp hi with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hj with ⟨b, hb, rfl⟩
    have hxa : x a ≤ x b := by
      have h := Tuple.monotone_sort x hij.le
      simpa only [sx, Function.comp_apply, Equiv.apply_symm_apply] using h
    have hab : x a < x b := lt_of_le_of_ne hxa (hinj a ha b hb (by
      intro heq
      subst b
      exact (ne_of_lt hij) rfl))
    have hy := hmono a ha b hb hab
    change (Tuple.sort y).symm ((Tuple.sort x) ((Tuple.sort x).symm a)) <
      (Tuple.sort y).symm ((Tuple.sort x) ((Tuple.sort x).symm b))
    simp only [Equiv.apply_symm_apply]
    by_contra hnot
    have hba : sy.symm b ≤ sy.symm a := le_of_not_gt hnot
    have hsorted := Tuple.monotone_sort y hba
    have : y b ≤ y a := by
      simpa only [sy, Function.comp_apply, Equiv.apply_symm_apply] using hsorted
    exact (not_le_of_gt hy) this
  rw [permLIS]
  have hmem : B ∈ (Finset.univ : Finset (Finset (Fin n))).filter
      (fun S => ∀ i ∈ S, ∀ j ∈ S, i < j → inducedPerm z i < inducedPerm z j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩
  calc
    A.card = B.card := hcard.symm
    _ ≤ ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun S => ∀ i ∈ S, ∀ j ∈ S, i < j → inducedPerm z i < inducedPerm z j)).sup Finset.card :=
        Finset.le_sup hmem

theorem prop_lwbound_zero_one_supremum (qstar : ℝ) (hq0 : 0 < qstar) (hq1 : qstar ≤ 1)
    (hrec : ∀ q : ℝ, 0 < q → q < qstar → 1 - (1 - q) ^ 2 ≤ qstar) :
    qstar = 1 := by
  by_contra hne
  have hlt : qstar < 1 := lt_of_le_of_ne hq1 hne
  let q : ℝ := (qstar + qstar ^ 2) / 2
  have hq0' : 0 < q := by dsimp [q]; positivity
  have hq_lt : q < qstar := by dsimp [q]; nlinarith [sq_nonneg (qstar - 1)]
  have h := hrec q hq0' hq_lt
  dsimp [q] at h
  have hpos : 0 < qstar ^ 2 * (1 - qstar) * (3 + qstar) :=
    mul_pos (mul_pos (sq_pos_of_pos hq0) (by linarith)) (by linarith)
  nlinarith [hpos]

theorem lwbound_general_pair_boost
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (LIS : ℕ → Ω → ℕ) (β : ℝ)
    (hbase : ∃ c q : ℝ, 0 < c ∧ 0 < q ∧ ∀ n : ℕ, 1 ≤ n →
      P {ω | (LIS n ω : ℝ) < c * (n : ℝ) ^ β} ≤ ENNReal.ofReal (1 - q))
    (hhp : ∀ c q : ℝ, 0 < c → 0 < q → q < 1 →
      (∀ n : ℕ, 1 ≤ n → P {ω | (LIS n ω : ℝ) < c * (n : ℝ) ^ β} ≤ ENNReal.ofReal (1 - q)) →
      ∀ ε' : ℝ, 0 < ε' → ∃ c' : ℝ, 0 < c' ∧ ∀ n : ℕ, 1 ≤ n →
        P {ω | (LIS n ω : ℝ) < c' * (n : ℝ) ^ β} ≤ ENNReal.ofReal ((1 - q) ^ 2 + 2 * ε'))
    (hzo : ∀ qstar : ℝ, 0 < qstar → qstar ≤ 1 →
      (∀ q : ℝ, 0 < q → q < qstar → 1 - (1 - q) ^ 2 ≤ qstar) → qstar = 1) :
    ∀ r : ℝ, 0 < r → r < 1 → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      P {ω | (LIS n ω : ℝ) < c * (n : ℝ) ^ β} ≤ ENNReal.ofReal (1 - r) := by
  let attainable : Set ℝ := {q | 0 ≤ q ∧ q ≤ 1 ∧ ∃ c : ℝ, 0 < c ∧
    ∀ n : ℕ, 1 ≤ n → P {ω | (LIS n ω : ℝ) < c * (n : ℝ) ^ β} ≤ ENNReal.ofReal (1 - q)}
  obtain ⟨c₀, q₀, hc₀, hq₀, hbase'⟩ := hbase
  let q : ℝ := min q₀ (1 / 2)
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hqle : q ≤ q₀ := min_le_left _ _
  have hqhalf : q ≤ 1 / 2 := min_le_right _ _
  have hqone : q < 1 := by linarith
  have hqmem : q ∈ attainable := by
    refine ⟨le_of_lt hqpos, hqhalf.trans ?_, c₀, hc₀, ?_⟩
    · norm_num
    · intro n hn
      exact (hbase' n hn).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hnonempty : attainable.Nonempty := ⟨q, hqmem⟩
  have hbounded : BddAbove attainable := ⟨1, fun x hx => hx.2.1⟩
  let qstar : ℝ := sSup attainable
  have hqstar_pos : 0 < qstar := by
    have hle := le_csSup hbounded hqmem
    dsimp [qstar]
    linarith
  have hqstar_le : qstar ≤ 1 := by
    dsimp [qstar]
    exact csSup_le hnonempty (fun x hx => hx.2.1)
  have hrec : ∀ q : ℝ, 0 < q → q < qstar → 1 - (1 - q) ^ 2 ≤ qstar := by
    intro q hqpos' hqsmall
    obtain ⟨q₀, hq₀mem, hqq₀⟩ := (lt_csSup_iff hbounded hnonempty).mp hqsmall
    have hq₀le : q₀ ≤ qstar := le_csSup hbounded hq₀mem
    rcases hq₀mem with ⟨hq₀low, hq₀high, c, hc, h₀⟩
    by_cases hq₀one : q₀ = 1
    · subst q₀
      have hone : qstar = 1 := le_antisymm hqstar_le hq₀le
      rw [hone]
      nlinarith [sq_nonneg (1 - q)]
    have hq₀lt : q₀ < 1 := lt_of_le_of_ne hq₀high hq₀one
    have hboost : q₀ < 1 - (1 - q₀) ^ 2 := by
      have hmul : 0 < q₀ * (1 - q₀) := mul_pos (lt_trans hqpos' hqq₀) (by linarith)
      nlinarith [hmul]
    have hboostmono : 1 - (1 - q) ^ 2 < 1 - (1 - q₀) ^ 2 := by
      have hmul : 0 < (q₀ - q) * (2 - q₀ - q) :=
        mul_pos (sub_pos.mpr hqq₀) (by linarith)
      nlinarith [hmul]
    by_contra hnot
    have hgap : 0 < 1 - (1 - q₀) ^ 2 - qstar := by linarith
    let ε' : ℝ := (1 - (1 - q₀) ^ 2 - qstar) / 4
    have hε' : 0 < ε' := by dsimp [ε']; linarith
    have hq₀pos : 0 < q₀ := lt_trans hqpos' hqq₀
    obtain ⟨c', hc', hnew⟩ := hhp c q₀ hc hq₀pos hq₀lt h₀ ε' hε'
    let qnew : ℝ := 1 - ((1 - q₀) ^ 2 + 2 * ε')
    have hqnewle : qnew ≤ 1 := by dsimp [qnew]; nlinarith [sq_nonneg (1 - q₀)]
    have hqnewpos : 0 < qnew := by
      dsimp [qnew, ε']
      nlinarith [sq_nonneg (1 - q₀)]
    have hqnewgt : qstar < qnew := by
      dsimp [qnew, ε']
      nlinarith
    have hqnewmem : qnew ∈ attainable := by
      refine ⟨le_of_lt hqnewpos, hqnewle, c', hc', ?_⟩
      intro n hn
      calc
        P {ω | (LIS n ω : ℝ) < c' * (n : ℝ) ^ β} ≤
            ENNReal.ofReal ((1 - q₀) ^ 2 + 2 * ε') := hnew n hn
        _ = ENNReal.ofReal (1 - qnew) := by congr 1; dsimp [qnew]; ring
    have hqnewbound : qnew ≤ qstar := le_csSup hbounded hqnewmem
    exact (not_le_of_gt hqnewgt) hqnewbound
  have hqstar_eq : qstar = 1 := hzo qstar hqstar_pos hqstar_le hrec
  intro r hr0 hr1
  have hr_lt : r < sSup attainable := by
    calc
      r < 1 := hr1
      _ = qstar := hqstar_eq.symm
      _ = sSup attainable := rfl
  obtain ⟨q', hq'mem, hrq'⟩ := (lt_csSup_iff hbounded hnonempty).mp hr_lt
  rcases hq'mem with ⟨hq'0, hq'1, c, hc, hq'bound⟩
  refine ⟨c, hc, fun n hn => ?_⟩
  calc
    P {ω | (LIS n ω : ℝ) < c * (n : ℝ) ^ β} ≤ ENNReal.ofReal (1 - q') := hq'bound n hn
    _ ≤ ENNReal.ofReal (1 - r) := ENNReal.ofReal_le_ofReal (by linarith)

theorem prop_lwbound_exponent_upgrade
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (LIS : ℕ → Ω → ℕ) (α β : ℝ) (hαβ : α < β)
    (hhigh : ∀ r : ℝ, 0 < r → r < 1 → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      P {ω | (LIS n ω : ℝ) < c * (n : ℝ) ^ β} ≤ ENNReal.ofReal (1 - r)) :
    Tendsto (fun n : ℕ => P {ω | ¬ ((n : ℝ) ^ α ≤ (LIS n ω : ℝ))}) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  by_cases hεone : 1 ≤ ε
  · filter_upwards [Filter.Eventually.of_forall (fun n : ℕ =>
      calc
        P {ω | ¬ ((n : ℝ) ^ α ≤ (LIS n ω : ℝ))} ≤ P Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
        _ ≤ ε := hεone)] with n hn
    exact hn
  · have hεtop : ε ≠ ∞ := by
      intro htop
      subst ε
      simp at hεone
    have hεreal : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
    let r : ℝ := 1 - min (ε.toReal / 2) (1 / 2)
    have hr0 : 0 < r := by
      dsimp [r]
      have hle := min_le_right (ε.toReal / 2) (1 / 2)
      linarith
    have hr1 : r < 1 := by
      dsimp [r]
      have hmin : 0 < min (ε.toReal / 2) (1 / 2) := by positivity
      linarith
    have hgap : 0 < β - α := sub_pos.mpr hαβ
    obtain ⟨c, hc, hprob⟩ := hhigh r hr0 hr1
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (β - α)) atTop atTop :=
      (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
    have hevent : ∀ᶠ n : ℕ in atTop, c⁻¹ ≤ (n : ℝ) ^ (β - α) :=
      hpow.eventually (eventually_ge_atTop c⁻¹)
    have hevent' : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ α ≤ c * (n : ℝ) ^ β := by
      filter_upwards [hevent, eventually_ge_atTop (1 : ℕ)] with n hn hn1
      have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
      have hn0 : 0 ≤ (n : ℝ) := le_of_lt hnpos
      have hnalpha : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg hn0 _
      have hmul : 1 ≤ c * (n : ℝ) ^ (β - α) := by
        calc
          1 = c * c⁻¹ := by rw [mul_inv_cancel₀ hc.ne']
          _ ≤ c * (n : ℝ) ^ (β - α) := mul_le_mul_of_nonneg_left hn hc.le
      have hpowmul : (n : ℝ) ^ β = (n : ℝ) ^ α * (n : ℝ) ^ (β - α) := by
        rw [← Real.rpow_add hnpos]
        congr 1
        ring
      calc
        (n : ℝ) ^ α ≤ (n : ℝ) ^ α * (c * (n : ℝ) ^ (β - α)) := by nlinarith [hnalpha, hmul]
        _ = c * (n : ℝ) ^ β := by rw [hpowmul]; ring
    filter_upwards [hevent', eventually_ge_atTop (1 : ℕ)] with n hpowbound hn
    have hsub : {ω | ¬ ((n : ℝ) ^ α ≤ (LIS n ω : ℝ))} ⊆
        {ω | (LIS n ω : ℝ) < c * (n : ℝ) ^ β} := by
      intro ω hω
      have hlt : (LIS n ω : ℝ) < (n : ℝ) ^ α := lt_of_not_ge hω
      exact hlt.trans_le hpowbound
    have hreal : ENNReal.ofReal (1 - r) ≤ ε := by
      rw [ENNReal.ofReal_le_iff_le_toReal hεtop]
      dsimp [r]
      have hle : min (ε.toReal / 2) (1 / 2) ≤ ε.toReal := by
        have := min_le_left (ε.toReal / 2) (1 / 2)
        linarith
      linarith
    exact (measure_mono hsub).trans ((hprob n hn).trans hreal)

end LISPowerLaw.Proofs.GateLemmas

end
