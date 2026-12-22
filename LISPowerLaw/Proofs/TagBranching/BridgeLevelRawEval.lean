module

public import Mathlib
public import LISPowerLaw.Proofs.BridgeDecomp.TwoSidedLaw.StoppedPieces


/-! Measurable rational-grid evaluation for raw X3 path coordinates. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

/-- The left dyadic approximation to a nonnegative time. -/
noncomputable def dyadicClock (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  (Nat.floor ((t : ℝ) * (2 : ℝ) ^ n) : ℝ≥0) / (2 : ℝ≥0) ^ n

/-- The dyadic clock approximations converge to their requested time. -/
theorem tendsto_dyadicClock (t : ℝ≥0) :
    Tendsto (fun n => dyadicClock n t) atTop (𝓝 t) := by
  apply NNReal.tendsto_coe.1
  let d : ℕ → ℝ := fun n => ((2 : ℝ) ^ n)⁻¹
  let q : ℕ → ℝ := fun n =>
    (Nat.floor ((t : ℝ) * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa [d, Function.comp_def] using tendsto_inv_atTop_zero.comp hpow
  have hbounds : ∀ n, t - d n ≤ q n ∧ q n ≤ t := by
    intro n
    have hp : 0 < (2 : ℝ) ^ n := by positivity
    have hfloorLo : (Nat.floor ((t : ℝ) * (2 : ℝ) ^ n) : ℝ) ≤
        (t : ℝ) * (2 : ℝ) ^ n := by
      exact Nat.floor_le (mul_nonneg (NNReal.coe_nonneg t) (by positivity))
    have hfloorHi : (t : ℝ) * (2 : ℝ) ^ n <
        (Nat.floor ((t : ℝ) * (2 : ℝ) ^ n) : ℝ) + 1 := by
      exact Nat.lt_floor_add_one _
    constructor
    · dsimp [q, d]
      apply (le_div_iff₀ hp).2
      have hinv : ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n = 1 :=
        inv_mul_cancel₀ (ne_of_gt hp)
      nlinarith [hfloorHi, hinv]
    · dsimp [q]
      exact (div_le_iff₀ hp).2 hfloorLo
  have hq : Tendsto q atTop (𝓝 (t : ℝ)) := by
    have hlow : Tendsto (fun n => (t : ℝ) - d n) atTop (𝓝 (t : ℝ)) := by
      simpa using tendsto_const_nhds.sub hd
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    · intro n
      exact (hbounds n).1
    · intro n
      exact (hbounds n).2
  simpa [q, dyadicClock] using hq

/-- Evaluation of a raw path at a dyadic approximation to a measurable time is measurable. -/
theorem measurable_dyadicRawEval (n : ℕ) :
    Measurable (fun z : (ℝ≥0 → ℝ) × ℝ≥0 => z.1 (dyadicClock n z.2)) := by
  let idx : ℝ≥0 → ℕ := fun t => Nat.floor ((t : ℝ) * (2 : ℝ) ^ n)
  have harg : Measurable (fun t : ℝ≥0 => (t : ℝ) * (2 : ℝ) ^ n) := by
    exact (NNReal.continuous_coe.measurable).mul measurable_const
  have hidx : Measurable idx := Nat.measurable_floor.comp harg
  intro s hs
  have hsets : {z : (ℝ≥0 → ℝ) × ℝ≥0 | z.1 (dyadicClock n z.2) ∈ s} =
      ⋃ m : ℕ,
        ({w : ℝ≥0 → ℝ | w ((m : ℝ≥0) / (2 : ℝ≥0) ^ n) ∈ s} ×ˢ
          {t : ℝ≥0 | idx t = m}) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod]
    constructor
    · intro hz
      refine ⟨idx z.2, ?_, ?_⟩
      · simpa [dyadicClock, idx] using hz
      · rfl
    · rintro ⟨m, hm, hidxm⟩
      have htime : dyadicClock n z.2 = (m : ℝ≥0) / (2 : ℝ≥0) ^ n := by
        simp [dyadicClock, idx, hidxm]
      simpa [htime] using hm
  change MeasurableSet {z : (ℝ≥0 → ℝ) × ℝ≥0 |
    z.1 (dyadicClock n z.2) ∈ s}
  rw [hsets]
  exact MeasurableSet.iUnion fun m =>
    ((measurable_pi_apply ((m : ℝ≥0) / (2 : ℝ≥0) ^ n)) hs).prod
      (hidx (MeasurableSet.singleton m))

/-- Extend variable-time evaluation measurably to all raw paths by taking the limsup along
dyadic times. On continuous paths this extension is ordinary evaluation. -/
noncomputable def measurableRawEval (z : (ℝ≥0 → ℝ) × ℝ≥0) : ℝ :=
  Filter.limsup (fun n => z.1 (dyadicClock n z.2)) atTop

theorem measurable_measurableRawEval :
    Measurable (fun z : (ℝ≥0 → ℝ) × ℝ≥0 => measurableRawEval z) := by
  exact Measurable.limsup fun n => measurable_dyadicRawEval n

theorem measurableRawEval_eq_of_continuous {w : ℝ≥0 → ℝ}
    (hw : Continuous w) (t : ℝ≥0) : measurableRawEval (w, t) = w t := by
  have hseq : Tendsto (fun n => w (dyadicClock n t)) atTop (𝓝 (w t)) :=
    hw.continuousAt.tendsto.comp (tendsto_dyadicClock t)
  exact hseq.limsup_eq

end LISPowerLaw.Proofs.TagBranching

end
