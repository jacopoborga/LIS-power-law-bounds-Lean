module

public import LISPowerLaw.Frozen.T49_prop_lwbound

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.LawForms

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- Proposition 4.1, escape to infinity in probability at every real threshold. -/
theorem prop4_1_diverges_in_probability (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (M : Ω → ProbabilityMeasure (I × I))
    (Z : ℕ → Ω → I × I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hM_meas : Measurable[_, borel _] M)
    (hM : ∀ᵐ ω ∂P, (M ω : Measure (I × I)) = sepPermuton (e ω) (s ω))
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ : IsCondIIDSample P M Z) :
    ∀ α < alphaStar ⟨p, hp0, hp1⟩, ∀ K : ℝ,
      Tendsto (fun n : ℕ => P {ω |
        (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) / (n : ℝ) ^ α ≤ K})
        atTop (𝓝 0) := by
  intro α hα K
  obtain ⟨β, hαβ, hβα⟩ := exists_between hα
  have hsmall := LISPowerLaw.Gates.prop_lwbound p hp0 hp1 P e s M Z
    he_meas he hs hes hM_meas hM hZ_meas hZ β hβα
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (β - α)) atTop atTop := by
    exact (tendsto_rpow_atTop (sub_pos.mpr hαβ)).comp tendsto_natCast_atTop_atTop
  have hK : ∀ᶠ n : ℕ in atTop, K < (n : ℝ) ^ (β - α) := by
    exact hpow.eventually_gt_atTop K
  have hn : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hle : ∀ᶠ n : ℕ in atTop,
      P {ω | (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) / (n : ℝ) ^ α ≤ K} ≤
        P {ω | ¬ ((n : ℝ) ^ β ≤
          (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ))} := by
    filter_upwards [hK, hn] with n hKn hn
    apply measure_mono
    intro ω hω hnot
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have ha : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hnR _
    have hprod :
        (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) <
          (n : ℝ) ^ α * (n : ℝ) ^ (β - α) := by
      calc
        _ ≤ K * (n : ℝ) ^ α := (div_le_iff₀ ha).mp hω
        _ < (n : ℝ) ^ (β - α) * (n : ℝ) ^ α := mul_lt_mul_of_pos_right hKn ha
        _ = _ := by ring
    have hpoweq : (n : ℝ) ^ α * (n : ℝ) ^ (β - α) = (n : ℝ) ^ β := by
      rw [← Real.rpow_add hnR]
      congr 1
      ring
    rw [hpoweq] at hprod
    exact (not_le_of_gt hprod) hnot
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
    (Eventually.of_forall fun _ => bot_le) hle

end LISPowerLaw.Proofs.Paper.LawForms

end
