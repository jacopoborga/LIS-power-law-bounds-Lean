module

public import Mathlib
public import LISPowerLaw.Frozen.T50_prop_upbound

/-! Literal export of Proposition 6.1. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Literal

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem prop6_1_convergence_in_probability (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (M : Ω → ProbabilityMeasure (I × I))
    (Z : ℕ → Ω → I × I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hM_meas : Measurable[_, borel _] M)
    (hM : ∀ᵐ ω ∂P, (M ω : Measure (I × I)) = sepPermuton (e ω) (s ω))
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ : IsCondIIDSample P M Z) :
    ∀ β > betaStar ⟨p, hp0, hp1⟩,
      TendstoInMeasure P
        (fun (n : ℕ) (ω : Ω) =>
          (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) / (n : ℝ) ^ β)
        atTop (fun _ => (0 : ℝ)) := by
  intro β hβ
  let β' : ℝ := (betaStar ⟨p, hp0, hp1⟩ + β) / 2
  have hβ' : betaStar ⟨p, hp0, hp1⟩ < β' := by dsimp [β']; linarith
  have hββ' : β' < β := by dsimp [β']; linarith
  have hup := LISPowerLaw.Gates.prop_upbound p hp0 hp1 P e s M Z
    he_meas he hs hes hM_meas hM hZ_meas hZ β' hβ'
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (β' - β)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by linarith : 0 < β - β')).comp
      tendsto_natCast_atTop_atTop
    convert h using 1
    ext n
    simp only [Function.comp_apply]
    congr 1
    ring
  have hevent : ∀ᶠ n : ℕ in atTop, ∀ ω : Ω,
      ε ≤ ‖(permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) / (n : ℝ) ^ β‖ →
        ¬ ((permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) ≤ (n : ℝ) ^ β') := by
    filter_upwards [eventually_gt_atTop 0, (hpow.eventually (eventually_lt_nhds hε))] with n hn hsmall ω hratio hle
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hpowpos : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos (by positivity) _
    have hnonneg : 0 ≤ (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) := by positivity
    have hratio' : ε ≤ (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) / (n : ℝ) ^ β := by
      have habs := hratio
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hnonneg, abs_of_pos hpowpos] at habs
      exact habs
    have hlarge : ε * (n : ℝ) ^ β ≤ (permLIS (inducedPerm fun i : Fin n => Z i ω) : ℝ) :=
      (le_div_iff₀ hpowpos).mp hratio'
    have hscale : (n : ℝ) ^ β' < ε * (n : ℝ) ^ β := by
      have hsmall' := hsmall
      rw [Real.rpow_sub hnR] at hsmall'
      exact (div_lt_iff₀ hpowpos).mp hsmall'
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hevent] with n hn
  apply measure_mono
  intro ω hω
  exact hn ω (by simpa using hω)

end LISPowerLaw.Proofs.Paper.Literal

end
