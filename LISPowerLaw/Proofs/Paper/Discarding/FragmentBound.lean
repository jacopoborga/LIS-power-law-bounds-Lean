module

public import LISPowerLaw.Frozen.T134_prop_second_step2
public import LISPowerLaw.Proofs.UpperExponent.ScalarBounds

/-! The one-power fragment estimate extracted from the T134 infimum. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Discarding

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- T134's infimum bound is at most one copy of the extremal power. The
supremum over `γ` need not be attained; approximate it from below. -/
theorem balanced_fragment_probability_le_one_power
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (β : Set.Ioo (0 : ℝ) (Real.log 2)) (δ : Set.Ioi (0 : ℝ))
    (hatt : lambdaUpper ⟨p, hp0, hp1⟩ = min ((β : ℝ) * δ)
      (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ +
        kappaStar ⟨p, hp0, hp1⟩ γ (expNeg β)))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm : 0 < ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊) :
    P {ω | (volume (balancedCell (e ω) (s ω) (expNeg β) (U ω)
      ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊)).toReal < ε} ≤
      ENNReal.ofReal (ε ^ (lambdaUpper ⟨p, hp0, hp1⟩)) := by
  let m : ℕ := ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊
  have hround := LISPowerLaw.Proofs.UpperExponent.rounding_bounds β δ ε hε0 hε1
  have hgate := LISPowerLaw.Gates.W3.prop_second_step2 p hp0 hp1 P e s U
    he_meas he hs hes hU hU_ind (expNeg β) m hm ε hε0 hε1
  let g : Set.Iio (0 : ℝ) → ℝ := fun γ =>
    (γ : ℝ) * δ + kappaStar ⟨p, hp0, hp1⟩ γ (expNeg β)
  let q : ℝ≥0∞ := ⨅ γ : Set.Iio (0 : ℝ),
    ENNReal.ofReal (Real.exp (-(γ : ℝ) * m) *
      ε ^ kappaStar ⟨p, hp0, hp1⟩ γ (expNeg β))
  have hsup : BddAbove (Set.range g) := by
    simpa [g] using LISPowerLaw.lambdaUpper_inner_bddAbove ⟨p, hp0, hp1⟩ β δ
  have hlamSup : lambdaUpper ⟨p, hp0, hp1⟩ ≤ ⨆ γ : Set.Iio (0 : ℝ), g γ := by
    rw [hatt]
    exact min_le_right _ _
  have hrec : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp hn
  have hc : Tendsto (fun n : ℕ => lambdaUpper ⟨p, hp0, hp1⟩ - ((n : ℝ) + 1)⁻¹)
      atTop (𝓝 (lambdaUpper ⟨p, hp0, hp1⟩)) := by
    simpa using tendsto_const_nhds.sub hrec
  have hpowlim : Tendsto
      (fun n : ℕ => ENNReal.ofReal
        (ε ^ (lambdaUpper ⟨p, hp0, hp1⟩ - ((n : ℝ) + 1)⁻¹))) atTop
      (𝓝 (ENNReal.ofReal (ε ^ (lambdaUpper ⟨p, hp0, hp1⟩)))) := by
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuousAt_const_rpow hε0.ne').tendsto.comp hc)
  have hqle : q ≤ ENNReal.ofReal (ε ^ (lambdaUpper ⟨p, hp0, hp1⟩)) := by
    apply ge_of_tendsto hpowlim
    filter_upwards with n
    let c : ℝ := lambdaUpper ⟨p, hp0, hp1⟩ - ((n : ℝ) + 1)⁻¹
    have hcLam : c < lambdaUpper ⟨p, hp0, hp1⟩ := by
      dsimp [c]
      have hrecpos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      linarith
    have hcsup : c < ⨆ γ : Set.Iio (0 : ℝ), g γ := lt_of_lt_of_le hcLam hlamSup
    obtain ⟨γ, hγ⟩ := (lt_ciSup_iff hsup).1 hcsup
    have hbase : Real.exp (-(γ : ℝ) * m) *
        ε ^ kappaStar ⟨p, hp0, hp1⟩ γ (expNeg β) ≤ ε ^ c := by
      have hroundγ : Real.exp (-(γ : ℝ) * m) ≤ ε ^ ((γ : ℝ) * δ) := by
        simpa [m] using hround.2.1 γ
      have hmul := mul_le_mul_of_nonneg_right hroundγ
        (Real.rpow_nonneg hε0.le
          (kappaStar ⟨p, hp0, hp1⟩ γ (expNeg β)))
      calc
        _ ≤ ε ^ ((γ : ℝ) * δ) *
            ε ^ kappaStar ⟨p, hp0, hp1⟩ γ (expNeg β) := hmul
        _ = ε ^ g γ := by rw [← Real.rpow_add hε0]
        _ ≤ ε ^ c := Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le hγ.le
    have hqterm : q ≤ ENNReal.ofReal
        (Real.exp (-(γ : ℝ) * m) * ε ^ kappaStar ⟨p, hp0, hp1⟩ γ (expNeg β)) := by
      dsimp [q]
      exact iInf_le _ γ
    exact hqterm.trans (ENNReal.ofReal_le_ofReal hbase)
  have hgate' : P {ω | (volume (balancedCell (e ω) (s ω) (expNeg β) (U ω) m)).toReal < ε} ≤ q := by
    simpa only [q] using hgate
  simpa only [m] using hgate'.trans hqle

end LISPowerLaw.Proofs.Paper.Discarding

end
