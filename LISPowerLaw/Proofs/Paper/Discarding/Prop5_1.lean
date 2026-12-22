module

public import LISPowerLaw.Frozen.T129_sup_delta_beta_attained
public import LISPowerLaw.Frozen.T133_prop_first_step2
public import LISPowerLaw.Frozen.T134_prop_second_step2
public import LISPowerLaw.Frozen.T135_cor_key_estimates_survival
public import LISPowerLaw.Frozen.T136_cor_key_estimates_fragment
public import LISPowerLaw.Frozen.D195_NotDiscardedAbove
public import LISPowerLaw.Proofs.BalancedPoisson.T134Geometry
public import LISPowerLaw.Proofs.UpperExponent.Attainment
public import LISPowerLaw.Proofs.Paper.Discarding.Rounding
public import LISPowerLaw.Proofs.Paper.Discarding.Pathwise
public import LISPowerLaw.Proofs.Paper.Discarding.FragmentBound

/-! Proof of Proposition 5.1 for the event (5.2). -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Discarding

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- Adding a one-term bound to a two-term bound preserves the corresponding
sum bound. This is the final measure arithmetic for Proposition 5.1. -/
theorem add_two_real_power_bounds
    (a b : ℝ≥0∞) (u v : ℝ)
    (hx : 0 ≤ u) (hy : 0 ≤ v)
    (ha : a ≤ ENNReal.ofReal u) (hb : b ≤ ENNReal.ofReal v) :
    a + b ≤ ENNReal.ofReal (u + v) := by
  calc
    a + b ≤ ENNReal.ofReal u + ENNReal.ofReal v := add_le_add ha hb
    _ = ENNReal.ofReal (u + v) := (ENNReal.ofReal_add hx hy).symm
/-- Proposition 5.1, L1411–1416, for the event of (5.2). -/
theorem prop5_1_discarding_bound (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (η : Ω → I → Set I) (hη : ∀ ω, IsDiscardingRule (e ω) (s ω) (η ω))
    (hη_meas : MeasurableSet[(MeasurableSpace.comap
      (fun ω => ((fun t => e ω t : I → ℝ), s ω)) inferInstance).prod inferInstance]
      {q : Ω × (I × I) | q.2.2 ∈ η q.1 q.2.1}) :
    ∀ ε : Set.Ioo (0 : ℝ) 1,
      P {ω | NotDiscardedAbove (e ω) (s ω) (η ω) (U ω) ε} ≤
        ENNReal.ofReal (3 * (ε : ℝ) ^ lambdaUpper ⟨p, hp0, hp1⟩) := by
  intro ε
  obtain ⟨β, δ, hatt⟩ :=
    LISPowerLaw.Gates.W3.sup_delta_beta_attained ⟨p, hp0, hp1⟩
  let m : ℕ := ⌊(δ : ℝ) * Real.log (1 / (ε : ℝ))⌋₊
  let x : ℝ := (ε : ℝ) ^ (lambdaUpper ⟨p, hp0, hp1⟩)
  have hx : 0 ≤ x := Real.rpow_nonneg ε.2.1.le _
  by_cases hm : m = 0
  · have hround := balanced_survival_rounding_bound ⟨p, hp0, hp1⟩ β δ hatt
      (ε : ℝ) ε.2.1 ε.2.2
    have hfloor : ⌊(δ : ℝ) * Real.log (1 / (ε : ℝ))⌋₊ = 0 := by
      simpa [m] using hm
    have htwox : 1 ≤ 2 * x := by
      calc
        1 = (expNeg β : ℝ) ^ 0 := by simp
        _ = (expNeg β : ℝ) ^ ⌊(δ : ℝ) * Real.log (1 / (ε : ℝ))⌋₊ := by
          rw [hfloor]
        _ ≤ 2 * (ε : ℝ) ^ lambdaUpper ⟨p, hp0, hp1⟩ := hround
        _ = 2 * x := by rfl
    have htarget : (1 : ℝ) ≤ 3 * x := by nlinarith
    have hprob : P {ω | NotDiscardedAbove (e ω) (s ω) (η ω) (U ω) ε} ≤ 1 := by
      calc
        _ ≤ P Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    exact hprob.trans (by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal htarget)
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hsurv := LISPowerLaw.Gates.W3.cor_key_estimates_survival p hp0 hp1
      P e s U he_meas he hs hes hU hU_ind η hη hη_meas β δ hatt
      (ε : ℝ) ε.2.1 ε.2.2
    have hfrag := balanced_fragment_probability_le_one_power p hp0 hp1
      P e s U he_meas he hs hes hU hU_ind β δ hatt
      (ε : ℝ) ε.2.1 ε.2.2 (by simpa [m] using hmpos)
    have hdecomp := notDiscardedAbove_probability_le_survival_add_smallCell
      P e s U η (expNeg β) m ε
    have hadd :
        P {ω | NotDiscardedUpTo (e ω) (s ω) (η ω) (expNeg β) (U ω) m} +
            P {ω | (volume (balancedCell (e ω) (s ω) (expNeg β) (U ω) m)).toReal <
              (ε : ℝ)} ≤ ENNReal.ofReal (3 * x) := by
      calc
        _ ≤ ENNReal.ofReal (2 * x + x) :=
          add_two_real_power_bounds _ _ _ _ (by positivity) hx
            (by simpa [x, m, one_div, Real.log_inv, mul_neg] using hsurv)
            (by simpa [x, m, one_div, Real.log_inv, mul_neg] using hfrag)
        _ = ENNReal.ofReal (3 * x) := by congr 1; ring
    have hbound := hdecomp.trans hadd
    simpa [m, x] using hbound

end LISPowerLaw.Proofs.Paper.Discarding

end
