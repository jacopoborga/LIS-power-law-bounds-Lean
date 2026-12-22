module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Proofs.GateStatements.W2
public import LISPowerLaw.Proofs.KillingEstimates.PaleyZygmund

/-!
The T160 assembly uses the conditional first- and second-moment gates. At each large `n`, form the
count random variable, apply Paley–Zygmund at `θ = 1/2`, compare its mean and second moment to the
gate bounds, and transfer the resulting survival lower bound to the complement of the failure
event.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.KillingEstimates

universe u

theorem lwbound_paley_zygmund_of_gates (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hV : HasLaw (fun ω i => V i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hVind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => V i ω) P)
    (h157 : GateStatements.lwbound_first_moment_count.{u})
    (h159 : GateStatements.lwbound_second_moment_count.{u}) :
    ∃ c q : ℝ, 0 < c ∧ 0 < q ∧ ∃ N : ℕ, ∀ (n : ℕ) (hn : 0 < n), N ≤ n →
      P {ω | (((Finset.univ : Finset (Fin n)).filter fun i : Fin n =>
          (taggedHittingTime (e ω) (V i ω) ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr hn)⟩ :
            EReal) < taggedKillingHeight (e ω) (s ω) (V i ω)).card : ℝ) <
      c * (n : ℝ) ^ alphaStar ⟨p, hp0, hp1⟩} ≤ ENNReal.ofReal (1 - q) := by
  have hfirst := h157 p hp0 hp1 P e s V he_meas he hs hes hV hVind
  have hsecond := h159 p hp0 hp1 P e s V he_meas he hs hes hV hVind
  rcases hfirst with ⟨c₁, C₁, hc₁, hC₁, N₁, hN₁⟩
  rcases hsecond with ⟨C₂, hC₂, N₂, hN₂⟩
  refine ⟨c₁ / 2, min (c₁ ^ 2 / (4 * C₂)) 1, by positivity, ?_, max N₁ N₂, ?_⟩
  · positivity
  · intro n hn hN
    let X : Ω → ℝ := fun ω => (((Finset.univ : Finset (Fin n)).filter fun i : Fin n =>
      (taggedHittingTime (e ω) (V i ω) ⟨1 / (n : ℝ),
        one_div_pos.mpr (Nat.cast_pos.mpr hn)⟩ : EReal) <
        taggedKillingHeight (e ω) (s ω) (V i ω)).card : ℝ)
    have hN₁' : N₁ ≤ n := le_trans (Nat.le_max_left _ _) hN
    have hN₂' : N₂ ≤ n := le_trans (Nat.le_max_right _ _) hN
    obtain ⟨hXint, hXlower, _⟩ := hN₁ n hn hN₁'
    obtain ⟨hX2int, hX2upper⟩ := hN₂ n hn hN₂'
    have hX0 : ∀ ω, 0 ≤ X ω := by
      intro ω
      exact Nat.cast_nonneg _
    have hpz := paley_zygmund X hX0 hXint hX2int (1 / 2) (by norm_num) (by norm_num)
    let a : ℝ := alphaStar ⟨p, hp0, hp1⟩
    let x : ℝ := (n : ℝ) ^ a
    have hx : 0 < x := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
    have hmean : c₁ * x < ∫ ω, X ω ∂P := by
      simpa [X, a, x] using hXlower
    have hexp : (n : ℝ) ^ (2 * a) = x ^ 2 := by
      dsimp [x]
      calc
        (n : ℝ) ^ (2 * a) = (n : ℝ) ^ (a * 2) := by congr 1; ring
        _ = ((n : ℝ) ^ a) ^ (2 : ℝ) := Real.rpow_mul (Nat.cast_nonneg n) a 2
        _ = ((n : ℝ) ^ a) ^ (2 : ℕ) := by norm_num [Real.rpow_natCast]
    have hmoment : ∫ ω, X ω ^ 2 ∂P ≤ C₂ * x ^ 2 := by
      simpa [X, a, hexp] using hX2upper
    have hmeanpos : 0 < ∫ ω, X ω ∂P := lt_trans (mul_pos hc₁ hx) hmean
    have hmeanSq : c₁ ^ 2 * x ^ 2 < (∫ ω, X ω ∂P) ^ 2 := by
      nlinarith [hmean, mul_pos hc₁ hx]
    let G : Set Ω := {ω | (1 / 2 : ℝ) * ∫ ω', X ω' ∂P < X ω}
    have hpz' : (1 / 2 : ℝ) ^ 2 * (∫ ω, X ω ∂P) ^ 2 ≤
        (P G).toReal * ∫ ω, X ω ^ 2 ∂P := by
      have hpz0 : (1 / 4 : ℝ) * (∫ ω, X ω ∂P) ^ 2 ≤
          (P G).toReal * ∫ ω, X ω ^ 2 ∂P := by
        have hpz1 := hpz
        norm_num at hpz1
        simpa [G, X] using hpz1
      norm_num at hpz0 ⊢
      exact hpz0
    have hGprob : c₁ ^ 2 / (4 * C₂) ≤ (P G).toReal := by
      by_contra hlt
      have hlt' : (P G).toReal < c₁ ^ 2 / (4 * C₂) := lt_of_not_ge hlt
      have hMG : 0 ≤ (P G).toReal := ENNReal.toReal_nonneg
      have hM2 : 0 ≤ ∫ ω, X ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg (X ω)
      have hprod : (P G).toReal * ∫ ω, X ω ^ 2 ∂P <
          c₁ ^ 2 * x ^ 2 / 4 := by
        calc
          (P G).toReal * ∫ ω, X ω ^ 2 ∂P ≤ (P G).toReal * (C₂ * x ^ 2) :=
            mul_le_mul_of_nonneg_left hmoment hMG
          _ < (c₁ ^ 2 / (4 * C₂)) * (C₂ * x ^ 2) :=
            (mul_lt_mul_of_pos_right hlt' (mul_pos hC₂ (sq_pos_of_pos hx)))
          _ = c₁ ^ 2 * x ^ 2 / 4 := by field_simp
      have hpz'' : c₁ ^ 2 * x ^ 2 / 4 <
          (1 / 2 : ℝ) ^ 2 * (∫ ω, X ω ∂P) ^ 2 := by nlinarith [hmeanSq]
      linarith [hpz', hpz'']
    have hqG : min (c₁ ^ 2 / (4 * C₂)) 1 ≤ (P G).toReal :=
      le_trans (min_le_left _ _) hGprob
    have hGcompl : P Gᶜ ≤ ENNReal.ofReal (1 - min (c₁ ^ 2 / (4 * C₂)) 1) := by
      have hq0 : 0 ≤ min (c₁ ^ 2 / (4 * C₂)) 1 := by positivity
      have hGmeas : NullMeasurableSet G P := by
        exact nullMeasurableSet_lt aemeasurable_const hXint.aestronglyMeasurable.aemeasurable
      have hGt : ENNReal.ofReal (min (c₁ ^ 2 / (4 * C₂)) 1) ≤ P G := by
        exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P G)).2 hqG
      rw [measure_compl₀ hGmeas (measure_ne_top P G), measure_univ]
      have : 1 - P G ≤ 1 - ENNReal.ofReal (min (c₁ ^ 2 / (4 * C₂)) 1) :=
        tsub_le_tsub_left hGt 1
      calc
        1 - P G ≤ 1 - ENNReal.ofReal (min (c₁ ^ 2 / (4 * C₂)) 1) := this
        _ = ENNReal.ofReal (1 - min (c₁ ^ 2 / (4 * C₂)) 1) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq0]
    have hsubset : {ω | X ω < c₁ / 2 * x} ⊆ Gᶜ := by
      intro ω hω hGω
      change X ω < c₁ / 2 * x at hω
      change (1 / 2 : ℝ) * ∫ ω', X ω' ∂P < X ω at hGω
      nlinarith [hmean]
    calc
      P {ω | X ω < c₁ / 2 * x} ≤ P Gᶜ := measure_mono hsubset
      _ ≤ ENNReal.ofReal (1 - min (c₁ ^ 2 / (4 * C₂)) 1) := hGcompl

end LISPowerLaw.Proofs.KillingEstimates

end
