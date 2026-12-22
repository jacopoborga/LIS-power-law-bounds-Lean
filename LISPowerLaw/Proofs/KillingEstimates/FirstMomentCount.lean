module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Proofs.GateStatements.W2
public import LISPowerLaw.Proofs.GateLemmas.InfrastructureW2

/-!
T157 reduces the expected finite survival count to the common survival probability of one sample.
The conditional T156 mirror supplies a measurable representation of the event, while T151 supplies
the common joint law of the excursion, signs, and each sampled point. T153 then bounds that common
probability at `ε = 1/n`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.KillingEstimates

universe u

open Classical in
private theorem integrable_count_and_integral {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (E : Fin n → Set Ω) (hE : ∀ i, NullMeasurableSet (E i) P) :
    Integrable (fun ω => (((Finset.univ : Finset (Fin n)).filter fun i => ω ∈ E i).card : ℝ)) P ∧
      ∫ ω, (((Finset.univ : Finset (Fin n)).filter fun i => ω ∈ E i).card : ℝ) ∂P =
        ∑ i : Fin n, (P (E i)).toReal := by
  classical
  let f : Fin n → Ω → ℝ := fun i => (E i).indicator fun _ => 1
  have hf : ∀ i, Integrable (f i) P := by
    intro i
    exact (integrable_indicator_iff₀ (hE i)).2 (integrable_const 1).integrableOn
  have hcount : (fun ω => (((Finset.univ : Finset (Fin n)).filter fun i => ω ∈ E i).card : ℝ)) =
      fun ω => ∑ i : Fin n, f i ω := by
    funext ω
    simp only [f, Finset.card_eq_sum_ones, Nat.cast_sum,
      Finset.sum_filter, Set.indicator]
    norm_num
  constructor
  · rw [hcount]
    exact integrable_finsetSum _ (fun i hi => hf i)
  · rw [hcount, integral_finsetSum _ (fun i hi => hf i)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_indicator₀ (hE i), setIntegral_const]
    simp [measureReal_def]

theorem lwbound_first_moment_count_of_gates (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hV : HasLaw (fun ω i => V i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hVind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
      (fun ω i => V i ω) P)
    (h153 : GateStatements.prop_estimate_killing.{u})
    (h156 : GateStatements.survival_measurableSet) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ (n : ℕ) (hn : 0 < n), N ≤ n →
      Integrable (fun ω => (((Finset.univ : Finset (Fin n)).filter fun i : Fin n =>
          (taggedHittingTime (e ω) (V i ω) ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr hn)⟩ :
            EReal) < taggedKillingHeight (e ω) (s ω) (V i ω)).card : ℝ)) P ∧
      c * (n : ℝ) ^ alphaStar ⟨p, hp0, hp1⟩ <
        ∫ ω, (((Finset.univ : Finset (Fin n)).filter fun i : Fin n =>
          (taggedHittingTime (e ω) (V i ω) ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr hn)⟩ :
            EReal) < taggedKillingHeight (e ω) (s ω) (V i ω)).card : ℝ) ∂P ∧
      ∫ ω, (((Finset.univ : Finset (Fin n)).filter fun i : Fin n =>
          (taggedHittingTime (e ω) (V i ω) ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr hn)⟩ :
            EReal) < taggedKillingHeight (e ω) (s ω) (V i ω)).card : ℝ) ∂P <
        C * (n : ℝ) ^ alphaStar ⟨p, hp0, hp1⟩ := by
  classical
  let state : Ω → (I → ℝ) × (ℕ → Sign) := fun ω => ((fun t => e ω t), s ω)
  have hstate : AEMeasurable state P :=
    (Measurable.of_eval he_meas).aemeasurable.prodMk hs.aemeasurable
  obtain ⟨hMarg, _⟩ := GateLemmas.sample_marginals P e s V hV hVind
  obtain ⟨hU0, hInd0⟩ := hMarg 0
  have hbase := h153 P p hp0 hp1 e s (V 0) he_meas he hs hes hU0 hInd0
  obtain ⟨c₀, hc₀, hlower⟩ := hbase.2
  refine ⟨c₀ / 2, 2, by positivity, by norm_num, 1, ?_⟩
  intro n hn hN
  let ε : Set.Ioi (0 : ℝ) := ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr hn)⟩
  have hεle : (ε : ℝ) ≤ 1 := by
    dsimp [ε]
    simpa using one_div_le_one_div_of_le (a := (1 : ℝ)) (b := (n : ℝ)) one_pos (by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hn)))
  obtain ⟨A, hA, hTrace⟩ := h156 ε
  let assoc : ((I → ℝ) × (ℕ → Sign)) × I → (I → ℝ) × (ℕ → Sign) × I :=
    fun z => (z.1.1, z.1.2, z.2)
  have hassoc : Measurable assoc := by fun_prop
  let B : Set (((I → ℝ) × (ℕ → Sign)) × I) := {z | assoc z ∈ A}
  have hB : MeasurableSet B := hA.preimage hassoc
  let E : Fin n → Set Ω := fun i => {ω |
    ((taggedHittingTime (e ω) (V (i : ℕ) ω) ε : EReal) <
      taggedKillingHeight (e ω) (s ω) (V (i : ℕ) ω))}
  have hjoint : ∀ i : Fin n,
      HasLaw (fun ω => (state ω, V (i : ℕ) ω)) ((P.map state).prod (volume : Measure I)) P := by
    intro i
    obtain ⟨hUi, hIndi⟩ := hMarg (i : ℕ)
    exact hIndi.symm.hasLaw_prod (hasLaw_map hstate) hUi
  have hEiSet : ∀ i : Fin n,
      E i = {ω | (state ω, V (i : ℕ) ω) ∈ B} := by
    intro i
    ext ω
    change ((taggedHittingTime (e ω) (V (i : ℕ) ω) ε : EReal) <
      taggedKillingHeight (e ω) (s ω) (V (i : ℕ) ω)) ↔
        assoc (state ω, V (i : ℕ) ω) ∈ A
    exact (hTrace (e ω) (s ω) (V (i : ℕ) ω)).symm
  have hEvent : ∀ i : Fin n, P (E i) = ((P.map state).prod (volume : Measure I)) B := by
    intro i
    calc
      P (E i) = P {ω | (state ω, V (i : ℕ) ω) ∈ B} := congrArg P (hEiSet i)
      _ = ((P.map state).prod (volume : Measure I)) B := by
        simpa [B, assoc] using (hjoint i).measure_eq hB
  have hE : ∀ i : Fin n, NullMeasurableSet (E i) P := by
    intro i
    rw [hEiSet i]
    exact (hjoint i).aemeasurable.nullMeasurableSet_preimage hB
  have hcount := integrable_count_and_integral P n E hE
  let X : Ω → ℝ := fun ω =>
    (((Finset.univ : Finset (Fin n)).filter fun i : Fin n =>
      (taggedHittingTime (e ω) (V i ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (V i ω)).card : ℝ)
  have hXint : Integrable X P := by
    simpa [X, E] using hcount.1
  have hXintegral : ∫ ω, X ω ∂P = ∑ i : Fin n, (P (E i)).toReal := by
    simpa [X, E] using hcount.2
  let i₀ : Fin n := ⟨0, hn⟩
  have hprobEq : ∀ i : Fin n, P (E i) = P (E i₀) := by
    intro i
    calc
      P (E i) = ((P.map state).prod (volume : Measure I)) B := hEvent i
      _ = P (E i₀) := (hEvent i₀).symm
  let ell : ℝ := lambdaLower ⟨p, hp0, hp1⟩
  have hlow : ENNReal.ofReal (c₀ * (ε : ℝ) ^ ell) ≤ P (E i₀) := by
    simpa [E, i₀, ell] using hlower ε hεle
  have hupp : P (E i₀) ≤ ENNReal.ofReal ((ε : ℝ) ^ ell) := by
    have hU := hbase.1 ε
    simpa [E, i₀, ell] using hU
  have hlowReal : c₀ * (ε : ℝ) ^ ell ≤ (P (E i₀)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P (E i₀))).1 hlow
  have huppReal : (P (E i₀)).toReal ≤ (ε : ℝ) ^ ell := by
    calc
      (P (E i₀)).toReal ≤ (ENNReal.ofReal ((ε : ℝ) ^ ell)).toReal :=
        ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hupp
      _ = (ε : ℝ) ^ ell := ENNReal.toReal_ofReal (by positivity)
  have hmeanlower : (n : ℝ) * (c₀ * (ε : ℝ) ^ ell) ≤ ∫ ω, X ω ∂P := by
    rw [hXintegral]
    calc
      (n : ℝ) * (c₀ * (ε : ℝ) ^ ell) =
          ∑ _i : Fin n, (c₀ * (ε : ℝ) ^ ell) := by simp
      _ ≤ ∑ i : Fin n, (P (E i)).toReal := by
        apply Finset.sum_le_sum
        intro i hi
        rw [hprobEq i]
        exact hlowReal
  have hmeanupper : ∫ ω, X ω ∂P ≤ (n : ℝ) * (ε : ℝ) ^ ell := by
    rw [hXintegral]
    calc
      ∑ i : Fin n, (P (E i)).toReal ≤ ∑ _i : Fin n, (ε : ℝ) ^ ell := by
        apply Finset.sum_le_sum
        intro i hi
        rw [hprobEq i]
        exact huppReal
      _ = (n : ℝ) * (ε : ℝ) ^ ell := by simp
  have hpow : (n : ℝ) * (ε : ℝ) ^ ell = (n : ℝ) ^ (1 - ell) := by
    change (n : ℝ) * (1 / (n : ℝ)) ^ ell = (n : ℝ) ^ (1 - ell)
    rw [Real.rpow_sub (Nat.cast_pos.mpr hn)]
    rw [Real.div_rpow (by norm_num) (Nat.cast_nonneg n)]
    simp [Real.rpow_one, div_eq_mul_inv]
  have halpha : alphaStar ⟨p, hp0, hp1⟩ = 1 - ell := by
    rfl
  have hnalpha : 0 < (n : ℝ) ^ alphaStar ⟨p, hp0, hp1⟩ := by
    rw [halpha]
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hbasepow : (n : ℝ) * (ε : ℝ) ^ ell =
      (n : ℝ) ^ alphaStar ⟨p, hp0, hp1⟩ := by
    rw [hpow, halpha]
  have hmeanlower' : (n : ℝ) ^ alphaStar ⟨p, hp0, hp1⟩ * c₀ ≤ ∫ ω, X ω ∂P := by
    calc
      (n : ℝ) ^ alphaStar ⟨p, hp0, hp1⟩ * c₀ =
          (n : ℝ) * (c₀ * (ε : ℝ) ^ ell) := by rw [← hbasepow]; ring
      _ ≤ ∫ ω, X ω ∂P := hmeanlower
  have hmeanupper' : ∫ ω, X ω ∂P ≤ (n : ℝ) ^ alphaStar ⟨p, hp0, hp1⟩ := by
    rw [← hbasepow]
    exact hmeanupper
  have hlowerStrict : c₀ / 2 * (n : ℝ) ^ alphaStar ⟨p, hp0, hp1⟩ < ∫ ω, X ω ∂P := by
    nlinarith [hmeanlower']
  have hupperStrict : ∫ ω, X ω ∂P < 2 * (n : ℝ) ^ alphaStar ⟨p, hp0, hp1⟩ := by
    nlinarith [hmeanupper', hnalpha]
  exact ⟨hXint, hlowerStrict, hupperStrict⟩

end LISPowerLaw.Proofs.KillingEstimates

end
