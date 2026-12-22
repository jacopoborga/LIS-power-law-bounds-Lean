module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Proofs.GateStatements.W2
public import LISPowerLaw.Proofs.GateLemmas.InfrastructureW2

/-! T158 transfers the two-coordinate estimate at `(V 0, V 1)` to every distinct sampled pair. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.KillingEstimates

universe u

theorem lwbound_second_moment_pair_of_gates (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hV : HasLaw (fun ω i => V i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hVind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => V i ω) P)
    (h155 : GateStatements.prop_two_point_function_estimates.{u})
    (h156 : GateStatements.survival_measurableSet) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (n : ℕ) (hn : 0 < n), N ≤ n → ∀ i j : Fin n, i ≠ j →
      P {ω |
        ((taggedHittingTime (e ω) (V i ω) ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr hn)⟩ :
          EReal) < taggedKillingHeight (e ω) (s ω) (V i ω)) ∧
        ((taggedHittingTime (e ω) (V j ω) ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr hn)⟩ :
          EReal) < taggedKillingHeight (e ω) (s ω) (V j ω))} ≤
        ENNReal.ofReal (c * (n : ℝ) ^ (2 * alphaStar ⟨p, hp0, hp1⟩ - 2)) := by
  classical
  obtain ⟨hMarg, hPairMarg⟩ := GateLemmas.sample_marginals P e s V hV hVind
  let state : Ω → (I → ℝ) × (ℕ → Sign) := fun ω => ((fun t => e ω t), s ω)
  have hstate : AEMeasurable state P :=
    (Measurable.of_eval he_meas).aemeasurable.prodMk hs.aemeasurable
  obtain ⟨hU0, hInd0⟩ := hMarg 0
  obtain ⟨hU1, hInd1⟩ := hMarg 1
  obtain ⟨hInd01, hIndState01⟩ := hPairMarg 0 1 (by norm_num)
  have hbase := h155 P p hp0 hp1 e s (V 0) (V 1) he_meas he hs hes hU0 hU1 hInd01 hIndState01
  obtain ⟨C, hC, hbaseBound⟩ := hbase
  refine ⟨C, hC, max 2 2, ?_⟩
  intro n hn hN i j hij
  have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ max 2 2) hN
  let ε : Set.Ioi (0 : ℝ) := ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr hn)⟩
  obtain ⟨A, hA, hTrace⟩ := h156 ε
  let assoc : ((I → ℝ) × (ℕ → Sign)) × I → (I → ℝ) × (ℕ → Sign) × I :=
    fun z => (z.1.1, z.1.2, z.2)
  have hassoc : Measurable assoc := by fun_prop
  let B1 : Set (((I → ℝ) × (ℕ → Sign)) × (I × I)) :=
    {z | assoc (z.1, z.2.1) ∈ A}
  let B2 : Set (((I → ℝ) × (ℕ → Sign)) × (I × I)) :=
    {z | assoc (z.1, z.2.2) ∈ A}
  have hB1 : MeasurableSet B1 := by
    apply hA.preimage
    exact hassoc.comp (by fun_prop)
  have hB2 : MeasurableSet B2 := by
    apply hA.preimage
    exact hassoc.comp (by fun_prop)
  let B := B1 ∩ B2
  have hB : MeasurableSet B := hB1.inter hB2
  let E : Fin n → Set Ω := fun i => {ω |
    ((taggedHittingTime (e ω) (V i ω) ε : EReal) <
      taggedKillingHeight (e ω) (s ω) (V i ω))}
  have hEpair : ∀ i j : Fin n,
      E i ∩ E j = {ω | (state ω, (V i ω, V j ω)) ∈ B} := by
    intro i j
    ext ω
    change (((taggedHittingTime (e ω) (V i ω) ε : EReal) < taggedKillingHeight (e ω) (s ω) (V i ω)) ∧
      ((taggedHittingTime (e ω) (V j ω) ε : EReal) < taggedKillingHeight (e ω) (s ω) (V j ω))) ↔
        assoc (state ω, V i ω) ∈ A ∧ assoc (state ω, V j ω) ∈ A
    exact (hTrace (e ω) (s ω) (V i ω)).symm.and (hTrace (e ω) (s ω) (V j ω)).symm
  have hJoint : ∀ i j : Fin n, i ≠ j →
      HasLaw (fun ω => (state ω, (V i ω, V j ω)))
        ((P.map state).prod ((volume : Measure I).prod (volume : Measure I))) P := by
    intro i j hij
    have hij' : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    obtain ⟨hUi, _⟩ := hMarg (i : ℕ)
    obtain ⟨hUj, _⟩ := hMarg (j : ℕ)
    obtain ⟨hIndPair, hIndState⟩ := hPairMarg (i : ℕ) (j : ℕ) hij'
    have hLawPair : HasLaw (fun ω => (V i ω, V j ω)) (volume.prod volume) P :=
      hIndPair.hasLaw_prod hUi hUj
    exact hIndState.symm.hasLaw_prod (hasLaw_map hstate) hLawPair
  have hEvent : ∀ i j : Fin n, i ≠ j →
      P (E i ∩ E j) = ((P.map state).prod ((volume : Measure I).prod (volume : Measure I))) B := by
    intro i j hij
    calc
      P (E i ∩ E j) = P {ω | (state ω, (V i ω, V j ω)) ∈ B} := congrArg P (hEpair i j)
      _ = ((P.map state).prod ((volume : Measure I).prod (volume : Measure I))) B :=
        (hJoint i j hij).measure_eq hB
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    intro h
    have hv := congrArg Fin.val h
    norm_num at hv
  have hbaseEvent : P (E i₀ ∩ E i₁) =
      ((P.map state).prod ((volume : Measure I).prod (volume : Measure I))) B := by
    exact hEvent i₀ i₁ hi01
  have hsame : P (E i ∩ E j) =
      P (E i₀ ∩ E i₁) := by
    calc
      P (E i ∩ E j) = ((P.map state).prod ((volume : Measure I).prod (volume : Measure I))) B := hEvent i j hij
      _ = P (E ⟨0, by omega⟩ ∩ E ⟨1, by omega⟩) := hbaseEvent.symm
  have hbound := hbaseBound ε
  have hbound' : P (E i ∩ E j) ≤
      ENNReal.ofReal (C * (ε : ℝ) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩)) := by
    rw [hsame]
    simpa [E, ε, Set.inter_def] using hbound
  have hexp : (ε : ℝ) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩) =
      (n : ℝ) ^ (2 * alphaStar ⟨p, hp0, hp1⟩ - 2) := by
    change (1 / (n : ℝ)) ^ (2 * lambdaLower ⟨p, hp0, hp1⟩) = _
    rw [Real.div_rpow (by norm_num) (Nat.cast_nonneg n)]
    rw [div_eq_mul_inv, Real.one_rpow, one_mul]
    rw [← Real.rpow_neg (Nat.cast_nonneg n)]
    rw [show -(2 * lambdaLower ⟨p, hp0, hp1⟩) =
      2 * alphaStar ⟨p, hp0, hp1⟩ - 2 by simp [alphaStar]; ring]
  rw [hexp] at hbound'
  change P (E i ∩ E j) ≤ _
  exact hbound'

end LISPowerLaw.Proofs.KillingEstimates

end
