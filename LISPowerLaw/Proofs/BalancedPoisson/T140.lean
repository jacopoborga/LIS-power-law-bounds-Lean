module

public import Mathlib
public import LISPowerLaw.Frozen.T130_lambdaUpper_lt_one
public import LISPowerLaw.Frozen.D107_balancedCell
public import LISPowerLaw.Proofs.CellMeasurability.BalancedCell
public import LISPowerLaw.Proofs.GateStatements.W3

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

universe u

private theorem measurable_volume_balancedCell (r : Set.Ioo (1 / 2 : ℝ) 1)
    (m : ℕ) :
    Measurable (fun z : C(I, ℝ) × (ℕ → Sign) × I =>
      volume (balancedCell z.1 z.2.1 r z.2.2 m)) := by
  let A : Set (C(I, ℝ) × ((ℕ → Sign) × (I × I))) :=
    {z | z.2.2.2 ∈ balancedCell z.1 z.2.1 r z.2.2.1 m}
  have hA : MeasurableSet A := by
    simpa [A] using
      LISPowerLaw.Proofs.CellMeasurability.measurableSet_mem_balancedCell r m
  let Q : (C(I, ℝ) × (ℕ → Sign) × I) × I →
      C(I, ℝ) × ((ℕ → Sign) × (I × I)) :=
    fun z => (z.1.1, (z.1.2.1, (z.1.2.2, z.2)))
  have hQ : Measurable Q := by fun_prop
  exact measurable_measure_prodMk_left (hA.preimage hQ)

theorem step2_short_intervals_of_gates (p : I) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw (fun ω i => U i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
      (fun ω i => U i ω) P)
    (β₀ : Set.Ioo (0 : ℝ) (Real.log 2)) (δ : Set.Ioi (0 : ℝ))
    (hatt : lambdaUpper ⟨p, hp0, hp1⟩ = min ((β₀ : ℝ) * δ)
      (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ +
        kappaStar ⟨p, hp0, hp1⟩ γ (expNeg β₀)))
    (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (h136 : GateStatements.cor_key_estimates_fragment.{u}) :
    Tendsto (fun n : ℕ => P {ω | (n : ℝ) ^
        (1 - lambdaUpper ⟨p, hp0, hp1⟩ + ζ) <
      ((Set.ncard {j : Fin n | (volume (balancedCell (e ω) (s ω) (expNeg β₀)
        (U j ω) ⌊(δ : ℝ) * Real.log
          (1 / (n : ℝ) ^ (-1 + ζ))⌋₊)).toReal < (n : ℝ) ^ (-1 + ζ)} : ℕ) : ℝ)})
      atTop (𝓝 0) := by
  let lam : ℝ := lambdaUpper ⟨p, hp0, hp1⟩
  let c : ℝ := ζ * (1 - lam)
  have hc : 0 < c := mul_pos hζ0 (sub_pos.mpr
    (LISPowerLaw.Gates.W3.lambdaUpper_lt_one ⟨p, hp0, hp1⟩))
  have hbound : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (n : ℝ) ^ (-c)))
      atTop (𝓝 0) := by
    have hpow := (_root_.tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
    have hreal : Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ (-c)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hpow
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    rw [show (fun n : ℕ => ENNReal.ofReal (2 * (n : ℝ) ^ (-c))) =
      ENNReal.ofReal ∘ (fun n : ℕ => 2 * (n : ℝ) ^ (-c)) by rfl]
    simpa using h
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hbound η hη,
    eventually_ge_atTop (2 : ℕ)] with n hsmall hn
  have hnreal : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  let ε : ℝ := (n : ℝ) ^ (-1 + ζ)
  let m : ℕ := ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊
  have hε0 : 0 < ε := Real.rpow_pos_of_pos (by linarith) _
  have hε1 : ε < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg hnreal
    linarith
  have hUi (i : Fin n) : HasLaw (fun ω => U i ω) (volume : Measure I) P := by
    have heval : HasLaw (fun x : ℕ → I => x (i : ℕ)) (volume : Measure I)
        (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) := by
      exact ⟨(measurable_pi_apply (i : ℕ)).aemeasurable,
        Measure.infinitePi_map_eval (fun _ : ℕ => (volume : Measure I)) i⟩
    simpa [Function.comp_def] using heval.comp hU
  have hUiInd (i : Fin n) :
      IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
        (fun ω => U i ω) P := by
    have h := hU_ind.comp
      (show Measurable (fun x : (I → ℝ) × (ℕ → Sign) => x) from measurable_id)
      (measurable_pi_apply (i : ℕ))
    simpa [Function.comp_def] using h
  let E (i : Fin n) : Set Ω := {ω | (volume (balancedCell (e ω) (s ω)
      (expNeg β₀) (U i ω) m)).toReal < ε}
  have hEi (i : Fin n) : NullMeasurableSet (E i) P := by
    have hinput : AEMeasurable (fun ω => (e ω, s ω, U i ω)) P :=
      (ContinuousMap.measurable_iff_eval.mpr he_meas).aemeasurable.prodMk
        (hs.aemeasurable.prodMk (hU.aemeasurable.eval i))
    let V : C(I, ℝ) × (ℕ → Sign) × I → ℝ := fun z =>
      (volume (balancedCell z.1 z.2.1 (expNeg β₀) z.2.2 m)).toReal
    have hV : Measurable V :=
      ENNReal.measurable_toReal.comp (measurable_volume_balancedCell (expNeg β₀) m)
    have hvol : AEMeasurable (fun ω => V (e ω, s ω, U i ω)) P :=
      hV.aemeasurable.comp_aemeasurable hinput
    exact hvol.nullMeasurableSet_preimage measurableSet_Iio
  have hboundEvent (i : Fin n) : P (E i) ≤ ENNReal.ofReal (2 * ε ^ lam) := by
    simpa [E, m, lam] using h136 p hp0 hp1 P e s (fun ω => U i ω)
      he_meas he hs hes (hUi i) (hUiInd i) β₀ δ hatt ε hε0 hε1
  let X : Ω → ℝ≥0∞ := fun ω =>
    ∑ i : Fin n, (E i).indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω
  have hX : AEMeasurable X P := by
    apply Finset.aemeasurable_fun_sum Finset.univ
    intro i hi
    exact (aemeasurable_const.indicator₀ (hEi i))
  have hXint : ∫⁻ ω, X ω ∂P ≤ (n : ℝ≥0∞) * ENNReal.ofReal (2 * ε ^ lam) := by
    rw [show X = fun ω => ∑ i ∈ Finset.univ,
      (E i).indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω by
        funext ω
        simp [X]]
    rw [lintegral_finsetSum' Finset.univ
      (f := fun i ω => (E i).indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω)
      (by intro i hi; exact (aemeasurable_const.indicator₀ (hEi i)))]
    calc
      _ ≤ ∑ i ∈ Finset.univ, ENNReal.ofReal (2 * ε ^ lam) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [lintegral_indicator_const₀ (hEi i) 1]
        simpa using hboundEvent i
      _ = (n : ℝ≥0∞) * ENNReal.ofReal (2 * ε ^ lam) := by simp
  have hcount (ω : Ω) : X ω = (Set.ncard {i : Fin n | ω ∈ E i} : ℝ≥0∞) := by
    classical
    have hf : ({i : Fin n | ω ∈ E i}).Finite := Set.toFinite _
    rw [Set.ncard_eq_toFinset_card _ hf]
    change (∑ i : Fin n, if ω ∈ E i then (1 : ℝ≥0∞) else 0) =
      (↑hf.toFinset.card : ℝ≥0∞)
    have hfilter : hf.toFinset = Finset.univ.filter (fun i : Fin n => ω ∈ E i) := by
      rw [hf.toFinset_ofPred]
    rw [Finset.sum_boole (fun i : Fin n => ω ∈ E i) Finset.univ]
    change (↑(Finset.univ.filter (fun i : Fin n => ω ∈ E i)).card : ℝ≥0∞) =
      (↑hf.toFinset.card : ℝ≥0∞)
    exact congrArg (fun t : Finset (Fin n) => (t.card : ℝ≥0∞)) hfilter.symm
  let a : ℝ := (n : ℝ) ^ (1 - lam + ζ)
  have ha : 0 < a := Real.rpow_pos_of_pos (by linarith) _
  let A : ℝ≥0∞ := ENNReal.ofReal a
  have hA0 : A ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hA_top : A ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : {ω | a < ((Set.ncard {i : Fin n | ω ∈ E i} : ℕ) : ℝ)} ⊆
      {ω | A ≤ X ω} := by
    intro ω hω
    have hx := hcount ω
    change A ≤ X ω
    rw [hx]
    apply le_of_lt
    apply (ENNReal.ofReal_lt_iff_lt_toReal ha.le (by simp)).2
    simpa using hω
  have hmark := meas_ge_le_lintegral_div hX hA0 hA_top
  have hprob : P {ω | a < ((Set.ncard {i : Fin n | ω ∈ E i} : ℕ) : ℝ)} ≤
      (∫⁻ ω, X ω ∂P) / A := (measure_mono hsub).trans hmark
  have hratio :
      ((n : ℝ≥0∞) * ENNReal.ofReal (2 * ε ^ lam)) / A ≤
        ENNReal.ofReal (2 * (n : ℝ) ^ (-c)) := by
    rw [show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) by simp,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (n : ℝ)),
      show A = ENNReal.ofReal a by rfl,
      ← ENNReal.ofReal_div_of_pos ha]
    apply ENNReal.ofReal_le_ofReal
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hεpow : ε ^ lam = (n : ℝ) ^ ((-1 + ζ) * lam) := by
      dsimp [ε]
      rw [← Real.rpow_mul hnpos.le]
    have hexp : 1 + (-1 + ζ) * lam - (1 - lam + ζ) = -c := by
      dsimp [c, lam]
      ring
    rw [hεpow]
    have hprod : (n : ℝ) * (n : ℝ) ^ ((-1 + ζ) * lam) =
        (n : ℝ) ^ (1 + ((-1 + ζ) * lam)) := by
      calc
        _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((-1 + ζ) * lam) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        _ = _ := (Real.rpow_add hnpos 1 ((-1 + ζ) * lam)).symm
    have hquot : (n : ℝ) ^ (1 + ((-1 + ζ) * lam)) /
        (n : ℝ) ^ (1 - lam + ζ) =
        (n : ℝ) ^ (1 + ((-1 + ζ) * lam) - (1 - lam + ζ)) := by
      rw [← Real.rpow_sub hnpos]
    have hpow : (n : ℝ) * (n : ℝ) ^ ((-1 + ζ) * lam) /
        (n : ℝ) ^ (1 - lam + ζ) = (n : ℝ) ^ (-c) := by
      calc
        _ = (n : ℝ) ^ (1 + ((-1 + ζ) * lam)) /
            (n : ℝ) ^ (1 - lam + ζ) := by rw [hprod]
        _ = _ := by
          rw [hquot, show 1 + ((-1 + ζ) * lam) - (1 - lam + ζ) = -c by
            simpa [one_mul] using hexp]
    have hmain :
        (n : ℝ) * (2 * (n : ℝ) ^ ((-1 + ζ) * lam)) /
          (n : ℝ) ^ (1 - lam + ζ) =
        2 * (n : ℝ) ^ (-c) := by
      calc
        _ = 2 * ((n : ℝ) * (n : ℝ) ^ ((-1 + ζ) * lam) /
            (n : ℝ) ^ (1 - lam + ζ)) := by ring
        _ = _ := congrArg (fun x : ℝ => 2 * x) hpow
    exact hmain.le
  have hcalc : P {ω | a < ((Set.ncard {i : Fin n | ω ∈ E i} : ℕ) : ℝ)} ≤ η := calc
    P {ω | a < ((Set.ncard {i : Fin n | ω ∈ E i} : ℕ) : ℝ)} ≤
        (∫⁻ ω, X ω ∂P) / A := hprob
    _ ≤ ((n : ℝ≥0∞) * ENNReal.ofReal (2 * ε ^ lam)) / A :=
      ENNReal.div_le_div_right hXint A
    _ ≤ ENNReal.ofReal (2 * (n : ℝ) ^ (-c)) := hratio
    _ ≤ η := hsmall
  simpa [E, m, ε, a, lam] using hcalc

end LISPowerLaw.Proofs.BalancedPoisson

end
