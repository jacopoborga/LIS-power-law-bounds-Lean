module

public import LISPowerLaw.Proofs.BalancedPoisson.T141
public import LISPowerLaw.Proofs.BalancedPoisson.T143Measurability
public import LISPowerLaw.Proofs.GateStatements.W3

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

universe u

abbrev Step3PrefixData (n : ℕ) :=
  (I → ℝ) × ((ℕ → Sign) × (Fin n → I))

set_option linter.style.haveILetI false in
theorem measurable_volume_retained_union {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (K : (n : ℕ) → Ω → Set (Fin n))
    (hK_meas : ∀ (n : ℕ) (S : Set (Fin n)), MeasurableSet[MeasurableSpace.comap
      (fun ω => ((fun t => e ω t : I → ℝ), s ω, fun i : Fin n => U i ω)) inferInstance]
      {ω | K n ω = S})
    (p : I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw (fun ω i => U i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (n k : ℕ) :
    AEMeasurable (fun ω => volume (⋃ j ∈ retainedIndices (e ω) (s ω) r
      (fun i : Fin n => U i ω) (K n ω) k,
      balancedCell (e ω) (s ω) r (U j ω) k)) P := by
  classical
  obtain ⟨κ, hκ, hK_eq⟩ := step3_conditional_key_estimate_factor_K e s U K hK_meas n
  let raw : Ω → I → ℝ := fun ω t => e ω t
  have hPathFactor : ∃ g : (I → ℝ) → C(I, ℝ), Measurable g ∧
      ∀ ω, e ω = g (raw ω) := by
    let mRaw : MeasurableSpace Ω := MeasurableSpace.comap raw inferInstance
    letI : MeasurableSpace Ω := mRaw
    have hm : Measurable[mRaw] e := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro t
      exact (measurable_pi_apply t).comp (comap_measurable raw)
    obtain ⟨g, hg, hge⟩ := hm.exists_eq_measurable_comp
    exact ⟨g, hg, fun ω => congrFun hge ω⟩
  obtain ⟨g, hg, hge⟩ := hPathFactor
  let Lraw : Step3PrefixData n → ℝ≥0∞ := fun z =>
    volume (⋃ j ∈ retainedIndices (g z.1) z.2.1 r z.2.2 (κ z) k,
      balancedCell (g z.1) z.2.1 r (z.2.2 j) k)
  let A : Set (Step3PrefixData n × I) := {q | q.2 ∈ ⋃ j ∈ retainedIndices
      (g q.1.1) (q.1.2.1) r q.1.2.2 (κ q.1) k,
      balancedCell (g q.1.1) (q.1.2.1) r (q.1.2.2 j) k}
  have hG : Measurable (fun q : Step3PrefixData n × I => g q.1.1) :=
    hg.comp (measurable_fst.comp measurable_fst)
  have hS : Measurable (fun q : Step3PrefixData n × I => q.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hV : Measurable (fun q : Step3PrefixData n × I => q.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hT : Measurable (fun q : Step3PrefixData n × I => q.2) := measurable_snd
  let Q : Step3PrefixData n × I → C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I :=
    fun q => (g q.1.1, q.1.2.1, q.1.2.2, q.2)
  have hQ : Measurable Q := hG.prodMk (hS.prodMk (hV.prodMk hT))
  let A₀ : Set (Step3PrefixData n × I) := {q | ∃ j : Fin n,
    j ∈ retainedIndices (g q.1.1) (q.1.2.1) r q.1.2.2 (κ q.1) k ∧
      q.2 ∈ balancedCell (g q.1.1) (q.1.2.1) r (q.1.2.2 j) k}
  have hEqA : A = A₀ := by
    ext q
    simp only [A, A₀, Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj, hc⟩
      exact ⟨j, hj, hc⟩
    · rintro ⟨j, hj, hc⟩
      exact ⟨j, hj, hc⟩
  have hA₀ : MeasurableSet A₀ := by
    letI : Finite (Set (Fin n)) := Finite.of_injective
      (fun S : Set (Fin n) => fun i => decide (i ∈ S)) (by
        intro S T hST
        ext i
        have hmem := congrFun hST i
        simpa using hmem)
    haveI : Countable (Set (Fin n)) := inferInstance
    let A_S (S : Set (Fin n)) : Set (Step3PrefixData n × I) :=
      ⋃ j : Fin n,
        {q | NotDiscardedUpTo (g q.1.1) (q.1.2.1)
          (discardRuleOf (g q.1.1) (q.1.2.2 '' S)) r (q.1.2.2 j) k} ∩
        {q | q.2 ∈ balancedCell (g q.1.1) (q.1.2.1) r (q.1.2.2 j) k}
    have hAS (S : Set (Fin n)) : MeasurableSet (A_S S) := by
      have hMem (j : Fin n) : MeasurableSet {q : Step3PrefixData n × I |
          NotDiscardedUpTo (g q.1.1) (q.1.2.1)
            (discardRuleOf (g q.1.1) (q.1.2.2 '' S)) r (q.1.2.2 j) k} := by
        let Qj : Step3PrefixData n × I → C(I, ℝ) × (ℕ → Sign) × (Fin n → I) × I :=
          fun q => (g q.1.1, q.1.2.1, q.1.2.2, q.1.2.2 j)
        have hUj : Measurable (fun q : Step3PrefixData n × I => q.1.2.2 j) :=
          (measurable_pi_apply j).comp hV
        have hQj : Measurable Qj := hG.prodMk (hS.prodMk (hV.prodMk hUj))
        exact (LISPowerLaw.Proofs.CellMeasurability.measurableSet_notDiscardedUpTo_discardRuleOf
          r k n S).preimage hQj
      have hCell (j : Fin n) : MeasurableSet {q : Step3PrefixData n × I |
          q.2 ∈ balancedCell (g q.1.1) (q.1.2.1) r (q.1.2.2 j) k} := by
        have hUj : Measurable (fun q : Step3PrefixData n × I => q.1.2.2 j) :=
          (measurable_pi_apply j).comp hV
        exact measurableSet_mem_balancedCell_of_measurable
          (fun q : Step3PrefixData n × I => g q.1.1)
          (fun q => q.1.2.1) r (fun q => q.1.2.2 j) (fun q => q.2) k
          hG hS hUj measurable_snd
      exact MeasurableSet.iUnion fun j => (hMem j).inter (hCell j)
    have hB (S : Set (Fin n)) : MeasurableSet {q : Step3PrefixData n × I | κ q.1 = S} :=
      (measurableSet_singleton S).preimage (hκ.comp measurable_fst)
    have hdecomp : A₀ = ⋃ S : Set (Fin n),
        {q | κ q.1 = S} ∩ A_S S := by
      ext q
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, A₀, A_S]
      constructor
      · intro h
        rcases h with ⟨j, hj, hc⟩
        refine ⟨κ q.1, rfl, ⟨j, ?_, hc⟩⟩
        change NotDiscardedUpTo (g q.1.1) q.1.2.1
          (discardRuleOf (g q.1.1) (q.1.2.2 '' κ q.1)) r
          (q.1.2.2 j) k at hj
        exact hj
      · rintro ⟨S, hS, j, hND, hc⟩
        refine ⟨j, ?_, hc⟩
        change NotDiscardedUpTo (g q.1.1) q.1.2.1
          (discardRuleOf (g q.1.1) (q.1.2.2 '' κ q.1)) r
          (q.1.2.2 j) k
        rw [hS]
        exact hND
    rw [hdecomp]
    exact MeasurableSet.iUnion fun S => (hB S).inter (hAS S)
  have hA : MeasurableSet A := by rw [hEqA]; exact hA₀
  have hLraw : Measurable Lraw := by
    change Measurable (fun z : Step3PrefixData n => volume ((fun t : I => (z, t)) ⁻¹' A))
    exact measurable_measure_prodMk_left hA
  have hX : AEMeasurable (fun ω => (raw ω, (s ω, fun i : Fin n => U i ω))) P :=
    (measurable_pi_iff.mpr (fun t => he_meas t)).aemeasurable.prodMk
      (hs.aemeasurable.prodMk
        (aemeasurable_pi_iff.mpr (fun i => hU.aemeasurable.eval i)))
  have hComp : AEMeasurable (fun ω => Lraw (raw ω, (s ω, fun i : Fin n => U i ω))) P :=
    hLraw.aemeasurable.comp_aemeasurable hX
  have hEq (ω : Ω) : Lraw (raw ω, (s ω, fun i : Fin n => U i ω)) =
      volume (⋃ j ∈ retainedIndices (e ω) (s ω) r
        (fun i : Fin n => U i ω) (K n ω) k, balancedCell (e ω) (s ω) r (U j ω) k) := by
    rw [hK_eq ω]
    have heq : g (raw ω) = e ω := hge ω |>.symm
    simp [Lraw, heq, raw]
  exact hComp.congr (Filter.Eventually.of_forall hEq)

theorem step3_total_length_of_gates (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw (fun ω i => U i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
      (fun ω i => U i ω) P)
    (K : (n : ℕ) → Ω → Set (Fin n))
    (hK_meas : ∀ (n : ℕ) (S : Set (Fin n)), MeasurableSet[MeasurableSpace.comap
      (fun ω => ((fun t => e ω t : I → ℝ), s ω, fun i : Fin n => U i ω)) inferInstance]
      {ω | K n ω = S})
    (β₀ : Set.Ioo (0 : ℝ) (Real.log 2)) (δ : Set.Ioi (0 : ℝ))
    (hatt : lambdaUpper ⟨p, hp0, hp1⟩ = min ((β₀ : ℝ) * δ)
      (⨆ γ : Set.Iio (0 : ℝ), (γ : ℝ) * δ +
        kappaStar ⟨p, hp0, hp1⟩ γ (expNeg β₀)))
    (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (h141 : GateStatements.step3_conditional_key_estimate.{u})
    (h142 : GateStatements.step3_expected_length.{u}) :
    Tendsto (fun n : ℕ => P {ω | ((n : ℝ) ^ (-1 + ζ)) ^
      (lambdaUpper ⟨p, hp0, hp1⟩ - ζ) <
        (volume (⋃ j ∈ retainedIndices (e ω) (s ω) (expNeg β₀)
          (fun i : Fin n => U i ω) (K n ω)
          ⌊(δ : ℝ) * Real.log (1 / (n : ℝ) ^ (-1 + ζ))⌋₊,
          balancedCell (e ω) (s ω) (expNeg β₀) (U j ω)
            ⌊(δ : ℝ) * Real.log (1 / (n : ℝ) ^ (-1 + ζ))⌋₊)).toReal})
      atTop (𝓝 0) := by
  let lam := lambdaUpper ⟨p, hp0, hp1⟩
  let α := -1 + ζ
  let c := (1 - ζ) * ζ
  let L (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
    volume (⋃ j ∈ retainedIndices (e ω) (s ω) (expNeg β₀)
      (fun i : Fin n => U i ω) (K n ω)
      ⌊(δ : ℝ) * Real.log (1 / (n : ℝ) ^ (-1 + ζ))⌋₊,
      balancedCell (e ω) (s ω) (expNeg β₀) (U j ω)
        ⌊(δ : ℝ) * Real.log (1 / (n : ℝ) ^ (-1 + ζ))⌋₊)
  have hc : 0 < c := mul_pos (by linarith) hζ0
  have hBound : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (n : ℝ) ^ (-c)))
      atTop (𝓝 0) := by
    have hpow := (_root_.tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
    have hreal : Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ (-c)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hpow)
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    convert h using 1
    · ext n
      rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
      norm_num
    · simp
  have hEventually : ∀ᶠ n : ℕ in atTop,
      P {ω | ((n : ℝ) ^ α) ^ (lam - ζ) < (L n ω).toReal} ≤
        ENNReal.ofReal (2 * (n : ℝ) ^ (-c)) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hnreal : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hα : α < 0 := by dsimp [α]; linarith
    let ε : ℝ := (n : ℝ) ^ α
    have hε0 : 0 < ε := Real.rpow_pos_of_pos (by linarith) α
    have hε1 : ε < 1 := by
      exact Real.rpow_lt_one_of_one_lt_of_neg hnreal hα
    let m : ℕ := ⌊(δ : ℝ) * Real.log (1 / ε)⌋₊
    have hlength := h142 p hp0 hp1 P e s U he_meas he hs hU hes hU_ind K hK_meas
      (expNeg β₀) n m
    have hsurvival := h141 p hp0 hp1 P e s U he_meas he hs hU hes hU_ind K hK_meas
      β₀ δ hatt n ε hε0 hε1
    have hInt : ∫⁻ ω, L n ω ∂P ≤ ENNReal.ofReal (2 * ε ^ lam) := by
      refine hlength.trans ?_
      simpa [L, m, ε, lam] using hsurvival
    have hThresh : 0 < ε ^ (lam - ζ) := Real.rpow_pos_of_pos hε0 _
    have hLfinite (ω : Ω) : L n ω ≠ ∞ := by
      have hle : L n ω ≤ 1 := by
        calc
          _ ≤ volume Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := by simp
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
    have hSubset : {ω | ((n : ℝ) ^ α) ^ (lam - ζ) < (L n ω).toReal} ⊆
        {ω | ENNReal.ofReal (ε ^ (lam - ζ)) ≤ L n ω} := by
      intro ω hω
      have hlt : ENNReal.ofReal (ε ^ (lam - ζ)) < L n ω := by
        exact (ENNReal.ofReal_lt_iff_lt_toReal (Real.rpow_nonneg (le_of_lt hε0) _)
          (hLfinite ω)).2 (by simpa [ε, α] using hω)
      exact hlt.le
    have hden0 : ENNReal.ofReal (ε ^ (lam - ζ)) ≠ 0 := by
      exact ne_of_gt (ENNReal.ofReal_pos.mpr hThresh)
    have hMarkov := meas_ge_le_lintegral_div
      (measurable_volume_retained_union P e s U K hK_meas p he_meas hs hU
        (expNeg β₀) n m) hden0 ENNReal.ofReal_ne_top
    have hProb : P {ω | ((n : ℝ) ^ α) ^ (lam - ζ) < (L n ω).toReal} ≤
        (∫⁻ ω, L n ω ∂P) / ENNReal.ofReal (ε ^ (lam - ζ)) :=
      (measure_mono hSubset).trans hMarkov
    have hRatio : ENNReal.ofReal (2 * ε ^ lam) /
        ENNReal.ofReal (ε ^ (lam - ζ)) ≤ ENNReal.ofReal (2 * ε ^ ζ) := by
      apply (ENNReal.div_le_iff hden0 ENNReal.ofReal_ne_top).2
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ε ^ ζ)]
      apply ENNReal.ofReal_le_ofReal
      have hpw : ε ^ lam = ε ^ ζ * ε ^ (lam - ζ) := by
        rw [← Real.rpow_add hε0]
        congr 1
        ring
      rw [hpw]
      exact le_of_eq (by ring)
    have hprob' : P {ω | ((n : ℝ) ^ α) ^ (lam - ζ) < (L n ω).toReal} ≤
        ENNReal.ofReal (2 * ε ^ ζ) := by
      exact hProb.trans (ENNReal.div_le_div_right hInt _ ) |>.trans hRatio
    have hpowEq : ε ^ ζ = (n : ℝ) ^ (-c) := by
      calc
        _ = (n : ℝ) ^ (α * ζ) :=
          (Real.rpow_mul (le_of_lt (by linarith : (0 : ℝ) < (n : ℝ))) α ζ).symm
        _ = (n : ℝ) ^ (-c) := by congr 1; dsimp [α, c]; ring
    simpa [ε, hpowEq] using hprob'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)) hBound
    (Filter.Eventually.of_forall fun _ => by positivity)
    (hEventually.mono fun n hn => by simpa [L, α, lam] using hn)

end LISPowerLaw.Proofs.BalancedPoisson

end
