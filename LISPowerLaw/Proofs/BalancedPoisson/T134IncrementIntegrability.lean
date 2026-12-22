module

public import LISPowerLaw.Proofs.BalancedPoisson.T134GateBridge
public import LISPowerLaw.Proofs.BalancedPoisson.T134DyadicDrift
public import LISPowerLaw.Proofs.BalancedPoisson.T134ProductIntegrability

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

universe u

/-- T125's exponential formula makes the exponential of the T134 paired
Lamperti and band-count coordinates integrable at each deterministic time. -/
theorem integrable_kappaStar_exp_pair_of_gates
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (γ : Set.Iio (0 : ℝ)) (v : ℝ≥0)
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u})
    (h125 : GateStatements.taggedMarkedJumps_exponential_formula.{u}) :
    Integrable (fun ω => Real.exp
      (kappaStar ⟨p, hp0, hp1⟩ γ r *
        (taggedLampertiXi (e ω) (U ω) v).toReal +
       (γ : ℝ) *
        (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
          {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
            z.1 ≤ v ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
              (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
              z.2.2 = Sign.minus}).toReal)) P := by
  let B : Set (Set.Ioi (0 : ℝ)) := {x |
    -Real.log (r : ℝ) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
  let κ : ℝ := kappaStar ⟨p, hp0, hp1⟩ γ r
  let f : Set.Ioi (0 : ℝ) × Sign → ℝ := fun y =>
    κ * (y.1 : ℝ) + t134MarkedBandCorrection B (γ : ℝ) y
  have hB : MeasurableSet B := by
    change MeasurableSet
      ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ)} ∩
        {x : Set.Ioi (0 : ℝ) | (x : ℝ) ≤ -Real.log (1 - (r : ℝ))})
    exact (measurableSet_le measurable_const measurable_subtypeVal).inter
      (measurableSet_le measurable_subtypeVal measurable_const)
  have hκ : κ < 1 / 2 := by
    dsimp [κ]
    exact (kappaStar_spec ⟨p, hp0, hp1⟩ γ r).choose.2
  have hglobal := integrable_exp_sub_levyMeasureTagged κ hκ
  have hdiff : IntegrableOn
      (fun x : Set.Ioi (0 : ℝ) => Real.exp (κ * (x : ℝ)) - 1)
      B levyMeasureTagged := by
    change Integrable _ (levyMeasureTagged.restrict B)
    exact hglobal.mono_measure Measure.restrict_le_self
  have hconst : IntegrableOn (fun _ : Set.Ioi (0 : ℝ) => (1 : ℝ))
      B levyMeasureTagged :=
    integrableOn_const (C := (1 : ℝ)) (μ := levyMeasureTagged) (s := B)
      (by rw [levyMeasureTagged_band]; exact ENNReal.ofReal_ne_top) (by simp)
  have hBexp : IntegrableOn
      (fun x : Set.Ioi (0 : ℝ) => Real.exp (κ * (x : ℝ)))
      B levyMeasureTagged := by
    convert hdiff.add hconst using 1
    ext x
    change Real.exp (κ * (x : ℝ)) =
      (Real.exp (κ * (x : ℝ)) - 1) + 1
    ring
  have hfint := integrable_exp_markedBand_sub p κ (γ : ℝ) B hκ hB hBexp
  have hcor : Measurable (fun y : Set.Ioi (0 : ℝ) × Sign =>
      t134MarkedBandCorrection B (γ : ℝ) y) := by
    classical
    let pred : Set.Ioi (0 : ℝ) × Sign → Prop :=
      fun y => y.1 ∈ B ∧ y.2 = Sign.minus
    let hdec : DecidablePred pred := fun y =>
      @instDecidableAnd (y.1 ∈ B) (y.2 = Sign.minus)
        (Classical.propDecidable _) (instDecidableEqSign y.2 Sign.minus)
    have hcond : MeasurableSet
        {y : Set.Ioi (0 : ℝ) × Sign | pred y} :=
      (hB.preimage measurable_fst).inter
        (measurableSet_eq_fun measurable_snd measurable_const)
    have hite : Measurable (fun y : Set.Ioi (0 : ℝ) × Sign =>
        @ite ℝ (pred y) (hdec y) (γ : ℝ) 0) := by
      exact @Measurable.ite _ _ (fun _ => (γ : ℝ)) (fun _ => (0 : ℝ))
        _ _ pred hdec hcond measurable_const measurable_const
    simpa only [t134MarkedBandCorrection, pred, hdec] using hite
  have hf : Measurable f := by
    dsimp [f]
    exact (measurable_const.mul
      (measurable_subtypeVal.comp measurable_fst)).add hcor
  have hform := h125 P p hp0 hp1 e s U he_meas he hs hes hU hU_ind
    f hf hfint v
  let X : Ω → ℝ := fun ω => (taggedLampertiXi (e ω) (U ω) v).toReal
  let C : Ω → ℝ := fun ω =>
    (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
      {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
        z.1 ≤ v ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
          (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
          z.2.2 = Sign.minus}).toReal
  let H : Ω → ℝ := fun ω =>
    ∫ z in {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign | z.1 ≤ v},
      κ * (z.2.1 : ℝ) + t134MarkedBandCorrection B (γ : ℝ) z.2
        ∂taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
  have hH : Integrable (fun ω => Real.exp (H ω)) P := by
    simpa [H, f] using hform.2.1
  have hrep := ae_t134MarkedIntegral_eq_lamperti_count_of_gates
    P p hp0 hp1 e s U he_meas he hs hes hU hU_ind r v κ (γ : ℝ)
    h119 h120
  have hEq : (fun ω => Real.exp (H ω)) =ᵐ[P]
      (fun ω => Real.exp (κ * X ω + (γ : ℝ) * C ω) ) := by
    filter_upwards [hrep] with ω hω
    simpa [H, X, C] using congrArg Real.exp hω
  have hpair : Integrable
      (fun ω => Real.exp (κ * X ω + (γ : ℝ) * C ω)) P := hH.congr hEq
  simpa [X, C, κ] using hpair

/-- Integrability of an exponential at one increment duration transfers to
all realized increments of a process with stationary independent increments. -/
theorem HasStatIndepIncrements.expLinear_increment_integrable
    {Ω : Type*} [MeasurableSpace Ω]
    (X C : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hXC : HasStatIndepIncrements (fun t ω => (X t ω, C t ω)) P)
    (t : ℝ≥0) (κ γ : ℝ)
    (hpair : AEMeasurable (fun ω => (X t ω, C t ω)) P)
    (hint : Integrable (fun ω => Real.exp (κ * X t ω + γ * C t ω)) P) :
    ∀ s : ℝ≥0, Integrable (fun ω =>
      Real.exp (κ * (X (s + t) ω - X s ω) +
        γ * (C (s + t) ω - C s ω))) P := by
  intro s
  let pair : Ω → ℝ × ℝ := fun ω => (X t ω, C t ω)
  let g : ℝ × ℝ → ℝ := fun z => Real.exp (κ * z.1 + γ * z.2)
  have hg : Measurable g := by fun_prop
  have hmap : Integrable g (P.map pair) := by
    apply (integrable_map_measure hg.aestronglyMeasurable hpair).2
    simpa [pair, g, Function.comp_def] using hint
  have hlaw := hXC.1 s t
  have hinc := hlaw.integrable_comp hmap
  simpa [g, Function.comp_def] using hinc

/-- Under T119, T120, T124, and T125, every dyadic exponential increment
factor in the T134 marked band is integrable. -/
theorem integrable_t134DyadicExpIncrementFactor_of_gates
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (γ : Set.Iio (0 : ℝ))
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u})
    (h124 : GateStatements.taggedXi_markedCount_increments.{u})
    (h125 : GateStatements.taggedMarkedJumps_exponential_formula.{u})
    (j n : ℕ) :
    Integrable (dyadicExpIncrementFactor
      (fun t ω => (taggedLampertiXi (e ω) (U ω) t).toReal)
      (fun t ω => (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
        {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
          z.1 ≤ t ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
            (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
            z.2.2 = Sign.minus}).toReal)
      j (kappaStar ⟨p, hp0, hp1⟩ γ r) (γ : ℝ) n) P := by
  let B : Set (Set.Ioi (0 : ℝ)) := {x |
    -Real.log (r : ℝ) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
  let A : Set (Set.Ioi (0 : ℝ) × Sign) :=
    {y | y.1 ∈ B ∧ y.2 = Sign.minus}
  let X : ℝ≥0 → Ω → ℝ := fun t ω =>
    (taggedLampertiXi (e ω) (U ω) t).toReal
  let C : ℝ≥0 → Ω → ℝ := fun t ω =>
    (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
      {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
        z.1 ≤ t ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
          (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
          z.2.2 = Sign.minus}).toReal
  let κ : ℝ := kappaStar ⟨p, hp0, hp1⟩ γ r
  have hB : MeasurableSet B := by
    change MeasurableSet
      ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ)} ∩
        {x : Set.Ioi (0 : ℝ) | (x : ℝ) ≤ -Real.log (1 - (r : ℝ))})
    exact (measurableSet_le measurable_const measurable_subtypeVal).inter
      (measurableSet_le measurable_subtypeVal measurable_const)
  have hA : MeasurableSet A := by
    change MeasurableSet
      {y : Set.Ioi (0 : ℝ) × Sign | y.1 ∈ B ∧ y.2 = Sign.minus}
    exact (hB.preimage measurable_fst).inter
      (measurableSet_eq_fun measurable_snd measurable_const)
  have hBfinite : levyMeasureTagged B ≠ ⊤ := by
    rw [levyMeasureTagged_band]
    exact ENNReal.ofReal_ne_top
  have hmarkfinite : bernoulliMeasure Sign.plus Sign.minus p
      {Sign.minus} ≠ ⊤ := measure_ne_top _ _
  have hAfin : levyMeasureTagged.prod
      (bernoulliMeasure Sign.plus Sign.minus p) A ≠ ⊤ := by
    rw [show A = B ×ˢ {Sign.minus} by
      ext y
      simp [A], Measure.prod_prod]
    exact ENNReal.mul_ne_top hBfinite hmarkfinite
  have hXC : HasStatIndepIncrements (fun t ω => (X t ω, C t ω)) P := by
    simpa [X, C, A, B, and_assoc] using
      h124 P p hp0 hp1 e s U he_meas he hs hes hU hU_ind A hA hAfin
  let d : ℝ≥0 := (2 : ℝ≥0) ^ j
  let step : ℝ≥0 := 1 / d
  let start : ℝ≥0 := (n : ℝ≥0) / d
  have hpairAe : AEMeasurable (fun ω => (X step ω, C step ω)) P := by
    simpa [X, C, step, d, A, B, and_assoc] using
      aeMeasurable_taggedBandPair_of_gates P p hp0 hp1 e s U
        he_meas he hs hes hU hU_ind r (1 / (2 : ℝ≥0) ^ j) h119 h120 h124
  have hpairInt : Integrable (fun ω => Real.exp
      (κ * X step ω + (γ : ℝ) * C step ω)) P := by
    simpa [X, C, κ, step, d, A, B, and_assoc] using
      integrable_kappaStar_exp_pair_of_gates P p hp0 hp1 e s U
        he_meas he hs hes hU hU_ind r γ (1 / (2 : ℝ≥0) ^ j) h119 h120 h125
  have hinc := HasStatIndepIncrements.expLinear_increment_integrable
    X C P hXC step κ (γ : ℝ) hpairAe hpairInt start
  have htime : start + step = ((n + 1 : ℕ) : ℝ≥0) / d := by
    dsimp [start, step, d]
    rw [← add_div, Nat.cast_add]
    norm_num
  have hinc' := hinc
  rw [htime] at hinc'
  change Integrable (fun ω => Real.exp
    (kappaStar ⟨p, hp0, hp1⟩ γ r *
      ((taggedLampertiXi (e ω) (U ω)
          (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j)).toReal -
        (taggedLampertiXi (e ω) (U ω)
          ((n : ℝ≥0) / (2 : ℝ≥0) ^ j)).toReal) +
     (γ : ℝ) *
      ((taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
          {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
            z.1 ≤ ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j ∧
              -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
              (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
              z.2.2 = Sign.minus}).toReal -
        (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
          {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
            z.1 ≤ (n : ℝ≥0) / (2 : ℝ≥0) ^ j ∧
              -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
              (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
              z.2.2 = Sign.minus}).toReal))) P
  simpa [start, step, d, X, C, κ, A, B, and_assoc] using hinc'

/-- T124 independence and T125 factor integrability imply integrability of
every finite dyadic exponential product used in the T134 stopping argument. -/
theorem integrable_t134DyadicExpIncrementProduct_of_gates
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (γ : Set.Iio (0 : ℝ))
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u})
    (h124 : GateStatements.taggedXi_markedCount_increments.{u})
    (h125 : GateStatements.taggedMarkedJumps_exponential_formula.{u})
    (j n : ℕ) :
    Integrable (dyadicExpIncrementProduct
      (fun t ω => (taggedLampertiXi (e ω) (U ω) t).toReal)
      (fun t ω => (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
        {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
          z.1 ≤ t ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
            (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
            z.2.2 = Sign.minus}).toReal)
      j (kappaStar ⟨p, hp0, hp1⟩ γ r) (γ : ℝ) n) P := by
  let B : Set (Set.Ioi (0 : ℝ)) := {x |
    -Real.log (r : ℝ) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
  let A : Set (Set.Ioi (0 : ℝ) × Sign) :=
    {y | y.1 ∈ B ∧ y.2 = Sign.minus}
  let X : ℝ≥0 → Ω → ℝ := fun t ω =>
    (taggedLampertiXi (e ω) (U ω) t).toReal
  let C : ℝ≥0 → Ω → ℝ := fun t ω =>
    (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
      {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
        z.1 ≤ t ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
          (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
          z.2.2 = Sign.minus}).toReal
  have hB : MeasurableSet B := by
    change MeasurableSet
      ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ)} ∩
        {x : Set.Ioi (0 : ℝ) | (x : ℝ) ≤ -Real.log (1 - (r : ℝ))})
    exact (measurableSet_le measurable_const measurable_subtypeVal).inter
      (measurableSet_le measurable_subtypeVal measurable_const)
  have hA : MeasurableSet A := by
    change MeasurableSet
      {y : Set.Ioi (0 : ℝ) × Sign | y.1 ∈ B ∧ y.2 = Sign.minus}
    exact (hB.preimage measurable_fst).inter
      (measurableSet_eq_fun measurable_snd measurable_const)
  have hBfinite : levyMeasureTagged B ≠ ⊤ := by
    rw [levyMeasureTagged_band]
    exact ENNReal.ofReal_ne_top
  have hmarkfinite : bernoulliMeasure Sign.plus Sign.minus p
      {Sign.minus} ≠ ⊤ := measure_ne_top _ _
  have hAfin : levyMeasureTagged.prod
      (bernoulliMeasure Sign.plus Sign.minus p) A ≠ ⊤ := by
    rw [show A = B ×ˢ {Sign.minus} by ext y; simp [A], Measure.prod_prod]
    exact ENNReal.mul_ne_top hBfinite hmarkfinite
  have hXC : HasStatIndepIncrements (fun t ω => (X t ω, C t ω)) P := by
    simpa [X, C, A, B, and_assoc] using
      h124 P p hp0 hp1 e s U he_meas he hs hes hU hU_ind A hA hAfin
  have hRint : ∀ k, Integrable (dyadicExpIncrementFactor X C j
      (kappaStar ⟨p, hp0, hp1⟩ γ r) (γ : ℝ) k) P := by
    intro k
    simpa [X, C] using integrable_t134DyadicExpIncrementFactor_of_gates
      P p hp0 hp1 e s U he_meas he hs hes hU hU_ind r γ h119 h120 h124 h125 j k
  let R : ℕ → Ω → ℝ := dyadicExpIncrementFactor X C j
    (kappaStar ⟨p, hp0, hp1⟩ γ r) (γ : ℝ)
  have hRindep : iIndepFun R P := by
    dsimp [R]
    exact HasStatIndepIncrements.dyadic_nat_expIncrement_iIndepFun
      X C P hXC j (kappaStar ⟨p, hp0, hp1⟩ γ r) (γ : ℝ)
  let Rfin : Fin (n + 1) → Ω → ℝ := fun i => R i.val
  have hRfindep : iIndepFun Rfin P := by
    exact iIndepFun.precomp (g := fun i : Fin (n + 1) => i.val)
      (by
        intro i k hik
        exact Fin.val_injective hik)
      hRindep
  have hprod := integrable_finset_prod_of_iIndepFun_of_pos P Rfin
    (fun i => hRint i.val) (fun i ω => Real.exp_pos _) hRfindep
  have heq : (fun ω => ∏ i : Fin (n + 1), Rfin i ω) =
      dyadicExpIncrementProduct X C j
        (kappaStar ⟨p, hp0, hp1⟩ γ r) (γ : ℝ) n := by
    funext ω
    change (∏ i : Fin (n + 1), dyadicExpIncrementFactor X C j
        (kappaStar ⟨p, hp0, hp1⟩ γ r) (γ : ℝ) i.val ω) =
      ∏ k ∈ Finset.range (n + 1), dyadicExpIncrementFactor X C j
        (kappaStar ⟨p, hp0, hp1⟩ γ r) (γ : ℝ) k ω
    exact Fin.prod_univ_eq_prod_range
      (fun k => dyadicExpIncrementFactor X C j
        (kappaStar ⟨p, hp0, hp1⟩ γ r) (γ : ℝ) k ω) (n + 1)
  rw [heq] at hprod
  simpa [X, C] using hprod

/-- The one-step law of every dyadic skeleton has exponential moment at most
one, by the T125 exponential formula and the T116 normalization identity. -/
theorem t134DyadicExpIncrementMoment_le_one_of_gates
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (γ : Set.Iio (0 : ℝ))
    (h116 : GateStatements.phiGamma_eq_levyMeasureTagged)
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u})
    (h124 : GateStatements.taggedXi_markedCount_increments.{u})
    (h125 : GateStatements.taggedMarkedJumps_exponential_formula.{u})
    (j : ℕ) :
    ∫ z, Real.exp (kappaStar ⟨p, hp0, hp1⟩ γ r * z.1 + (γ : ℝ) * z.2) ∂
      (P.map (fun ω =>
        ((taggedLampertiXi (e ω) (U ω)
            (1 / (2 : ℝ≥0) ^ j)).toReal,
          (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
            {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
              z.1 ≤ 1 / (2 : ℝ≥0) ^ j ∧
                -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
                (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
                z.2.2 = Sign.minus}).toReal))) ≤ 1 := by
  simpa using kappaStar_pairLawMoment_le_one_of_gates
    P p hp0 hp1 e s U he_meas he hs hes hU hU_ind r γ
    (1 / (2 : ℝ≥0) ^ j) h116 h119 h120 h124 h125

/-- A probability measure is sigma-finite on every natural dyadic-increment
filtration, once the increments are strongly measurable. -/
theorem sigmaFinite_dyadicPairNaturalFiltration
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X C : ℝ≥0 → Ω → ℝ) (j : ℕ)
    (hDstrong : ∀ n, StronglyMeasurable (dyadicPairIncrement X C j n)) :
    SigmaFiniteFiltration P (Filtration.natural (dyadicPairIncrement X C j) hDstrong) := by
  infer_instance
/-- A paired process can be changed on the countable dyadic time set to have
strongly measurable dyadic increments, while preserving each fixed-time value
almost everywhere and making its value at zero exactly zero. -/
theorem exists_dyadicStrongModification
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X C : ℝ≥0 → Ω → ℝ)
    (hpair : ∀ t, AEMeasurable (fun ω => (X t ω, C t ω)) P)
    (hzero : ∀ᵐ ω ∂P, (X 0 ω, C 0 ω) = (0, 0)) :
    ∃ Y : ℝ≥0 → Ω → ℝ × ℝ,
      (∀ᵐ ω ∂P, ∀ t, Y t ω = (X t ω, C t ω)) ∧
      (∀ t, Y t =ᵐ[P] fun ω => (X t ω, C t ω)) ∧
      (∀ ω, Y 0 ω = (0, 0)) ∧
      (∀ j n, StronglyMeasurable (dyadicPairIncrement
        (fun t ω => (Y t ω).1) (fun t ω => (Y t ω).2) j n)) := by
  classical
  let IsDyadicTime : ℝ≥0 → Prop := fun t =>
    ∃ j n : ℕ, t = (n : ℝ≥0) / (2 : ℝ≥0) ^ j
  let hrep : ∀ t, AEStronglyMeasurable (fun ω => (X t ω, C t ω)) P :=
    fun t => (hpair t).aestronglyMeasurable
  let V : ℝ≥0 → Ω → ℝ × ℝ := fun t => (hrep t).mk (fun ω => (X t ω, C t ω))
  let Y : ℝ≥0 → Ω → ℝ × ℝ := fun t ω =>
    if t = 0 then (0, 0) else if IsDyadicTime t then V t ω else (X t ω, C t ω)
  have hYeq : ∀ t, Y t =ᵐ[P] fun ω => (X t ω, C t ω) := by
    intro t
    by_cases ht0 : t = 0
    · subst t
      filter_upwards [hzero] with ω hω
      simpa [Y] using hω.symm
    · by_cases htd : IsDyadicTime t
      · filter_upwards [(hrep t).ae_eq_mk] with ω hω
        simpa [Y, V, ht0, htd] using hω.symm
      · filter_upwards with ω
        simp [Y, ht0, htd]
  have hYeqAll : ∀ᵐ ω ∂P, ∀ t, Y t ω = (X t ω, C t ω) := by
    have hgrid : ∀ᵐ ω ∂P, ∀ j n : ℕ,
        Y ((n : ℝ≥0) / (2 : ℝ≥0) ^ j) ω =
          (X ((n : ℝ≥0) / (2 : ℝ≥0) ^ j) ω,
            C ((n : ℝ≥0) / (2 : ℝ≥0) ^ j) ω) := by
      apply ae_all_iff.2
      intro j
      apply ae_all_iff.2
      intro n
      exact hYeq ((n : ℝ≥0) / (2 : ℝ≥0) ^ j)
    filter_upwards [hgrid, hzero] with ω hgrid hzero
    intro t
    by_cases ht0 : t = 0
    · subst t
      simpa [Y] using hzero.symm
    · by_cases htd : IsDyadicTime t
      · rcases htd with ⟨j, n, rfl⟩
        exact hgrid j n
      · simp [Y, ht0, htd]
  have hYzero : ∀ ω, Y 0 ω = (0, 0) := by
    intro ω
    simp [Y]
  have hYstrong_at_dyadic : ∀ t, IsDyadicTime t ∨ t = 0 →
      StronglyMeasurable (Y t) := by
    intro t ht
    by_cases ht0 : t = 0
    · have hc : StronglyMeasurable (fun _ : Ω => ((0 : ℝ), (0 : ℝ))) :=
        stronglyMeasurable_const
      simpa [Y, ht0] using hc
    · rcases ht with htd | htzero
      · simp [Y, ht0, htd]
        exact (hrep t).stronglyMeasurable_mk
      · exact (ht0 htzero).elim
  have hInc : ∀ j n, StronglyMeasurable (dyadicPairIncrement
      (fun t ω => (Y t ω).1) (fun t ω => (Y t ω).2) j n) := by
    intro j n
    let t₀ : ℝ≥0 := (n : ℝ≥0) / (2 : ℝ≥0) ^ j
    let t₁ : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j
    have h₀ : IsDyadicTime t₀ := ⟨j, n, rfl⟩
    have h₁ : IsDyadicTime t₁ := ⟨j, n + 1, rfl⟩
    have hy₀ : StronglyMeasurable (Y t₀) := hYstrong_at_dyadic t₀ (Or.inl h₀)
    have hy₁ : StronglyMeasurable (Y t₁) := hYstrong_at_dyadic t₁ (Or.inl h₁)
    let q : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun z =>
      (z.2.1 - z.1.1, z.2.2 - z.1.2)
    have hq : Continuous q := by fun_prop
    have hq' := hq.comp_stronglyMeasurable (hy₀.prodMk hy₁)
    change StronglyMeasurable (fun ω =>
      ((Y t₁ ω).1 - (Y t₀ ω).1, (Y t₁ ω).2 - (Y t₀ ω).2)) at hq'
    change StronglyMeasurable (fun ω =>
      ((Y (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω).1 -
          (Y ((n : ℝ≥0) / (2 : ℝ≥0) ^ j) ω).1,
        (Y (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω).2 -
          (Y ((n : ℝ≥0) / (2 : ℝ≥0) ^ j) ω).2))
    exact hq'
  exact ⟨Y, hYeqAll, hYeq, hYzero, hInc⟩

theorem HasStatIndepIncrements.congr_process
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [AddGroup E]
    (X Y : ℝ≥0 → Ω → E) (P : Measure Ω)
    (hX : HasStatIndepIncrements X P)
    (hXY : ∀ t, Y t =ᵐ[P] X t) :
    HasStatIndepIncrements Y P := by
  constructor
  · intro s t
    have hinc : (fun ω => Y (s + t) ω - Y s ω) =ᵐ[P]
        fun ω => X (s + t) ω - X s ω := by
      filter_upwards [hXY (s + t), hXY s] with ω hst hs
      rw [hst, hs]
    have hlaw := (hX.1 s t).congr hinc
    have hmap : P.map (Y t) = P.map (X t) := Measure.map_congr (hXY t)
    rw [hmap]
    exact hlaw
  · intro n s t hst hdisj
    have hind := hX.2 n s t hst hdisj
    have hinc : ∀ i : Fin n,
        (fun ω => Y (t i) ω - Y (s i) ω) =ᵐ[P]
          fun ω => X (t i) ω - X (s i) ω := by
      intro i
      filter_upwards [hXY (t i), hXY (s i)] with ω hi hj
      rw [hi, hj]
    exact hind.congr (fun i => (hinc i).symm)

theorem ae_pairRegularity_of_uniform_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X C : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ × ℝ)
    (hEq : ∀ᵐ ω ∂P, ∀ t, Y t ω = (X t ω, C t ω))
    (hreg : ∀ᵐ ω ∂P,
      Monotone (fun t => X t ω) ∧
      (∀ t : ℝ≥0, ContinuousWithinAt (fun u => X u ω) (Set.Ici t) t) ∧
      (∀ t : ℝ≥0, ContinuousWithinAt (fun u => C u ω) (Set.Ici t) t)) :
    ∀ᵐ ω ∂P,
      Monotone (fun t => (Y t ω).1) ∧
      (∀ t : ℝ≥0, ContinuousWithinAt (fun u => (Y u ω).1) (Set.Ici t) t) ∧
      (∀ t : ℝ≥0, ContinuousWithinAt (fun u => (Y u ω).2) (Set.Ici t) t) := by
  filter_upwards [hEq, hreg] with ω hEqω hregω
  have hXeq : (fun t => (Y t ω).1) = (fun t => X t ω) := by
    funext t
    exact congrArg Prod.fst (hEqω t)
  have hCeq : (fun t => (Y t ω).2) = (fun t => C t ω) := by
    funext t
    exact congrArg Prod.snd (hEqω t)
  rw [hXeq, hCeq]
  exact hregω

theorem t134DyadicStrongPair_of_gates
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (r : Set.Ioo (1 / 2 : ℝ) 1)
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u})
    (h124 : GateStatements.taggedXi_markedCount_increments.{u}) :
    ∃ Y : ℝ≥0 → Ω → ℝ × ℝ,
      (∀ᵐ ω ∂P, ∀ t, Y t ω =
        ((taggedLampertiXi (e ω) (U ω) t).toReal,
          (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
            {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
              z.1 ≤ t ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
                (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
                z.2.2 = Sign.minus}).toReal)) ∧
      (∀ ω, Y 0 ω = (0, 0)) ∧
      HasStatIndepIncrements Y P ∧
      (∀ j n, StronglyMeasurable (dyadicPairIncrement
        (fun t ω => (Y t ω).1) (fun t ω => (Y t ω).2) j n)) ∧
      (∀ᵐ ω ∂P,
        Monotone (fun t => (Y t ω).1) ∧
        (∀ t : ℝ≥0, ContinuousWithinAt (fun u => (Y u ω).1) (Set.Ici t) t) ∧
        (∀ t : ℝ≥0, ContinuousWithinAt (fun u => (Y u ω).2) (Set.Ici t) t)) := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω => (taggedLampertiXi (e ω) (U ω) t).toReal
  let C : ℝ≥0 → Ω → ℝ := fun t ω =>
    (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
      {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
        z.1 ≤ t ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
          (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
          z.2.2 = Sign.minus}).toReal
  let B : Set (Set.Ioi (0 : ℝ)) := {x |
    -Real.log (r : ℝ) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ -Real.log (1 - (r : ℝ))}
  let A : Set (Set.Ioi (0 : ℝ) × Sign) := {y | y.1 ∈ B ∧ y.2 = Sign.minus}
  have hB : MeasurableSet B := by
    change MeasurableSet
      ({x : Set.Ioi (0 : ℝ) | -Real.log (r : ℝ) ≤ (x : ℝ)} ∩
        {x : Set.Ioi (0 : ℝ) | (x : ℝ) ≤ -Real.log (1 - (r : ℝ))})
    exact (measurableSet_le measurable_const measurable_subtypeVal).inter
      (measurableSet_le measurable_subtypeVal measurable_const)
  have hA : MeasurableSet A := by
    change MeasurableSet {y : Set.Ioi (0 : ℝ) × Sign | y.1 ∈ B ∧ y.2 = Sign.minus}
    exact (hB.preimage measurable_fst).inter
      (measurableSet_eq_fun measurable_snd measurable_const)
  have hBfinite : levyMeasureTagged B ≠ ⊤ := by
    rw [levyMeasureTagged_band]
    exact ENNReal.ofReal_ne_top
  have hmarkfinite : bernoulliMeasure Sign.plus Sign.minus p
      {Sign.minus} ≠ ⊤ := measure_ne_top _ _
  have hAfin : levyMeasureTagged.prod
      (bernoulliMeasure Sign.plus Sign.minus p) A ≠ ⊤ := by
    rw [show A = B ×ˢ {Sign.minus} by ext y; simp [A], Measure.prod_prod]
    exact ENNReal.mul_ne_top hBfinite hmarkfinite
  have hXC : HasStatIndepIncrements (fun t ω => (X t ω, C t ω)) P := by
    simpa [X, C, A, B, and_assoc] using
      h124 P p hp0 hp1 e s U he_meas he hs hes hU hU_ind A hA hAfin
  have hpair : ∀ t, AEMeasurable (fun ω => (X t ω, C t ω)) P := by
    intro t
    simpa [X, C, A, B, and_assoc] using
      aeMeasurable_taggedBandPair_of_gates P p hp0 hp1 e s U
        he_meas he hs hes hU hU_ind r t h119 h120 h124
  have hzero : ∀ᵐ ω ∂P, (X 0 ω, C 0 ω) = (0, 0) := by
    simpa [X, C] using ae_taggedBandPair_zero_of_T119_T120
      P p hp0 hp1 e s U he_meas he hs hes hU hU_ind r h119 h120
  obtain ⟨Y, hYeqAll, _hYeq, hYzero, hDstrong⟩ :=
    exists_dyadicStrongModification P X C hpair hzero
  let X' : ℝ≥0 → Ω → ℝ := fun t ω => (Y t ω).1
  let C' : ℝ≥0 → Ω → ℝ := fun t ω => (Y t ω).2
  have hXY : ∀ t, (fun ω => (X' t ω, C' t ω)) =ᵐ[P]
      fun ω => (X t ω, C t ω) := by
    intro t
    filter_upwards [hYeqAll] with ω hω
    exact hω t
  have hXC' : HasStatIndepIncrements (fun t ω => (X' t ω, C' t ω)) P :=
    HasStatIndepIncrements.congr_process
      (fun t ω => (X t ω, C t ω)) (fun t ω => (X' t ω, C' t ω)) P hXC hXY
  have hreg := ae_taggedBandPair_path_regular_of_T119_T120
    P p hp0 hp1 e s U he_meas he hs hes hU hU_ind r h119 h120
  have hreg' := ae_pairRegularity_of_uniform_ae_eq P X C Y hYeqAll hreg
  exact ⟨Y, hYeqAll, hYzero, hXC', hDstrong, hreg'⟩

theorem dyadicIntegrabilityMoment_transfer_of_uniform_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X C X' C' : ℝ≥0 → Ω → ℝ)
    (hEq : ∀ᵐ ω ∂P, ∀ t, (X' t ω, C' t ω) = (X t ω, C t ω))
    (κ γ : ℝ)
    (hRint : ∀ j n, Integrable (dyadicExpIncrementFactor X C j κ γ n) P)
    (hMInt : ∀ j n, Integrable (dyadicExpIncrementProduct X C j κ γ n) P)
    (hMoment : ∀ j, ∫ z, Real.exp (κ * z.1 + γ * z.2) ∂
      (P.map (fun ω => (X ((1 : ℝ≥0) / (2 : ℝ≥0) ^ j) ω,
        C ((1 : ℝ≥0) / (2 : ℝ≥0) ^ j) ω))) ≤ 1) :
    (∀ j n, Integrable (dyadicExpIncrementFactor X' C' j κ γ n) P) ∧
    (∀ j n, Integrable (dyadicExpIncrementProduct X' C' j κ γ n) P) ∧
    (∀ j, ∫ z, Real.exp (κ * z.1 + γ * z.2) ∂
      (P.map (fun ω => (X' ((1 : ℝ≥0) / (2 : ℝ≥0) ^ j) ω,
        C' ((1 : ℝ≥0) / (2 : ℝ≥0) ^ j) ω))) ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j n
    have hfactor : dyadicExpIncrementFactor X' C' j κ γ n =ᵐ[P]
        dyadicExpIncrementFactor X C j κ γ n := by
      filter_upwards [hEq] with ω hω
      have h₀ := hω ((n : ℝ≥0) / (2 : ℝ≥0) ^ j)
      have h₁ := hω (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j)
      have hX₀ : X' ((n : ℝ≥0) / (2 : ℝ≥0) ^ j) ω =
          X ((n : ℝ≥0) / (2 : ℝ≥0) ^ j) ω := by
        change (X' ((n : ℝ≥0) / (2 : ℝ≥0) ^ j) ω,
          C' ((n : ℝ≥0) / (2 : ℝ≥0) ^ j) ω).1 = _
        exact congrArg Prod.fst h₀
      have hX₁ : X' (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω =
          X (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω := by
        change (X' (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω,
          C' (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω).1 = _
        exact congrArg Prod.fst h₁
      have hC₀ : C' ((n : ℝ≥0) / (2 : ℝ≥0) ^ j) ω =
          C ((n : ℝ≥0) / (2 : ℝ≥0) ^ j) ω := by
        change (X' ((n : ℝ≥0) / (2 : ℝ≥0) ^ j) ω,
          C' ((n : ℝ≥0) / (2 : ℝ≥0) ^ j) ω).2 = _
        exact congrArg Prod.snd h₀
      have hC₁ : C' (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω =
          C (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω := by
        change (X' (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω,
          C' (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω).2 = _
        exact congrArg Prod.snd h₁
      simp only [dyadicExpIncrementFactor]
      rw [hX₁, hX₀, hC₁, hC₀]
    exact (hRint j n).congr hfactor.symm
  · intro j n
    have hprod : dyadicExpIncrementProduct X' C' j κ γ n =ᵐ[P]
        dyadicExpIncrementProduct X C j κ γ n := by
      filter_upwards [hEq] with ω hω
      simp only [dyadicExpIncrementProduct]
      apply Finset.prod_congr rfl
      intro k hk
      have h₀ := hω ((k : ℝ≥0) / (2 : ℝ≥0) ^ j)
      have h₁ := hω (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j)
      have hX₀ : X' ((k : ℝ≥0) / (2 : ℝ≥0) ^ j) ω =
          X ((k : ℝ≥0) / (2 : ℝ≥0) ^ j) ω := by
        change (X' ((k : ℝ≥0) / (2 : ℝ≥0) ^ j) ω,
          C' ((k : ℝ≥0) / (2 : ℝ≥0) ^ j) ω).1 = _
        exact congrArg Prod.fst h₀
      have hX₁ : X' (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω =
          X (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω := by
        change (X' (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω,
          C' (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω).1 = _
        exact congrArg Prod.fst h₁
      have hC₀ : C' ((k : ℝ≥0) / (2 : ℝ≥0) ^ j) ω =
          C ((k : ℝ≥0) / (2 : ℝ≥0) ^ j) ω := by
        change (X' ((k : ℝ≥0) / (2 : ℝ≥0) ^ j) ω,
          C' ((k : ℝ≥0) / (2 : ℝ≥0) ^ j) ω).2 = _
        exact congrArg Prod.snd h₀
      have hC₁ : C' (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω =
          C (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω := by
        change (X' (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω,
          C' (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ j) ω).2 = _
        exact congrArg Prod.snd h₁
      simp only [dyadicExpIncrementFactor]
      rw [hX₁, hX₀, hC₁, hC₀]
    exact (hMInt j n).congr hprod.symm
  · intro j
    have hmap : P.map (fun ω =>
        (X' ((1 : ℝ≥0) / (2 : ℝ≥0) ^ j) ω,
          C' ((1 : ℝ≥0) / (2 : ℝ≥0) ^ j) ω)) =
        P.map (fun ω =>
        (X ((1 : ℝ≥0) / (2 : ℝ≥0) ^ j) ω,
          C ((1 : ℝ≥0) / (2 : ℝ≥0) ^ j) ω)) := by
      apply Measure.map_congr
      filter_upwards [hEq] with ω hω
      exact hω (1 / (2 : ℝ≥0) ^ j)
    rw [hmap]
    exact hMoment j

theorem t134DyadicStoppingInputs_of_gates
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s
      (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (γ : Set.Iio (0 : ℝ))
    (h116 : GateStatements.phiGamma_eq_levyMeasureTagged)
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h120 : GateStatements.taggedMarkedJumps_poisson.{u})
    (h124 : GateStatements.taggedXi_markedCount_increments.{u})
    (h125 : GateStatements.taggedMarkedJumps_exponential_formula.{u}) :
    ∃ Y : ℝ≥0 → Ω → ℝ × ℝ,
      (∀ᵐ ω ∂P, ∀ t, Y t ω =
        ((taggedLampertiXi (e ω) (U ω) t).toReal,
          (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
            {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
              z.1 ≤ t ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
                (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
                z.2.2 = Sign.minus}).toReal)) ∧
      (∀ ω, Y 0 ω = (0, 0)) ∧
      HasStatIndepIncrements Y P ∧
      (∀ j n, StronglyMeasurable (dyadicPairIncrement
        (fun t ω => (Y t ω).1) (fun t ω => (Y t ω).2) j n)) ∧
      (∀ᵐ ω ∂P,
        Monotone (fun t => (Y t ω).1) ∧
        (∀ t : ℝ≥0, ContinuousWithinAt (fun u => (Y u ω).1) (Set.Ici t) t) ∧
        (∀ t : ℝ≥0, ContinuousWithinAt (fun u => (Y u ω).2) (Set.Ici t) t)) ∧
      (∀ j n, Integrable (dyadicExpIncrementFactor
        (fun t ω => (Y t ω).1) (fun t ω => (Y t ω).2) j
        (kappaStar ⟨p, hp0, hp1⟩ γ r) (γ : ℝ) n) P) ∧
      (∀ j n, Integrable (dyadicExpIncrementProduct
        (fun t ω => (Y t ω).1) (fun t ω => (Y t ω).2) j
        (kappaStar ⟨p, hp0, hp1⟩ γ r) (γ : ℝ) n) P) ∧
      (∀ j, ∫ z, Real.exp (kappaStar ⟨p, hp0, hp1⟩ γ r * z.1 +
        (γ : ℝ) * z.2) ∂(P.map (fun ω =>
          ((Y ((1 : ℝ≥0) / (2 : ℝ≥0) ^ j) ω).1,
            (Y ((1 : ℝ≥0) / (2 : ℝ≥0) ^ j) ω).2))) ≤ 1) := by
  classical
  obtain ⟨Y, hEq, hzero, hXC, hDstrong, hreg⟩ :=
    t134DyadicStrongPair_of_gates P p hp0 hp1 e s U he_meas he hs hes
      hU hU_ind r h119 h120 h124
  let X : ℝ≥0 → Ω → ℝ := fun t ω => (taggedLampertiXi (e ω) (U ω) t).toReal
  let C : ℝ≥0 → Ω → ℝ := fun t ω =>
    (taggedMarkedJumpMeasure (e ω) (s ω) (U ω)
      {z : ℝ≥0 × Set.Ioi (0 : ℝ) × Sign |
        z.1 ≤ t ∧ -Real.log (r : ℝ) ≤ (z.2.1 : ℝ) ∧
          (z.2.1 : ℝ) ≤ -Real.log (1 - (r : ℝ)) ∧
          z.2.2 = Sign.minus}).toReal
  let X' : ℝ≥0 → Ω → ℝ := fun t ω => (Y t ω).1
  let C' : ℝ≥0 → Ω → ℝ := fun t ω => (Y t ω).2
  have hEq' : ∀ᵐ ω ∂P, ∀ t, (X' t ω, C' t ω) = (X t ω, C t ω) := by
    filter_upwards [hEq] with ω hω
    intro t
    exact hω t
  have hRint : ∀ j n, Integrable (dyadicExpIncrementFactor X C j
      (kappaStar ⟨p, hp0, hp1⟩ γ r) (γ : ℝ) n) P := by
    intro j n
    simpa [X, C] using integrable_t134DyadicExpIncrementFactor_of_gates
      P p hp0 hp1 e s U he_meas he hs hes hU hU_ind r γ
      h119 h120 h124 h125 j n
  have hMInt : ∀ j n, Integrable (dyadicExpIncrementProduct X C j
      (kappaStar ⟨p, hp0, hp1⟩ γ r) (γ : ℝ) n) P := by
    intro j n
    simpa [X, C] using integrable_t134DyadicExpIncrementProduct_of_gates
      P p hp0 hp1 e s U he_meas he hs hes hU hU_ind r γ
      h119 h120 h124 h125 j n
  have hMoment : ∀ j, ∫ z, Real.exp
      (kappaStar ⟨p, hp0, hp1⟩ γ r * z.1 + (γ : ℝ) * z.2) ∂
        (P.map (fun ω => (X ((1 : ℝ≥0) / (2 : ℝ≥0) ^ j) ω,
          C ((1 : ℝ≥0) / (2 : ℝ≥0) ^ j) ω))) ≤ 1 := by
    intro j
    exact t134DyadicExpIncrementMoment_le_one_of_gates
      P p hp0 hp1 e s U he_meas he hs hes hU hU_ind r γ
      h116 h119 h120 h124 h125 j
  have htransfer := dyadicIntegrabilityMoment_transfer_of_uniform_ae_eq
    P X C X' C' hEq' (kappaStar ⟨p, hp0, hp1⟩ γ r) (γ : ℝ)
    hRint hMInt hMoment
  rcases htransfer with ⟨hRint', hMInt', hMoment'⟩
  exact ⟨Y, hEq, hzero, hXC, hDstrong, hreg, hRint', hMInt', hMoment'⟩

end LISPowerLaw.Proofs.BalancedPoisson

end
