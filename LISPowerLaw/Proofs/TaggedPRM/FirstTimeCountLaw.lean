module

public import LISPowerLaw.Proofs.TaggedPRM.CountZeroProbability
public import LISPowerLaw.Proofs.TaggedPRM.KillingMass
public import LISPowerLaw.Proofs.TaggedPRM.KillingMap
public import LISPowerLaw.Proofs.PoissonTime.Slab
public import LISPowerLaw.Proofs.TaggedJumps.T120MarkedPRM

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror LISPowerLaw.Proofs.TaggedJumps
open scoped unitInterval ENNReal NNReal

/-- The tagged killing marks have the total killing Lévy mass. -/
theorem taggedKilling_mark_mass (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p))
      {z | Real.log 2 < (z.1 : ℝ) ∧ z.2 = Sign.minus} =
      levyMeasureKilling ⟨p, hp0, hp1⟩ Set.univ := by
  let K : Set (Set.Ioi (0 : ℝ) × Sign) :=
    {z | Real.log 2 < (z.1 : ℝ) ∧ z.2 = Sign.minus}
  have hmap := map_restrict_killing p hp0 hp1
  have hpre : (fun z : Set.Ioi (0 : ℝ) × Sign => z.1) ⁻¹'
      (Set.univ : Set (Set.Ioi (0 : ℝ))) = Set.univ := by
    ext z
    simp
  rw [← hmap]
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
  rw [hpre]
  rw [Measure.restrict_apply MeasurableSet.univ]
  simp

/-- The killing count up to time `t` is zero with the Poisson exponential probability. -/
theorem taggedKilling_count_zero_probability
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign))
    (hN : IsLaplacePRM N P
      (lebesgueNNRealM.prod
        (levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p))))
    (t : ℝ≥0) :
    P {ω | N ω {z | z.1 ≤ t ∧ Real.log 2 < (z.2.1 : ℝ) ∧ z.2.2 = Sign.minus} = 0} =
      ENNReal.ofReal (Real.exp
        (-(2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)) * (t : ℝ))) := by
  let K : Set (Set.Ioi (0 : ℝ) × Sign) :=
    {z | Real.log 2 < (z.1 : ℝ) ∧ z.2 = Sign.minus}
  let B : Set (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign) :=
    {z | z.1 ≤ t ∧ z.2 ∈ K}
  have hK : MeasurableSet K :=
    (measurableSet_lt measurable_const measurable_subtypeVal).prod
      (measurableSet_singleton Sign.minus)
  have hB : MeasurableSet B :=
    (measurableSet_le measurable_fst measurable_const).inter (hK.preimage measurable_snd)
  have hBprod : B = Set.Iic t ×ˢ K := by
    ext z
    rcases z with ⟨u, y⟩
    rfl
  have hμB :
      (lebesgueNNRealM.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p))) B =
      ENNReal.ofNNReal t *
        levyMeasureKilling ⟨p, hp0, hp1⟩ Set.univ := by
    rw [hBprod, Measure.prod_prod, LISPowerLaw.Proofs.PoissonTime.lebesgueNNRealM_Iic,
      taggedKilling_mark_mass p hp0 hp1]
  have hfinite :
      (lebesgueNNRealM.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p))) B ≠ ⊤ := by
    rw [hμB, levyMeasureKilling_univ]
    finiteness
  have hzero := IsLaplacePRM.prob_count_eq_zero hN hB hfinite
  rw [hμB, levyMeasureKilling_univ] at hzero
  convert hzero using 1
  congr 2
  simp only [ENNReal.toReal_mul]
  have hrate : 0 ≤ 2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi) := by
    positivity
  rw [ENNReal.toReal_ofReal hrate]
  simp only [ENNReal.coe_toReal]
  ring

/-- Counts in right time slabs shrinking to `t` vanish in probability for the killing PRM. -/
theorem taggedKilling_shrinking_slab_counts_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (N : Ω → Measure (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign))
    (hN : IsLaplacePRM N P
      (lebesgueNNRealM.prod
        (levyMeasureTagged.prod (bernoulliMeasure Sign.plus Sign.minus p))))
    (t : ℝ≥0) :
    Tendsto (fun n : ℕ => P {ω | N ω
      {z | t < z.1 ∧ z.1 ≤ t + ((n + 1 : ℝ≥0)⁻¹) ∧
        Real.log 2 < (z.2.1 : ℝ) ∧ z.2.2 = Sign.minus} ≠ 0}) atTop (𝓝 0) := by
  let K : Set (Set.Ioi (0 : ℝ) × Sign) :=
    {z | Real.log 2 < (z.1 : ℝ) ∧ z.2 = Sign.minus}
  let δ : ℕ → ℝ≥0 := fun n => ((n + 1 : ℝ≥0)⁻¹)
  let B : ℕ → Set (ℝ≥0 × Set.Ioi (0 : ℝ) × Sign) := fun n =>
    {z | t < z.1 ∧ z.1 ≤ t + δ n ∧ z.2 ∈ K}
  have hK : MeasurableSet K :=
    (measurableSet_lt measurable_const measurable_subtypeVal).prod
      (measurableSet_singleton Sign.minus)
  have hδpos (n : ℕ) : 0 < δ n := by
    positivity
  have hBmeas (n : ℕ) : MeasurableSet (B n) := by
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        (hK.preimage measurable_snd))
  have hμ (n : ℕ) :
      (lebesgueNNRealM.prod (levyMeasureTagged.prod
        (bernoulliMeasure Sign.plus Sign.minus p))) (B n) =
      ENNReal.ofNNReal (δ n) *
        levyMeasureKilling ⟨p, hp0, hp1⟩ Set.univ := by
    have hBprod : B n = Set.Ioc t (t + δ n) ×ˢ K := by
      ext z
      rcases z with ⟨u, y⟩
      simp [B, K, Set.mem_Ioc, and_assoc, and_left_comm, and_comm]
    rw [hBprod, Measure.prod_prod,
      LISPowerLaw.Proofs.PoissonTime.lebesgueNNRealM_Ioc t (t + δ n)
        (le_add_of_nonneg_right (by positivity)),
      taggedKilling_mark_mass p hp0 hp1]
    simp [δ]
  have hprob (n : ℕ) : P {ω | N ω (B n) ≠ 0} =
      ENNReal.ofReal (1 - Real.exp
        (-(2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)) * (δ n : ℝ))) := by
    have hfinite :
        (lebesgueNNRealM.prod (levyMeasureTagged.prod
          (bernoulliMeasure Sign.plus Sign.minus p))) (B n) ≠ ⊤ := by
      rw [hμ n, levyMeasureKilling_univ]
      finiteness
    have hcount := IsLaplacePRM.prob_count_ne_zero hN (hBmeas n) hfinite
    rw [hμ n, levyMeasureKilling_univ] at hcount
    have hrate : 0 ≤ 2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi) := by positivity
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal hrate] at hcount
    calc
      P {ω | N ω (B n) ≠ 0} =
          1 - ENNReal.ofReal (Real.exp
            (-(2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)) * (δ n : ℝ))) := by
        simpa [mul_comm] using hcount
      _ = ENNReal.ofReal (1 - Real.exp
          (-(2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)) * (δ n : ℝ))) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.exp_nonneg _)]
  have hδreal : Tendsto (fun n : ℕ => (δ n : ℝ)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num))
        tendsto_natCast_atTop_atTop
    have hinv := tendsto_inv_atTop_zero.comp hnat
    change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)
    exact hinv
  have hrate : 0 ≤ 2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi) := by positivity
  have hexp : Tendsto (fun n : ℕ => Real.exp
      (-(2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)) * (δ n : ℝ))) atTop (𝓝 1) := by
    have harg : Tendsto (fun n : ℕ =>
        -(2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)) * (δ n : ℝ)) atTop (𝓝 0) := by
      simpa using hδreal.const_mul (-(2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)))
    convert (Real.continuous_exp.tendsto 0).comp harg using 1
    · funext n
      rfl
    · simp
  have hreal : Tendsto (fun n : ℕ => 1 - Real.exp
      (-(2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)) * (δ n : ℝ))) atTop (𝓝 0) := by
    simpa using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hexp
  have hout : Tendsto (fun n : ℕ => ENNReal.ofReal
      (1 - Real.exp (-(2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)) * (δ n : ℝ))) ) atTop
      (𝓝 (ENNReal.ofReal 0)) := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  simpa [B, K, δ, ENNReal.ofReal_zero] using
    hout.congr' (Eventually.of_forall fun n => (hprob n).symm)

end LISPowerLaw.Proofs.TaggedPRM

end
