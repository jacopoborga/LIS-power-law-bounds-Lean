module
public import LISPowerLaw.Proofs.TaggedLaw.AssemblyComparison
public import LISPowerLaw.Proofs.TaggedLaw.AssemblyRegularity
public import LISPowerLaw.Proofs.PoissonRM.Moments
public import LISPowerLaw.Proofs.Lamperti.XiOfLamperti
public import LISPowerLaw.Proofs.Lamperti.ClockProperties

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- The killed tagged half-exponential and the comparison subordinator have the same law. -/
theorem taggedKilledProcess_halfExp_law_subordinator
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (η : ℝ≥0 → Ω' → ℝ) (hη : IsSubordinatorLM η P' levyMeasureTagged)
    (hηm : ∀ t, Measurable (η t)) (t : ℝ≥0) :
    P.map (fun ω => (Subordinator.halfExp
      ((taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) t).toENNReal)).toReal) =
    P'.map (fun ω => Real.exp (-η t ω / 2)) := by
  let U₀ := hU.aemeasurable.mk U
  let Y : Ω → ℝ := fun ω => (Subordinator.halfExp
    ((taggedLampertiXi (e ω) (U₀ ω) t).toENNReal)).toReal
  let V : Ω' → ℝ := fun ω => Real.exp (-η t ω / 2)
  have hU₀meas : Measurable U₀ := hU.aemeasurable.measurable_mk
  have hYmeas : Measurable Y := by
    dsimp [Y, U₀]
    exact ENNReal.measurable_toReal.comp
      (Subordinator.halfExp_measurable.comp
        ((measurable_taggedLampertiXi_toENNReal e _ he_meas hU₀meas) t))
  have hVmeas : Measurable V := by
    dsimp [V]
    fun_prop
  have hYrange (ω : Ω) : Y ω ∈ Set.Icc (0 : ℝ) 1 := by
    exact taggedKilledProcess_halfExp_toReal_mem_Icc e U₀ t ω
  have hVrange : ∀ᵐ ω ∂P', V ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [taggedLevySubordinator_halfExp_mem_Icc hη t] with ω hω
    simpa [V, div_eq_mul_inv] using hω
  have hmoment : ∀ j : ℕ, ∫ y, y ^ j ∂P.map Y = ∫ y, y ^ j ∂P'.map V := by
    intro j
    calc
      ∫ y, y ^ j ∂P.map Y = ∫ ω, Y ω ^ j ∂P := by
        exact integral_map hYmeas.aemeasurable
          (show AEStronglyMeasurable (fun y : ℝ => y ^ j) (P.map Y) by fun_prop)
      _ = ∫ ω, V ω ^ j ∂P' := by
        exact taggedKilledProcess_realMoments_eq_subordinator
          P e U he_meas he hU hU_ind P' η hη hηm j t
      _ = ∫ y, y ^ j ∂P'.map V := by
        symm
        exact integral_map hVmeas.aemeasurable
          (show AEStronglyMeasurable (fun y : ℝ => y ^ j) (P'.map V) by fun_prop)
  have hsupportY : (P.map Y) (Set.Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hYmeas.aemeasurable
      (MeasurableSet.compl measurableSet_Icc)]
    apply (measure_eq_zero_iff_ae_notMem).2
    filter_upwards [] with ω
    change Y ω ∉ (Set.Icc 0 1)ᶜ
    simpa only [Set.mem_compl_iff, not_not] using hYrange ω
  have hsupportV : (P'.map V) (Set.Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hVmeas.aemeasurable
      (MeasurableSet.compl measurableSet_Icc)]
    apply (measure_eq_zero_iff_ae_notMem).2
    filter_upwards [hVrange] with ω hω
    change V ω ∉ (Set.Icc 0 1)ᶜ
    simpa only [Set.mem_compl_iff, not_not] using hω
  have hlaw : P.map Y = P'.map V :=
    PoissonRM.measure_eq_of_moments_eq hsupportY hsupportV hmoment
  simpa only [Y, V, U₀] using hlaw

/-- The moment-determined law excludes killing at each fixed time. -/
theorem ae_taggedLampertiXi_finite_at
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, taggedLampertiXi (e ω) (U ω) t ≠ ⊤ := by
  let U₀ := hU.aemeasurable.mk U
  have hU₀eq : U =ᵐ[P] U₀ := hU.aemeasurable.ae_eq_mk
  have hU₀law : HasLaw U₀ (volume : Measure I) P := hU.congr hU₀eq.symm
  have hU₀ind : IndepFun (fun ω r => e ω r) U₀ P :=
    hU_ind.congr Filter.EventuallyEq.rfl hU₀eq
  obtain ⟨Ω', mΩ', P', η, hηmeas, hη⟩ := exists_taggedLevySubordinator
  let Y : Ω → ℝ := fun ω => (Subordinator.halfExp
    ((taggedLampertiXi (e ω) (U₀ ω) t).toENNReal)).toReal
  let V : Ω' → ℝ := fun ω => Real.exp (-η t ω / 2)
  have hYmeas : Measurable Y := by
    dsimp [Y]
    exact ENNReal.measurable_toReal.comp
      (Subordinator.halfExp_measurable.comp
        ((measurable_taggedLampertiXi_toENNReal e U₀ he_meas
          hU.aemeasurable.measurable_mk) t))
  have hVmeas : Measurable V := by
    dsimp [V]
    fun_prop
  have hYzero : P {ω | Y ω = 0} = 0 := by
    have hlaw := @taggedKilledProcess_halfExp_law_subordinator
      Ω _ P inferInstance e U he_meas he hU hU_ind Ω' mΩ' P' hη.1 η hη hηmeas t
    have hmap : P.map Y = P'.map V := by
      simpa only [Y, V, U₀] using hlaw
    calc
      P {ω | Y ω = 0} = (P.map Y) {0} := by
        symm
        exact Measure.map_apply_of_aemeasurable hYmeas.aemeasurable
          (measurableSet_singleton 0)
      _ = (P'.map V) {0} := by rw [hmap]
      _ = P' {ω | V ω = 0} := Measure.map_apply_of_aemeasurable
        hVmeas.aemeasurable (measurableSet_singleton 0)
      _ = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [] with ω
        simp [V, Real.exp_ne_zero]
  have hYne : ∀ᵐ ω ∂P, Y ω ≠ 0 := by
    apply (ae_iff).2
    simpa only [ne_eq, not_not] using hYzero
  have hU₀eq' : U₀ =ᵐ[P] U := hU₀eq.symm
  filter_upwards [hYne, hU₀eq'] with ω hy hu
  have hhalf : Subordinator.halfExp
      ((taggedLampertiXi (e ω) (U₀ ω) t).toENNReal) ≠ 0 := by
    intro h
    apply hy
    dsimp [Y]
    rw [h]
    simp
  have hnotTop : taggedLampertiXi (e ω) (U₀ ω) t ≠ ⊤ := by
    intro h
    apply hhalf
    simp [Subordinator.halfExp, h]
  simpa [hu] using hnotTop

/-- Monotonicity promotes fixed-time finiteness to finiteness of the whole tagged path. -/
theorem ae_taggedLampertiXi_finite_all
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, taggedLampertiXi (e ω) (U ω) t ≠ ⊤ := by
  let U₀ := hU.aemeasurable.mk U
  obtain ⟨X, _hXm, hX0, ⟨_hmarkov, hX⟩⟩ :=
    taggedKilledProcess_markovDecomposition P e U he_meas he hU hU_ind
  have hinteger : ∀ n : ℕ, ∀ᵐ ω ∂P,
      taggedLampertiXi (e ω) (U₀ ω) (n : ℝ≥0) ≠ ⊤ := by
    intro n
    filter_upwards [ae_taggedLampertiXi_finite_at P e U he_meas he hU hU_ind n,
      hU.aemeasurable.ae_eq_mk] with ω hfinite hu
    simpa [U₀, hu] using hfinite
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ,
      taggedLampertiXi (e ω) (U₀ ω) (n : ℝ≥0) ≠ ⊤ := by
    rw [ae_all_iff]
    exact hinteger
  have hpath : ∀ᵐ ω ∂P, Monotone (fun t : ℝ≥0 => X t ω) := by
    filter_upwards [hX0] with ω hω
    exact hω.2
  filter_upwards [hall, hpath, hU.aemeasurable.ae_eq_mk] with ω hωint hωmono hu
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
  have hle : t ≤ (n : ℝ≥0) := by exact_mod_cast le_of_lt hn
  have hXn : X (n : ℝ≥0) ω ≠ ⊤ := by
    rw [hX]
    rw [EReal.toENNReal_ne_top_iff]
    exact hωint n
  have hXt : X t ω ≠ ⊤ := by
    intro ht
    apply hXn
    exact top_le_iff.mp (by simpa [ht] using hωmono hle)
  have hXt' : (taggedLampertiXi (e ω) (U₀ ω) t).toENNReal ≠ ⊤ := by
    rw [hX] at hXt
    simpa [U₀] using hXt
  simpa [U₀, hu] using hXt'

/-- The compact-support law comparison gives the full real Laplace transform, not only
the half-integer values used to determine that law. -/
theorem taggedKilledProcess_laplace_eq_subordinator
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (η : ℝ≥0 → Ω' → ℝ) (hη : IsSubordinatorLM η P' levyMeasureTagged)
    (hηm : ∀ t, Measurable (η t)) (t : ℝ≥0) (q : ℝ) (_hq : 0 ≤ q) :
    ∫ ω, Real.exp (-q * (taggedLampertiXi (e ω)
      (hU.aemeasurable.mk U ω) t).toReal) ∂P =
    ∫ ω, Real.exp (-q * η t ω) ∂P' := by
  let U₀ := hU.aemeasurable.mk U
  let Y : Ω → ℝ := fun ω => (Subordinator.halfExp
    ((taggedLampertiXi (e ω) (U₀ ω) t).toENNReal)).toReal
  let V : Ω' → ℝ := fun ω => Real.exp (-η t ω / 2)
  let f : ℝ → ℝ := fun y => y ^ (2 * q)
  have hU₀meas : Measurable U₀ := hU.aemeasurable.measurable_mk
  have hYmeas : Measurable Y := by
    dsimp [Y, U₀]
    exact ENNReal.measurable_toReal.comp
      (Subordinator.halfExp_measurable.comp
        ((measurable_taggedLampertiXi_toENNReal e _ he_meas hU₀meas) t))
  have hVmeas : Measurable V := by
    dsimp [V]
    fun_prop
  have hf : Measurable f := by
    dsimp [f]
    fun_prop
  have hlaw := taggedKilledProcess_halfExp_law_subordinator
    P e U he_meas he hU hU_ind P' η hη hηm t
  have hfinite : ∀ᵐ ω ∂P, taggedLampertiXi (e ω) (U₀ ω) t ≠ ⊤ := by
    filter_upwards [ae_taggedLampertiXi_finite_at P e U he_meas he hU hU_ind t,
      hU.aemeasurable.ae_eq_mk] with ω hω hu
    simpa [U₀, hu] using hω
  have hpath : ∀ᵐ ω ∂P,
      Lamperti.IsLampertiPath (taggedFragmentLength (e ω) (U₀ ω)) (e ω (U₀ ω)) := by
    exact ae_isLampertiPath_taggedFragmentLength P e U₀ he_meas he
      (hU.congr hU.aemeasurable.ae_eq_mk.symm)
  have hYexp : ∀ᵐ ω ∂P, f (Y ω) = Real.exp (-q *
      (taggedLampertiXi (e ω) (U₀ ω) t).toReal) := by
    filter_upwards [hfinite, hpath] with ω hfin hF
    let ξ := taggedLampertiXi (e ω) (U₀ ω) t
    have hxi : ξ = Lamperti.xiOf (taggedFragmentLength (e ω) (U₀ ω)) t := rfl
    have hξnonneg : 0 ≤ ξ.toReal := by
      rw [hxi]
      exact EReal.toReal_nonneg (Lamperti.xiOf_nonneg hF t)
    have hYeq : Y ω = Real.exp (-ξ.toReal / 2) := by
      dsimp [Y, ξ]
      rw [EReal.toENNReal_of_ne_top hfin]
      rw [Subordinator.halfExp]
      rw [ite_eq_right (ne_of_lt ENNReal.ofReal_lt_top)]
      rw [ENNReal.toReal_ofReal hξnonneg]
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    rw [hYeq]
    dsimp [f]
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  have hVpow : ∀ ω, f (V ω) = Real.exp (-q * η t ω) := by
    intro ω
    dsimp [f, V]
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  calc
    ∫ ω, Real.exp (-q * (taggedLampertiXi (e ω) (U₀ ω) t).toReal) ∂P =
        ∫ ω, f (Y ω) ∂P := by
      apply integral_congr_ae
      filter_upwards [hYexp] with ω hω
      exact hω.symm
    _ = ∫ y, f y ∂P.map Y := by
      symm
      exact integral_map hYmeas.aemeasurable (hf.aestronglyMeasurable)
    _ = ∫ y, f y ∂P'.map V := by rw [hlaw]
    _ = ∫ ω, f (V ω) ∂P' :=
      integral_map hVmeas.aemeasurable hf.aestronglyMeasurable
    _ = ∫ ω, Real.exp (-q * η t ω) ∂P' := by
      apply integral_congr_ae
      filter_upwards [] with ω
      exact hVpow ω

/-- Almost surely the inverse Lamperti clock is finite before extinction and reconstructs
the tagged fragment length. -/
theorem ae_taggedLampertiXi_timeChange_reconstruction
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P) :
    ∀ᵐ ω ∂P, ∀ h : ℝ, ∀ hh : 0 ≤ h, h < e ω (U ω) →
      lampertiTimeChange (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
        ⟨h, hh⟩ ≠ ⊤ ∧
      taggedFragmentLength (e ω) (U ω) h =
        Real.exp (-(taggedLampertiXi (e ω) (U ω)
          (lampertiTimeChange (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
            ⟨h, hh⟩).toNNReal).toReal) := by
  have hfinite := ae_taggedLampertiXi_finite_all P e U he_meas he hU hU_ind
  have hpath := ae_isLampertiPath_taggedFragmentLength P e U he_meas he hU
  filter_upwards [hfinite, hpath] with ω hfiniteω hF
  have hxi : taggedLampertiXi (e ω) (U ω) =
      Lamperti.xiOf (fun r => taggedFragmentLength (e ω) (U ω) r) := rfl
  have hclock : ∀ h : Set.Ici (0 : ℝ),
      taggedLampertiClock (e ω) (U ω) h =
        Lamperti.clockOf (fun r => taggedFragmentLength (e ω) (U ω) r) h := by
    intro h
    rfl
  intro h hh hH
  have hrec := Lamperti.xiOf_lamperti hF
    (fun u => by simpa only [hxi] using hfiniteω u) h hh hH
  have htime : lampertiTimeChange
      (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal) ⟨h, hh⟩ =
      taggedLampertiClock (e ω) (U ω) ⟨h, hh⟩ := by
    dsimp [lampertiTimeChange]
    rw [hxi]
    rw [hclock]
    exact hrec.1
  have hclockfinite := (Lamperti.clockOf_strictMonoOn hF).1 h hh hH
  constructor
  · rw [htime]
    exact hclockfinite
  · rw [htime, hxi, hclock]
    exact hrec.2

/-- The real tagged Lamperti paths start at zero, are nondecreasing, and are right-continuous. -/
theorem ae_taggedLampertiXi_real_path_properties
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P) (hU_ind : IndepFun (fun ω t => e ω t) U P) :
    ∀ᵐ ω ∂P,
      (fun t => (taggedLampertiXi (e ω) (U ω) t).toReal) 0 = 0 ∧
      Monotone (fun t => (taggedLampertiXi (e ω) (U ω) t).toReal) ∧
      ∀ u, ContinuousWithinAt (fun t => (taggedLampertiXi (e ω) (U ω) t).toReal)
        (Set.Ici u) u := by
  let U₀ := hU.aemeasurable.mk U
  have hfinite := ae_taggedLampertiXi_finite_all P e U he_meas he hU hU_ind
  have hpath := ae_isLampertiPath_taggedFragmentLength P e U₀ he_meas he
    (hU.congr hU.aemeasurable.ae_eq_mk.symm)
  filter_upwards [hfinite, hpath, hU.aemeasurable.ae_eq_mk] with ω hfin hF hu
  have hxi : taggedLampertiXi (e ω) (U₀ ω) =
      Lamperti.xiOf (fun r => taggedFragmentLength (e ω) (U₀ ω) r) := rfl
  have hxiPath := Lamperti.xiOf_path hF
  have hxiNonneg : ∀ t, 0 ≤ Lamperti.xiOf
      (fun r => taggedFragmentLength (e ω) (U₀ ω) r) t :=
    fun t => Lamperti.xiOf_nonneg hF t
  have hxiFinite : ∀ t, Lamperti.xiOf
      (fun r => taggedFragmentLength (e ω) (U₀ ω) r) t ≠ ⊤ := by
    intro t
    apply (EReal.toENNReal_ne_top_iff).mp
    rw [← hxi]
    simpa [U₀, hu] using hfin t
  have hxiBot : ∀ t, Lamperti.xiOf
      (fun r => taggedFragmentLength (e ω) (U₀ ω) r) t ≠ ⊥ := by
    intro t
    exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hxiNonneg t))
  have hmon : Monotone (fun t =>
      (Lamperti.xiOf (fun r => taggedFragmentLength (e ω) (U₀ ω) r) t).toReal) := by
    intro s t hst
    exact EReal.toReal_le_toReal (hxiPath.2.1 hst) (hxiBot s) (hxiFinite t)
  have hcont : ∀ u, ContinuousWithinAt (fun t =>
      (Lamperti.xiOf (fun r => taggedFragmentLength (e ω) (U₀ ω) r) t).toReal)
        (Set.Ici u) u := by
    intro u
    have hmap : Set.MapsTo
        (Lamperti.xiOf (fun r => taggedFragmentLength (e ω) (U₀ ω) r))
        (Set.Ici u) ({⊥, ⊤}ᶜ : Set EReal) := by
      intro t ht
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact not_or.mpr ⟨hxiBot t, hxiFinite t⟩
    have huRange : Lamperti.xiOf
        (fun r => taggedFragmentLength (e ω) (U₀ ω) r) u ∈ ({⊥, ⊤}ᶜ : Set EReal) := by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact not_or.mpr ⟨hxiBot u, hxiFinite u⟩
    exact (EReal.continuousOn_toReal.continuousWithinAt huRange).comp
      (hxiPath.2.2.1 u) hmap
  constructor
  · rw [hu, hxi]
    simpa using congrArg EReal.toReal hxiPath.1
  · constructor
    · rw [hu, hxi]
      exact hmon
    · rw [hu, hxi]
      exact hcont

end LISPowerLaw.Proofs.TaggedLaw

end
