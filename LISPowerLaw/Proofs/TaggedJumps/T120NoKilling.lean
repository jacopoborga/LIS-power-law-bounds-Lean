module
public import LISPowerLaw.Proofs.TaggedLaw.AssemblyMoments
public import LISPowerLaw.Proofs.TaggedLaw.AssemblyRegularity
public import LISPowerLaw.Proofs.PoissonRM.Moments
public import LISPowerLaw.Proofs.TaggedPRM.Subordinator
public import LISPowerLaw.Proofs.TaggedPRM.PhiGamma
public import LISPowerLaw.Proofs.Subordinator.SubordinatorSkeleton
public import LISPowerLaw.Proofs.Subordinator.JumpMeasureMeasurability

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedJumps

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror LISPowerLaw.Proofs.Lamperti
open scoped unitInterval ENNReal NNReal

/-- PTS supplies a comparison subordinator for the tagged Lévy measure. -/
theorem exists_taggedLevySubordinator_local :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
      (η : ℝ≥0 → Ω' → ℝ),
      (∀ t, AEMeasurable (η t) P') ∧ IsSubordinatorLM η P' levyMeasureTagged := by
  obtain ⟨Ω', mΩ', P', η, hP', hSub⟩ := TaggedPRM.taggedSubordinator_nonempty
  have hη : IsSubordinatorLM η P' levyMeasureTagged := by
    exact Iff.rfl.mp hSub
  exact ⟨Ω', mΩ', P', η,
    fun t => LISPowerLaw.Proofs.Subordinator.IsSubordinatorLM.aemeasurable_eval hη t, hη⟩

/-- The comparator has the tagged Lévy Laplace exponent. -/
theorem taggedLevySubordinator_laplace_local
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : ℝ≥0 → Ω → ℝ} (hη : IsSubordinatorLM η P levyMeasureTagged)
    (t : ℝ≥0) (j : ℕ) :
    ∫ ω, Real.exp (-((j : ℝ) / 2) * η t ω) ∂P =
      Real.exp (-(t : ℝ) * PhiGamma ⟨(j : ℝ) / 2, by
        apply Set.mem_Ioi.mpr
        have hj0 : 0 ≤ (j : ℝ) / 2 := by positivity
        linarith⟩) := by
  let q : Set.Ioi (-(1 / 2 : ℝ)) := ⟨(j : ℝ) / 2, by
    have hj0 : 0 ≤ (j : ℝ) / 2 := by positivity
    have hneg : (-(1 / 2 : ℝ)) < 0 := by norm_num
    exact lt_of_lt_of_le hneg hj0⟩
  have hLap := (hη.2.2.2.2 t ((j : ℝ) / 2) (by positivity)).2.2
  rw [TaggedPRM.phiGamma_eq_levyMeasureTagged q]
  calc
    _ = Real.exp (-(t : ℝ) *
        ∫ x : Set.Ioi (0 : ℝ), 1 - Real.exp (-((j : ℝ) / 2) * (x : ℝ))
          ∂levyMeasureTagged) := hLap
    _ = Real.exp (-(t : ℝ) *
        ∫ x : Set.Ioi (0 : ℝ), 1 - Real.exp (-((q : ℝ) * (x : ℝ)))
          ∂levyMeasureTagged) := by
      congr 2
      apply integral_congr_ae
      filter_upwards [] with x
      congr 2
      simp only [q]
      ring_nf

/-- The killed Lamperti moments have the gamma Laplace exponent. -/
theorem taggedKilledProcess_halfExp_moment_phiGamma_local
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P)
    (j : ℕ) (hj : 1 ≤ j) (t : ℝ≥0) :
    ∫⁻ ω, Subordinator.halfExp
      ((taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) t).toENNReal) ^ j ∂P =
      ENNReal.ofReal (Real.exp (-(t : ℝ) * PhiGamma ⟨(j : ℝ) / 2, by
        apply Set.mem_Ioi.mpr
        have hj0 : 0 ≤ (j : ℝ) / 2 := by positivity
        linarith⟩)) := by
  let M : ℝ≥0∞ := ∫⁻ ω, Subordinator.halfExp
    ((taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) 1).toENNReal) ^ j ∂P
  have htime := TaggedLaw.taggedKilledProcess_halfExp_moment_rpow
    P e U he_meas he hU hU_ind j t
  have hlog := TaggedLaw.taggedKilledProcess_logMoment_eq_phiGamma
    P e U he_meas he hU hU_ind j hj
  have hpos : 0 < M := TaggedLaw.taggedKilledProcess_halfExp_moment_pos
    P e U he_meas he hU hU_ind j
  have hle : M ≤ 1 := by
    obtain ⟨X, _hXm, _hX0, ⟨hmarkov, hX⟩⟩ :=
      TaggedLaw.taggedKilledProcess_markovDecomposition P e U he_meas he hU hU_ind
    have h := Subordinator.killedMarkov_moment_le_one (P := P) X 1 j
    rw [hX] at h
    simpa only [M] using h
  have htop : M ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)
  have hrealPos : 0 < M.toReal := ENNReal.toReal_pos hpos.ne' htop
  have hlog' : -Real.log M.toReal = PhiGamma ⟨(j : ℝ) / 2, by
      apply Set.mem_Ioi.mpr
      have hj0 : 0 ≤ (j : ℝ) / 2 := by positivity
      linarith⟩ := by simpa only [M] using hlog
  have hM : M = ENNReal.ofReal (Real.exp (-PhiGamma ⟨(j : ℝ) / 2, by
      apply Set.mem_Ioi.mpr
      have hj0 : 0 ≤ (j : ℝ) / 2 := by positivity
      linarith⟩)) := by
    rw [← ENNReal.ofReal_toReal htop]
    congr 1
    calc
      M.toReal = Real.exp (Real.log M.toReal) := (Real.exp_log hrealPos).symm
      _ = Real.exp (-PhiGamma ⟨(j : ℝ) / 2, by
          apply Set.mem_Ioi.mpr
          have hj0 : 0 ≤ (j : ℝ) / 2 := by positivity
          linarith⟩) := by
        congr 1
        linarith [hlog']
  calc
    _ = M ^ (t : ℝ) := by simpa only [M] using htime
    _ = ENNReal.ofReal (Real.exp (-PhiGamma ⟨(j : ℝ) / 2, by
        apply Set.mem_Ioi.mpr
        have hj0 : 0 ≤ (j : ℝ) / 2 := by positivity
        linarith⟩) ^ (t : ℝ)) := by
      rw [hM, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _)]
    _ = ENNReal.ofReal (Real.exp (-(t : ℝ) * PhiGamma ⟨(j : ℝ) / 2, by
        apply Set.mem_Ioi.mpr
        have hj0 : 0 ≤ (j : ℝ) / 2 := by positivity
        linarith⟩)) := by
      congr 1
      rw [Real.rpow_def_of_pos (Real.exp_pos _)]
      simp only [Real.log_exp]
      ring_nf

/-- All killed-process moments match the comparator Laplace moments. -/
theorem taggedKilledProcess_allMoments_eq_subordinator_laplace_local
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (η : ℝ≥0 → Ω' → ℝ) (hη : IsSubordinatorLM η P' levyMeasureTagged)
    (j : ℕ) (t : ℝ≥0) :
    ∫⁻ ω, Subordinator.halfExp
      ((taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) t).toENNReal) ^ j ∂P =
      ENNReal.ofReal (∫ ω, Real.exp (-((j : ℝ) / 2) * η t ω) ∂P') := by
  by_cases hj : j = 0
  · subst j
    simp
  · have hj : 1 ≤ j := by omega
    rw [taggedKilledProcess_halfExp_moment_phiGamma_local
      P e U he_meas he hU hU_ind j hj t,
      taggedLevySubordinator_laplace_local hη t j]

set_option linter.style.haveILetI false in
/-- Integer moments of the killed Lamperti transform rule out killing at every fixed time. -/
theorem ae_taggedLampertiXi_finite_at
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, taggedLampertiXi (e ω) (U ω) t ≠ ⊤ := by
  let U₀ := hU.aemeasurable.mk U
  have hU₀eq : U =ᵐ[P] U₀ := hU.aemeasurable.ae_eq_mk
  have hU₀law : HasLaw U₀ (volume : Measure I) P := hU.congr hU₀eq.symm
  have hU₀meas : Measurable U₀ := hU.aemeasurable.measurable_mk
  have hU₀ind : IndepFun (fun ω r => e ω r) U₀ P :=
    hU_ind.congr Filter.EventuallyEq.rfl hU₀eq
  obtain ⟨Ω', mΩ', P', η, hηmeas, hη⟩ :=
    exists_taggedLevySubordinator_local
  letI : IsProbabilityMeasure P' := hη.1
  let Y : Ω → ℝ := fun ω =>
    (Subordinator.halfExp
      ((taggedLampertiXi (e ω) (U₀ ω) t).toENNReal)).toReal
  let V : Ω' → ℝ := fun ω => Real.exp (-(1 / 2 : ℝ) * η t ω)
  have hYmeas : Measurable Y := by
    dsimp [Y]
    exact ENNReal.measurable_toReal.comp
      (Subordinator.halfExp_measurable.comp
        ((LISPowerLaw.Proofs.TaggedLaw.measurable_taggedLampertiXi_toENNReal
          e U₀ he_meas hU₀meas) t))
  have hVmeas : AEMeasurable V P' := by
    dsimp [V]
    exact Real.measurable_exp.comp_aemeasurable ((hηmeas t).const_mul (-(1 / 2 : ℝ)))
  have hYrange : ∀ ω, Y ω ∈ Set.Icc 0 1 := by
    intro ω
    constructor
    · exact ENNReal.toReal_nonneg
    · exact ENNReal.toReal_mono ENNReal.one_ne_top (Subordinator.halfExp_le_one _)
  have hVrange : ∀ᵐ ω ∂P', V ω ∈ Set.Icc 0 1 := by
    filter_upwards [hη.2.1] with ω hω
    obtain ⟨hzero, hmono, _⟩ := hω
    have hnonneg : 0 ≤ η t ω := by
      have := hmono (show (0 : ℝ≥0) ≤ t from bot_le)
      change η 0 ω ≤ η t ω at this
      rw [hzero] at this
      exact this
    constructor
    · positivity
    · apply Real.exp_le_one_iff.mpr
      nlinarith [hnonneg]
  have hmom : ∀ j : ℕ, ∫ y, y ^ j ∂P.map Y = ∫ y, y ^ j ∂P'.map V := by
    intro j
    let f : ℝ → ℝ := fun y => y ^ j
    let g : Ω → ℝ := fun ω => Y ω ^ j
    let q : Ω' → ℝ := fun ω => V ω ^ j
    have hgi : Integrable g P := by
      apply LISPowerLaw.Proofs.PoissonRM.integrable_bounded_probability_aux P g
        (hYmeas.pow_const j)
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hYrange ω).1 j)]
      exact (pow_le_one₀ (hYrange ω).1 (hYrange ω).2)
    have hqi : Integrable q P' := by
      have hqbound : ∀ᵐ ω ∂P', ‖q ω‖ ≤ 1 := by
        filter_upwards [hVrange] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hω.1 j)]
        exact (pow_le_one₀ hω.1 hω.2)
      exact (MemLp.of_bound (hVmeas.pow_const j).aestronglyMeasurable 1 hqbound).integrable le_rfl
    have htagmom := taggedKilledProcess_allMoments_eq_subordinator_laplace_local
      P e U₀ he_meas he hU₀law hU₀ind P' η hη j t
    have hleft : ENNReal.ofReal (∫ ω, g ω ∂P) =
        ∫⁻ ω, Subordinator.halfExp
          ((taggedLampertiXi (e ω) (U₀ ω) t).toENNReal) ^ j ∂P := by
      rw [ofReal_integral_eq_lintegral_ofReal hgi
        (Filter.Eventually.of_forall fun ω => pow_nonneg (hYrange ω).1 j)]
      apply lintegral_congr_ae
      filter_upwards [] with ω
      dsimp [g, Y]
      have htop : Subordinator.halfExp
          ((taggedLampertiXi (e ω) (U₀ ω) t).toENNReal) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (Subordinator.halfExp_le_one _) ENNReal.one_lt_top)
      rw [ENNReal.ofReal_pow (ENNReal.toReal_nonneg)]
      rw [ENNReal.ofReal_toReal htop]
    have hright : ENNReal.ofReal (∫ ω, q ω ∂P') =
        ENNReal.ofReal (∫ ω, Real.exp (-((j : ℝ) / 2) * η t ω) ∂P') := by
      congr 1
      apply integral_congr_ae
      filter_upwards with ω
      dsimp [q, V]
      rw [← Real.exp_natCast_mul]
      congr 1
      ring_nf
    have htagmom' : ∫⁻ ω, Subordinator.halfExp
        ((taggedLampertiXi (e ω) (U₀ ω) t).toENNReal) ^ j ∂P =
        ENNReal.ofReal (∫ ω, Real.exp (-((j : ℝ) / 2) * η t ω) ∂P') := by
      calc
        _ = ∫⁻ ω, Subordinator.halfExp
            ((taggedLampertiXi (e ω) (hU₀meas.aemeasurable.mk U₀ ω) t).toENNReal) ^ j ∂P := by
          apply lintegral_congr_ae
          filter_upwards [hU₀meas.aemeasurable.ae_eq_mk] with ω hω
          rw [hω]
        _ = _ := htagmom
    have hreal : ENNReal.ofReal (∫ ω, g ω ∂P) =
        ENNReal.ofReal (∫ ω, q ω ∂P') := by
      calc
        ENNReal.ofReal (∫ ω, g ω ∂P) = ∫⁻ ω, Subordinator.halfExp
            ((taggedLampertiXi (e ω) (U₀ ω) t).toENNReal) ^ j ∂P := hleft
        _ = ENNReal.ofReal (∫ ω, Real.exp (-((j : ℝ) / 2) * η t ω) ∂P') := htagmom'
        _ = ENNReal.ofReal (∫ ω, q ω ∂P') := hright.symm
    have hreal' := (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg_of_ae (Filter.Eventually.of_forall fun ω => pow_nonneg (hYrange ω).1 j))
      (integral_nonneg_of_ae (Filter.Eventually.of_forall fun ω =>
        pow_nonneg (le_of_lt (Real.exp_pos _)) j))).mp hreal
    calc
      ∫ y, f y ∂P.map Y = ∫ ω, g ω ∂P := by
        dsimp [f, g]
        exact integral_map hYmeas.aemeasurable
          (show AEStronglyMeasurable (fun y : ℝ => y ^ j) (P.map Y) by fun_prop)
      _ = ∫ ω, q ω ∂P' := hreal'
      _ = ∫ y, f y ∂P'.map V := by
        dsimp [f, q]
        exact (integral_map hVmeas
          (show AEStronglyMeasurable (fun y : ℝ => y ^ j) (P'.map V) by fun_prop)).symm
  have hYprob : IsProbabilityMeasure (P.map Y) := by
    exact (Measure.isProbabilityMeasure_map_iff hYmeas.aemeasurable).2 inferInstance
  have hVprob : IsProbabilityMeasure (P'.map V) := by
    exact (Measure.isProbabilityMeasure_map_iff hVmeas).2 hη.1
  have hfiniteY : IsFiniteMeasure (P.map Y) := inferInstance
  have hfiniteV : IsFiniteMeasure (P'.map V) := inferInstance
  have hsupportY : (P.map Y) (Set.Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hYmeas.aemeasurable
      (MeasurableSet.compl measurableSet_Icc)]
    apply (measure_eq_zero_iff_ae_notMem).2
    filter_upwards [] with ω
    change Y ω ∉ (Set.Icc 0 1)ᶜ
    simpa only [Set.mem_compl_iff, not_not] using hYrange ω
  have hsupportV : (P'.map V) (Set.Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hVmeas
      (MeasurableSet.compl measurableSet_Icc)]
    apply (measure_eq_zero_iff_ae_notMem).2
    filter_upwards [hVrange] with ω hω
    change V ω ∉ (Set.Icc 0 1)ᶜ
    simpa only [Set.mem_compl_iff, not_not] using hω
  have hlaw : P.map Y = P'.map V :=
    PoissonRM.measure_eq_of_moments_eq hsupportY hsupportV hmom
  have hzeroV : P' {ω | V ω = 0} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards with ω
    simp [V, Real.exp_ne_zero]
  have hzeroY : P {ω | Y ω = 0} = 0 := by
    calc
      P {ω | Y ω = 0} = (P.map Y) {0} := by
        symm
        exact Measure.map_apply_of_aemeasurable hYmeas.aemeasurable
          (measurableSet_singleton 0)
      _ = (P'.map V) {0} := by rw [hlaw]
      _ = P' {ω | V ω = 0} := Measure.map_apply_of_aemeasurable
        hVmeas (measurableSet_singleton 0)
      _ = 0 := hzeroV
  have hfinite : ∀ᵐ ω ∂P, (Subordinator.halfExp
      ((taggedLampertiXi (e ω) (U₀ ω) t).toENNReal)).toReal ≠ 0 := by
    have hnotmem : ∀ᵐ ω ∂P, Y ω ≠ 0 := by
      apply (ae_iff).2
      simpa only [ne_eq, not_not] using hzeroY
    filter_upwards [hnotmem] with ω hω
    simpa [Y] using hω
  filter_upwards [hfinite, hU₀eq] with ω hω hUω
  have hhalf : Subordinator.halfExp
      ((taggedLampertiXi (e ω) (U₀ ω) t).toENNReal) ≠ 0 := by
    intro h
    apply hω
    rw [h]
    simp
  have hnotTop0 : (taggedLampertiXi (e ω) (U₀ ω) t).toENNReal ≠ ⊤ := by
    intro h
    apply hhalf
    simp [Subordinator.halfExp, h]
  have hnotTop : taggedLampertiXi (e ω) (U₀ ω) t ≠ ⊤ := by
    intro h
    apply hnotTop0
    rw [h]
    simp
  simpa [hUω] using hnotTop

/-- Monotonicity upgrades fixed-time non-killing to simultaneous finiteness. -/
theorem ae_taggedLampertiXi_finite_all
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, taggedLampertiXi (e ω) (U ω) t ≠ ⊤ := by
  have hnat : ∀ᵐ ω ∂P, ∀ n : ℕ,
      taggedLampertiXi (e ω) (U ω) n ≠ ⊤ := by
    apply ae_all_iff.2
    intro n
    exact ae_taggedLampertiXi_finite_at P e U he_meas he hU hU_ind n
  have hpath := TaggedLaw.ae_taggedLampertiXi_path_properties P e U he_meas he hU
  filter_upwards [hnat, hpath] with ω hnat hpath
  intro t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have htn : t ≤ (n : ℝ≥0) := by exact_mod_cast hn
  intro htop
  have hle := hpath.2.1 htn
  rw [htop] at hle
  exact hnat n (top_le_iff.mp hle)

end LISPowerLaw.Proofs.TaggedJumps

end
