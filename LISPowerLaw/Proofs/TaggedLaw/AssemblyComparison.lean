module

public import LISPowerLaw.Proofs.TaggedLaw.AssemblyMoments
public import LISPowerLaw.Proofs.PoissonTime.Subordinator
public import LISPowerLaw.Proofs.TaggedPRM.PhiGamma
public import LISPowerLaw.Proofs.Analytic.LevyIntegrability
public import LISPowerLaw.Frozen.D64_levyMeasureTagged
public import LISPowerLaw.Frozen.D68_levyMeasureTagged_sigmaFinite

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- The tagged Lévy measure has an integrable unit Laplace kernel. -/
theorem taggedLevyMeasure_unitIntegrable :
    Integrable (fun x : Set.Ioi (0 : ℝ) => 1 - Real.exp (-(x : ℝ)))
      levyMeasureTagged := by
  let d : Set.Ioi (0 : ℝ) → ℝ := fun x =>
    2 * Real.exp (x : ℝ) /
      Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3)
  have hd : Measurable (fun x : Set.Ioi (0 : ℝ) => ENNReal.ofReal (d x)) := by
    apply ENNReal.measurable_ofReal.comp
    fun_prop
  have htop : ∀ᵐ x ∂(volume.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)),
      ENNReal.ofReal (d x) < ⊤ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  have hbase : IntegrableOn (fun x : ℝ =>
      (1 - Real.exp (-(1 * x))) *
        (2 * Real.exp x / Real.sqrt (2 * Real.pi * (Real.exp x - 1) ^ 3)))
      (Set.Ioi (0 : ℝ)) := by
    simpa using LISPowerLaw.Proofs.Analytic.integrableOn_levyIntegrand 1 (by norm_num)
  have hcomap : Integrable
      (fun x : Set.Ioi (0 : ℝ) => d x * (1 - Real.exp (-(x : ℝ))))
      (volume.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) := by
    have h := (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp hbase
    apply h.congr
    filter_upwards [] with x
    dsimp [d]
    ring_nf
  rw [levyMeasureTagged]
  apply (integrable_withDensity_iff_integrable_smul' hd htop).2
  apply hcomap.congr
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (by dsimp [d]; positivity : 0 ≤ d x)]
  simp [smul_eq_mul]

/-- Gate 1's tagged Lévy measure admits the comparison subordinator from PTS. -/
theorem exists_taggedLevySubordinator :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
      (η : ℝ≥0 → Ω' → ℝ),
      (∀ t, Measurable (η t)) ∧ IsSubordinatorLM η P' levyMeasureTagged := by
  exact LISPowerLaw.Proofs.PoissonTime.exists_isSubordinatorLM
    taggedLevyMeasure_unitIntegrable

/-- The comparison subordinator has the `PhiGamma` Laplace exponent. -/
theorem taggedLevySubordinator_laplace
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : ℝ≥0 → Ω → ℝ}
    (hη : IsSubordinatorLM η P levyMeasureTagged)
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
  have hintegral :
      (∫ x : Set.Ioi (0 : ℝ), 1 - Real.exp (-((j : ℝ) / 2) * (x : ℝ))
        ∂levyMeasureTagged) =
      (∫ x : Set.Ioi (0 : ℝ), 1 - Real.exp (-((q : ℝ) * (x : ℝ)))
        ∂levyMeasureTagged) := by
    apply integral_congr_ae
    filter_upwards [] with x
    congr 1
    congr 1
    simp only [q]
    ring_nf
  rw [LISPowerLaw.Proofs.TaggedPRM.phiGamma_eq_levyMeasureTagged q]
  calc
    _ = Real.exp (-(t : ℝ) *
        ∫ x : Set.Ioi (0 : ℝ), 1 - Real.exp (-((j : ℝ) / 2) * (x : ℝ))
          ∂levyMeasureTagged) := hLap
    _ = Real.exp (-(t : ℝ) *
        ∫ x : Set.Ioi (0 : ℝ), 1 - Real.exp (-((q : ℝ) * (x : ℝ)))
          ∂levyMeasureTagged) := by rw [hintegral]

/-- The tagged process moments at every time are the exponential of the same Lévy exponent. -/
theorem taggedKilledProcess_halfExp_moment_phiGamma
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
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
  have htime := taggedKilledProcess_halfExp_moment_rpow P e U he_meas he hU hU_ind j t
  have hlog := taggedKilledProcess_logMoment_eq_phiGamma
    P e U he_meas he hU hU_ind j hj
  have hpos : 0 < M := by
    exact taggedKilledProcess_halfExp_moment_pos P e U he_meas he hU hU_ind j
  have hle : M ≤ 1 := by
    obtain ⟨X, _hXm, _hX0, ⟨hmarkov, hX⟩⟩ :=
      taggedKilledProcess_markovDecomposition P e U he_meas he hU hU_ind
    have h := Subordinator.killedMarkov_moment_le_one (P := P) X 1 j
    rw [hX] at h
    simpa only [M] using h
  have htop : M ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)
  have hrealPos : 0 < M.toReal := ENNReal.toReal_pos hpos.ne' htop
  have hlog' : -Real.log M.toReal = PhiGamma ⟨(j : ℝ) / 2, by
      apply Set.mem_Ioi.mpr
      have hj0 : 0 ≤ (j : ℝ) / 2 := by positivity
      linarith⟩ := by
    simpa only [M] using hlog
  have hreal : M.toReal = Real.exp (-PhiGamma ⟨(j : ℝ) / 2, by
      apply Set.mem_Ioi.mpr
      have hj0 : 0 ≤ (j : ℝ) / 2 := by positivity
      linarith⟩) := by
    calc
      M.toReal = Real.exp (Real.log M.toReal) := (Real.exp_log hrealPos).symm
      _ = Real.exp (-PhiGamma ⟨(j : ℝ) / 2, by
          apply Set.mem_Ioi.mpr
          have hj0 : 0 ≤ (j : ℝ) / 2 := by positivity
          linarith⟩) := by
            have hlogEq : Real.log M.toReal =
                -PhiGamma ⟨(j : ℝ) / 2, by
                  apply Set.mem_Ioi.mpr
                  have hj0 : 0 ≤ (j : ℝ) / 2 := by positivity
                  linarith⟩ := by linarith [hlog']
            rw [hlogEq]
  have hM : M = ENNReal.ofReal (Real.exp (-PhiGamma ⟨(j : ℝ) / 2, by
      apply Set.mem_Ioi.mpr
      have hj0 : 0 ≤ (j : ℝ) / 2 := by positivity
      linarith⟩)) := by
    calc
      M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal htop).symm
      _ = _ := congrArg ENNReal.ofReal hreal
  let b : ℝ := Real.exp (-PhiGamma ⟨(j : ℝ) / 2, by
    apply Set.mem_Ioi.mpr
    have hj0 : 0 ≤ (j : ℝ) / 2 := by positivity
    linarith⟩)
  have hbpos : 0 < b := by dsimp [b]; exact Real.exp_pos _
  have hM' : M = ENNReal.ofReal b := by simpa only [b] using hM
  calc
    _ = M ^ (t : ℝ) := by simpa only [M] using htime
    _ = (ENNReal.ofReal b) ^ (t : ℝ) := by rw [hM']
    _ = ENNReal.ofReal (b ^ (t : ℝ)) := ENNReal.ofReal_rpow_of_pos hbpos
    _ = ENNReal.ofReal (Real.exp (-(t : ℝ) * PhiGamma ⟨(j : ℝ) / 2, by
          apply Set.mem_Ioi.mpr
          have hj0 : 0 ≤ (j : ℝ) / 2 := by positivity
          linarith⟩)) := by
        congr 1
        dsimp [b]
        rw [Real.rpow_def_of_pos (Real.exp_pos _)]
        simp only [Real.log_exp]
        ring_nf

/-- Positive tagged half-exponential moments equal the subordinator's Laplace transforms. -/
theorem taggedKilledProcess_moment_eq_subordinator_laplace
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    (η : ℝ≥0 → Ω' → ℝ) (hη : IsSubordinatorLM η P' levyMeasureTagged)
    (j : ℕ) (hj : 1 ≤ j) (t : ℝ≥0) :
    ∫⁻ ω, Subordinator.halfExp
      ((taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) t).toENNReal) ^ j ∂P =
      ENNReal.ofReal (∫ ω, Real.exp (-((j : ℝ) / 2) * η t ω) ∂P') := by
  rw [taggedKilledProcess_halfExp_moment_phiGamma P e U he_meas he hU hU_ind j hj t]
  rw [taggedLevySubordinator_laplace hη t j]

/-- All natural moments, including the zeroth moment, match the comparison Laplace transform. -/
theorem taggedKilledProcess_allMoments_eq_subordinator_laplace
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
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
    exact taggedKilledProcess_moment_eq_subordinator_laplace
      P e U he_meas he hU hU_ind P' η hη j hj t

/-- The comparison subordinator is nonnegative at every fixed time almost surely. -/
theorem taggedLevySubordinator_nonnegative
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : ℝ≥0 → Ω → ℝ}
    (hη : IsSubordinatorLM η P levyMeasureTagged) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, 0 ≤ η t ω := by
  filter_upwards [hη.2.1] with ω hω
  have hmono := hω.2.1 (bot_le : (0 : ℝ≥0) ≤ t)
  have hmono' : η 0 ω ≤ η t ω := by simpa using hmono
  rw [hω.1] at hmono'
  exact hmono'

/-- The subordinator half-exponential lies in the compact moment-determining interval. -/
theorem taggedLevySubordinator_halfExp_mem_Icc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : ℝ≥0 → Ω → ℝ}
    (hη : IsSubordinatorLM η P levyMeasureTagged) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Real.exp (-η t ω / 2) ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [taggedLevySubordinator_nonnegative hη t] with ω hω
  constructor
  · exact le_of_lt (Real.exp_pos _)
  · rw [Real.exp_le_one_iff]
    linarith

/-- The killed tagged half-exponential is always valued in `[0,1]`, including at the cemetery. -/
theorem taggedKilledProcess_halfExp_toReal_mem_Icc
    {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (U : Ω → I) (t : ℝ≥0) (ω : Ω) :
    (Subordinator.halfExp
      ((taggedLampertiXi (e ω) (U ω) t).toENNReal)).toReal ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact ENNReal.toReal_nonneg
  · exact ENNReal.toReal_mono ENNReal.one_ne_top (Subordinator.halfExp_le_one _)

/-- The real-valued half-exponential variables have matching natural moments. -/
theorem taggedKilledProcess_realMoments_eq_subordinator
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (η : ℝ≥0 → Ω' → ℝ) (hη : IsSubordinatorLM η P' levyMeasureTagged)
    (hηm : ∀ t, Measurable (η t)) (j : ℕ) (t : ℝ≥0) :
    ∫ ω, ((Subordinator.halfExp
      ((taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) t).toENNReal)).toReal) ^ j ∂P =
    ∫ ω, (Real.exp (-η t ω / 2)) ^ j ∂P' := by
  let Y : Ω → ℝ := fun ω => (Subordinator.halfExp
    ((taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) t).toENNReal)).toReal
  let Z : Ω' → ℝ := fun ω => Real.exp (-η t ω / 2)
  obtain ⟨X, hXm, _hX0, ⟨_hmarkov, hX⟩⟩ :=
    taggedKilledProcess_markovDecomposition P e U he_meas he hU hU_ind
  have hXt : X t = fun ω => (taggedLampertiXi (e ω)
      (hU.aemeasurable.mk U ω) t).toENNReal := congrArg (fun f => f t) hX
  have hXiMeas : Measurable (fun ω => (taggedLampertiXi (e ω)
      (hU.aemeasurable.mk U ω) t).toENNReal) := by
    convert hXm t using 1
    funext ω
    exact (congrFun hXt ω).symm
  have hYmeas : Measurable Y := by
    dsimp [Y]
    exact ENNReal.measurable_toReal.comp
      (Subordinator.halfExp_measurable.comp hXiMeas)
  have hZmeas : Measurable Z := by
    dsimp [Z]
    fun_prop
  have hYbounds (ω : Ω) : 0 ≤ Y ω ∧ Y ω ≤ 1 :=
    taggedKilledProcess_halfExp_toReal_mem_Icc e (hU.aemeasurable.mk U) t ω
  have hYint : Integrable (fun ω => Y ω ^ j) P := by
    refine (integrable_const (1 : ℝ)).mono' (hYmeas.pow_const j).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hYbounds ω).1 j)]
    exact pow_le_one₀ (hYbounds ω).1 (hYbounds ω).2
  have hZpow : ∀ (k : ℕ) (ω : Ω'), Z ω ^ k =
      Real.exp (-((k : ℝ) / 2) * η t ω) := by
    intro k
    induction k with
    | zero => intro ω; simp [Z]
    | succ k ih =>
        intro ω
        rw [pow_succ, ih ω, ← Real.exp_add]
        congr 1
        push_cast
        ring_nf
  have hGint : Integrable
      (fun ω => Real.exp (-((j : ℝ) / 2) * η t ω)) P' :=
    (hη.2.2.2.2 t ((j : ℝ) / 2) (by positivity)).1
  have hZint : Integrable (fun ω => Z ω ^ j) P' :=
    hGint.congr (ae_of_all P' fun ω => (hZpow j ω).symm)
  have hYnonneg : 0 ≤ᵐ[P] fun ω => Y ω ^ j := by
    filter_upwards with ω
    exact pow_nonneg (hYbounds ω).1 j
  have hZnonneg : 0 ≤ᵐ[P'] fun ω => Z ω ^ j := by
    filter_upwards with ω
    exact pow_nonneg (Real.exp_nonneg _) j
  have hYof : ∀ ω, ENNReal.ofReal (Y ω ^ j) = Subordinator.halfExp
      ((taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) t).toENNReal) ^ j := by
    intro ω
    rw [ENNReal.ofReal_pow (hYbounds ω).1 j]
    dsimp [Y]
    rw [ENNReal.ofReal_toReal (ne_of_lt (lt_of_le_of_lt
      (Subordinator.halfExp_le_one _) ENNReal.one_lt_top))]
  have hYintegral := ofReal_integral_eq_lintegral_ofReal hYint hYnonneg
  have hYlin : ∫⁻ ω, Subordinator.halfExp
      ((taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) t).toENNReal) ^ j ∂P =
      ENNReal.ofReal (∫ ω, Y ω ^ j ∂P) := by
    calc
      _ = ∫⁻ ω, ENNReal.ofReal (Y ω ^ j) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [] with ω
        exact (hYof ω).symm
      _ = _ := hYintegral.symm
  have hZintegral := ofReal_integral_eq_lintegral_ofReal hZint hZnonneg
  have hGof : ∀ ω, ENNReal.ofReal (Z ω ^ j) =
      ENNReal.ofReal (Real.exp (-((j : ℝ) / 2) * η t ω)) := by
    intro ω
    exact congrArg ENNReal.ofReal (hZpow j ω)
  have hZlin : ENNReal.ofReal (∫ ω, Z ω ^ j ∂P') =
      ENNReal.ofReal (∫ ω, Real.exp (-((j : ℝ) / 2) * η t ω) ∂P') := by
    calc
      _ = ∫⁻ ω, ENNReal.ofReal (Z ω ^ j) ∂P' := hZintegral
      _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (-((j : ℝ) / 2) * η t ω)) ∂P' := by
        apply lintegral_congr_ae
        filter_upwards [] with ω
        exact hGof ω
      _ = _ := (ofReal_integral_eq_lintegral_ofReal hGint
        (ae_of_all P' fun ω => Real.exp_nonneg _)).symm
  have hall := taggedKilledProcess_allMoments_eq_subordinator_laplace
    P e U he_meas he hU hU_ind P' η hη j t
  have hofeq : ENNReal.ofReal (∫ ω, Y ω ^ j ∂P) =
      ENNReal.ofReal (∫ ω, Z ω ^ j ∂P') := by
    calc
      _ = ∫⁻ ω, Subordinator.halfExp
          ((taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) t).toENNReal) ^ j ∂P :=
            hYlin.symm
      _ = _ := hall
      _ = _ := hZlin.symm
  have hreal := congrArg ENNReal.toReal hofeq
  have hYintNonneg : 0 ≤ ∫ ω, Y ω ^ j ∂P := integral_nonneg_of_ae hYnonneg
  have hZintNonneg : 0 ≤ ∫ ω, Z ω ^ j ∂P' := integral_nonneg_of_ae hZnonneg
  simpa [ENNReal.toReal_ofReal hYintNonneg, ENNReal.toReal_ofReal hZintNonneg] using hreal

end LISPowerLaw.Proofs.TaggedLaw

end
