module

public import LISPowerLaw.Proofs.TaggedLaw.AssemblyMarkov
public import LISPowerLaw.Proofs.Subordinator.KilledMarkov
public import LISPowerLaw.Proofs.BridgeLaw.ExcursionBridgeMinimum

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- The killed exponential of the tagged Lamperti path has total integral equal to its height. -/
theorem lintegral_halfExp_taggedLampertiXi_eq_height
    {F : ℝ → ℝ} {H : ℝ} (hF : Lamperti.IsLampertiPath F H) :
    ∫⁻ u, Subordinator.halfExp (Lamperti.xiOf F u).toENNReal
      ∂lebesgueNNRealM = ENNReal.ofReal H := by
  have hbase := Lamperti.lintegral_exp_xiOf hF
  have hfun : (fun u : ℝ≥0 => Subordinator.halfExp
      (Lamperti.xiOf F u).toENNReal) =
      fun u => if Lamperti.xiOf F u = ⊤ then 0 else
        ENNReal.ofReal (Real.exp (-(Lamperti.xiOf F u).toReal / 2)) := by
    funext u
    by_cases hu : Lamperti.xiOf F u = ⊤
    · simp [Subordinator.halfExp, hu]
    · rw [EReal.toENNReal_of_ne_top hu]
      have hx : 0 ≤ (Lamperti.xiOf F u).toReal :=
        EReal.toReal_nonneg (Lamperti.xiOf_nonneg hF u)
      simp [Subordinator.halfExp, hu, ENNReal.toReal_ofReal hx]
  rw [hfun]
  exact hbase

/-- Almost surely the time integral of the killed tagged Lamperti process is the tagged height. -/
theorem ae_taggedKilledProcess_occupation_eq_height
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P) :
    let U₀ := hU.aemeasurable.mk U
    ∀ᵐ ω ∂P,
      (∫⁻ s, Subordinator.halfExp
        ((taggedLampertiXi (e ω) (U₀ ω) s).toENNReal) ∂lebesgueNNRealM) =
        ENNReal.ofReal (e ω (U₀ ω)) := by
  dsimp
  let U₀ := hU.aemeasurable.mk U
  have hU₀law : HasLaw U₀ (volume : Measure I) P :=
    hU.congr hU.aemeasurable.ae_eq_mk.symm
  filter_upwards [ae_isLampertiPath_taggedFragmentLength P e U₀ he_meas he hU₀law]
    with ω hF
  have hxi : taggedLampertiXi (e ω) (U₀ ω) =
      Lamperti.xiOf (taggedFragmentLength (e ω) (U₀ ω)) := rfl
  rw [hxi]
  exact lintegral_halfExp_taggedLampertiXi_eq_height hF

/-- The tagged killed process inherits the exponential moment scaling in time from its
strong Markov decomposition. -/
theorem taggedKilledProcess_halfExp_moment_rpow
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P) :
    let U₀ := hU.aemeasurable.mk U
    ∀ (j : ℕ) (t : ℝ≥0),
      ∫⁻ ω, Subordinator.halfExp
        ((taggedLampertiXi (e ω) (U₀ ω) t).toENNReal) ^ j ∂P =
        (∫⁻ ω, Subordinator.halfExp
          ((taggedLampertiXi (e ω) (U₀ ω) 1).toENNReal) ^ j ∂P) ^ (t : ℝ) := by
  dsimp
  let U₀ := hU.aemeasurable.mk U
  obtain ⟨X, hXm, hX0, ⟨hmarkov, hX⟩⟩ :=
    taggedKilledProcess_markovDecomposition P e U he_meas he hU hU_ind
  have hmom := Subordinator.killedMarkov_moments X hXm hX0 hmarkov
  rw [hX] at hmom
  intro j t
  exact hmom.1 j t

/-- The Markov moment formula gives every occupation moment once its one-time
exponential moments are positive. -/
theorem taggedKilledProcess_occupationMoment_formula
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P)
    (k : ℕ)
    (hk : ∀ j ∈ Finset.Icc 1 k,
      0 < ∫⁻ ω, Subordinator.halfExp
        ((taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) 1).toENNReal) ^ j ∂P) :
    ∫⁻ ω, (∫⁻ s, Subordinator.halfExp
        ((taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) s).toENNReal)
        ∂lebesgueNNRealM) ^ k ∂P =
      (k.factorial : ℝ≥0∞) / ∏ j ∈ Finset.Icc 1 k,
        ENNReal.ofReal (-Real.log (∫⁻ ω, Subordinator.halfExp
          ((taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) 1).toENNReal) ^ j ∂P).toReal) := by
  obtain ⟨X, hXm, hX0, ⟨hmarkov, hX⟩⟩ :=
    taggedKilledProcess_markovDecomposition P e U he_meas he hU hU_ind
  have hmom := Subordinator.killedMarkov_moments X hXm hX0 hmarkov
  rw [hX] at hmom
  exact hmom.2 k hk

/-- Every positive exponential moment at time one is strictly positive. Otherwise the
moment scaling forces killing at every positive rational time, contradicting the positive
occupation integral of the tagged excursion. -/
theorem taggedKilledProcess_halfExp_moment_pos
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P)
    (j : ℕ) :
    0 < ∫⁻ ω, Subordinator.halfExp
      ((taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) 1).toENNReal) ^ j ∂P := by
  let U₀ := hU.aemeasurable.mk U
  obtain ⟨X, hXm, hX0, ⟨hmarkov, hX⟩⟩ :=
    taggedKilledProcess_markovDecomposition P e U he_meas he hU hU_ind
  by_contra hnot
  have hzero1 : ∫⁻ ω, Subordinator.halfExp
      ((taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) 1).toENNReal) ^ j ∂P = 0 :=
    le_antisymm (not_lt.mp hnot) bot_le
  have hfinite : ∀ q : ℚ, ∀ hq : 0 < q, ∀ᵐ ω ∂P,
      X ⟨(q : ℝ), le_of_lt (by exact_mod_cast hq)⟩ ω = ⊤ := by
    intro q hq
    let tq : ℝ≥0 := ⟨(q : ℝ), le_of_lt (by exact_mod_cast hq)⟩
    have hzeroBase : ∫⁻ ω, Subordinator.halfExp (X 1 ω) ^ j ∂P = 0 := by
      calc
        _ = ∫⁻ ω, Subordinator.halfExp
            ((taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) 1).toENNReal) ^ j ∂P := by
              apply lintegral_congr
              intro ω
              rw [congrFun (congrFun hX 1) ω]
        _ = 0 := hzero1
    have hmom := Subordinator.killedMarkov_moments X hXm hX0 hmarkov
    have hzero : ∫⁻ ω, Subordinator.halfExp (X tq ω) ^ j ∂P = 0 := by
      have hscale' := hmom.1 j tq
      rw [hzeroBase] at hscale'
      rw [ENNReal.zero_rpow_of_pos (by
        change (0 : ℝ) < (q : ℝ)
        exact_mod_cast hq)] at hscale'
      exact hscale'
    have hzeroAE := (MeasureTheory.lintegral_eq_zero_iff
      ((Subordinator.halfExp_measurable.pow_const j).comp (hXm tq))).mp hzero
    filter_upwards [hzeroAE] with ω hzeroω
    have htop : X tq ω = ⊤ := by
      by_contra hne
      have hpos := Subordinator.halfExp_pos_of_ne_top hne
      have hpow : Subordinator.halfExp (X tq ω) ^ j ≠ 0 := pow_ne_zero j hpos.ne'
      exact hpow hzeroω
    exact htop
  have hfinite_all : ∀ᵐ ω ∂P, ∀ q : ℚ, ∀ hq : 0 < q,
      X ⟨(q : ℝ), le_of_lt (by exact_mod_cast hq)⟩ ω = ⊤ := by
    apply ae_all_iff.2
    intro q
    by_cases hq : 0 < q
    · filter_upwards [hfinite q hq] with ω hω
      intro _
      exact hω
    · exact Filter.Eventually.of_forall fun ω hq' => (hq hq').elim
  have hocc := ae_taggedKilledProcess_occupation_eq_height P e U
    he_meas he hU
  have htag := TagBranching.ae_tag_interior_and_positive P e U₀ he_meas he
    (hU.congr hU.aemeasurable.ae_eq_mk.symm)
  have hbad : ∀ᵐ ω ∂P,
      (∫⁻ s, Subordinator.halfExp (X s ω) ∂lebesgueNNRealM) = 0 := by
    filter_upwards [hfinite_all, hX0, hocc, htag] with ω hfiniteω hmonoω hoccω htagω
    have hkill (s : ℝ≥0) (hs : 0 < s) : X s ω = ⊤ := by
      obtain ⟨q, hq0, hqs⟩ := exists_rat_btwn (show (0 : ℝ) < s by exact_mod_cast hs)
      let tq : ℝ≥0 := ⟨(q : ℝ), le_of_lt (by exact_mod_cast hq0)⟩
      have hqRat : (0 : ℚ) < q := by exact_mod_cast hq0
      have hqkill := hfiniteω q hqRat
      have htq : tq ≤ s := by exact_mod_cast hqs.le
      have htop_le : ⊤ ≤ X s ω := by
        rw [← hqkill]
        exact hmonoω.2 htq
      exact top_unique htop_le
    have hsubset : {s : ℝ≥0 | Subordinator.halfExp (X s ω) ≠ 0} ⊆ {0} := by
      intro s hs
      change Subordinator.halfExp (X s ω) ≠ 0 at hs
      by_contra hs0
      have hspos : 0 < s := (pos_iff_ne_zero).2 hs0
      rw [hkill s hspos] at hs
      simp [Subordinator.halfExp] at hs
    have hnull : lebesgueNNRealM {s : ℝ≥0 |
        Subordinator.halfExp (X s ω) ≠ 0} = 0 := by
      exact measure_mono_null hsubset Lamperti.lebesgueNNRealM_singleton_zero
    have hzeroAE : (fun s : ℝ≥0 => Subordinator.halfExp (X s ω)) =ᵐ[
        lebesgueNNRealM] 0 := by
      apply ae_iff.mpr
      change lebesgueNNRealM {s : ℝ≥0 |
        Subordinator.halfExp (X s ω) ≠ (0 : ℝ≥0∞)} = 0 at hnull
      exact hnull
    exact lintegral_eq_zero_of_ae_eq_zero hzeroAE
  have hzeroheight : ∀ᵐ ω ∂P,
      ENNReal.ofReal (e ω (hU.aemeasurable.mk U ω)) = 0 := by
    filter_upwards [hbad, hocc] with ω hz ho
    have hoX : (∫⁻ s, Subordinator.halfExp (X s ω) ∂lebesgueNNRealM) =
        ENNReal.ofReal (e ω (hU.aemeasurable.mk U ω)) := by
      calc
        _ = ∫⁻ s, Subordinator.halfExp
            ((taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) s).toENNReal)
              ∂lebesgueNNRealM := by
                apply lintegral_congr
                intro s
                rw [congrFun (congrFun hX s) ω]
        _ = _ := ho
    rw [hz] at hoX
    exact hoX.symm
  have hheightpos := htag.mono fun ω hω => hω.2
  have hpositive : ∀ᵐ ω ∂P,
      ENNReal.ofReal (e ω (hU.aemeasurable.mk U ω)) ≠ 0 := by
    filter_upwards [hheightpos] with ω hω
    exact (ENNReal.ofReal_pos.mpr hω).ne'
  have hfalse : ∀ᵐ ω ∂P, False := by
    filter_upwards [hzeroheight, hpositive] with ω hz hp
    exact hp hz
  simp at hfalse
  have hUniv : P Set.univ = 0 := congrArg (fun μ : Measure Ω => μ Set.univ) hfalse
  simp at hUniv

/-- The occupation moments agree with the Rayleigh-Gamma moments of the tagged height. -/
theorem taggedKilledProcess_occupationMoment_eq_gamma
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P) (k : ℕ) :
    ∫⁻ ω, (∫⁻ s, Subordinator.halfExp
        ((taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) s).toENNReal)
        ∂lebesgueNNRealM) ^ k ∂P =
      ENNReal.ofReal (2 ^ (-(k : ℝ) / 2) * Real.Gamma (1 + (k : ℝ) / 2)) := by
  let U₀ := hU.aemeasurable.mk U
  have hU₀eq : U =ᵐ[P] U₀ := hU.aemeasurable.ae_eq_mk
  have hU₀law : HasLaw U₀ (volume : Measure I) P := hU.congr hU₀eq.symm
  have hU₀ind : IndepFun (fun ω t => e ω t) U₀ P :=
    hU_ind.congr Filter.EventuallyEq.rfl hU₀eq
  have htag := TagBranching.ae_tag_interior_and_positive P e U₀ he_meas he hU₀law
  have hocc := ae_taggedKilledProcess_occupation_eq_height P e U he_meas he hU
  have hmoment := BridgeLaw.moment_excursion_at_uniform e he_meas he U₀ hU₀law hU₀ind k
  have hgamma : 0 < 2 ^ (-(k : ℝ) / 2) * Real.Gamma (1 + (k : ℝ) / 2) := by
    apply mul_pos
    · exact Real.rpow_pos_of_pos (by norm_num) _
    · apply Real.Gamma_pos_of_pos
      positivity
  have hheightInt : Integrable (fun ω => e ω (U₀ ω) ^ k) P :=
    Integrable.of_integral_ne_zero (by rw [hmoment]; exact hgamma.ne')
  have hheightNonneg : 0 ≤ᵐ[P] fun ω => e ω (U₀ ω) ^ k := by
    filter_upwards [htag] with ω hω
    exact pow_nonneg (le_of_lt hω.2) k
  have hrealEN := ofReal_integral_eq_lintegral_ofReal hheightInt hheightNonneg
  have hoccPow : ∀ᵐ ω ∂P,
      (∫⁻ s, Subordinator.halfExp
        ((taggedLampertiXi (e ω) (U₀ ω) s).toENNReal) ∂lebesgueNNRealM) ^ k =
      ENNReal.ofReal (e ω (U₀ ω) ^ k) := by
    filter_upwards [hocc, htag] with ω ho hω
    rw [ho, ENNReal.ofReal_pow (le_of_lt hω.2)]
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (e ω (U₀ ω) ^ k) ∂P := lintegral_congr_ae hoccPow
    _ = ENNReal.ofReal (∫ ω, e ω (U₀ ω) ^ k ∂P) := hrealEN.symm
    _ = ENNReal.ofReal (2 ^ (-(k : ℝ) / 2) * Real.Gamma (1 + (k : ℝ) / 2)) := by
      rw [hmoment]

/-- One Gamma exponent advances the excursion moment by the next factorial factor. -/
theorem phiGamma_half_succ_mul_moment (n : ℕ) :
    PhiGamma ⟨((n + 1 : ℕ) : ℝ) / 2, by
      apply Set.mem_Ioi.mpr
      have hn : 0 ≤ ((n + 1 : ℕ) : ℝ) / 2 := by positivity
      linarith⟩ *
        (2 ^ (-((n + 1 : ℕ) : ℝ) / 2) *
          Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) / 2)) =
      ((n + 1 : ℕ) : ℝ) *
        (2 ^ (-(n : ℝ) / 2) * Real.Gamma (1 + (n : ℝ) / 2)) := by
  let q : ℝ := ((n + 1 : ℕ) : ℝ) / 2
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hqne : q ≠ 0 := ne_of_gt hqpos
  have hgamma : Real.Gamma (q + 1) = q * Real.Gamma q := Real.Gamma_add_one hqne
  have harg₁ : 1 + ((n + 1 : ℕ) : ℝ) / 2 = q + 1 := by
    dsimp [q]
    ring
  have harg₂ : q + 1 / 2 = 1 + (n : ℝ) / 2 := by
    dsimp [q]
    push_cast
    ring
  have hcoeff : (2 : ℝ) * Real.sqrt 2 *
      2 ^ (-((n + 1 : ℕ) : ℝ) / 2) * (((n + 1 : ℕ) : ℝ) / 2) =
      ((n + 1 : ℕ) : ℝ) * 2 ^ (-(n : ℝ) / 2) := by
    have hpowid : Real.sqrt 2 * 2 ^ (-((n + 1 : ℕ) : ℝ) / 2) =
        2 ^ (-(n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      push_cast
      ring
    calc
      _ = ((n + 1 : ℕ) : ℝ) *
          (Real.sqrt 2 * 2 ^ (-((n + 1 : ℕ) : ℝ) / 2)) := by
            push_cast
            ring
      _ = _ := by rw [hpowid]
  rw [PhiGamma, harg₁, hgamma, harg₂]
  have hGammaNe : Real.Gamma q ≠ 0 := (Real.Gamma_pos_of_pos hqpos).ne'
  field_simp [hGammaNe]
  dsimp [q]
  have hcoeffGamma := congrArg (fun x : ℝ => x * Real.Gamma
      (((n + 1 : ℕ) : ℝ) / 2)) hcoeff
  calc
    _ = (2 * Real.sqrt 2 * 2 ^ (-((n + 1 : ℕ) : ℝ) / 2) *
        (((n + 1 : ℕ) : ℝ) / 2)) *
          Real.Gamma (((n + 1 : ℕ) : ℝ) / 2) := by ring_nf
    _ = (((n + 1 : ℕ) : ℝ) * 2 ^ (-(n : ℝ) / 2)) *
        Real.Gamma (((n + 1 : ℕ) : ℝ) / 2) := hcoeffGamma
    _ = _ := by ring_nf

/-- The `PhiGamma` factors telescope to the factorial-to-excursion-moment ratio. -/
theorem phiGamma_half_product_moment (k : ℕ) :
    ∏ j ∈ Finset.Icc 1 k,
      PhiGamma ⟨(j : ℝ) / 2, by
        apply Set.mem_Ioi.mpr
        have hj : 0 ≤ (j : ℝ) / 2 := by positivity
        linarith⟩ =
      (k.factorial : ℝ) /
        (2 ^ (-(k : ℝ) / 2) * Real.Gamma (1 + (k : ℝ) / 2)) := by
  let c : ℕ → ℝ := fun n => 2 ^ (-(n : ℝ) / 2) * Real.Gamma (1 + (n : ℝ) / 2)
  have hcpos : ∀ n, 0 < c n := by
    intro n
    dsimp [c]
    apply mul_pos
    · exact Real.rpow_pos_of_pos (by norm_num) _
    · apply Real.Gamma_pos_of_pos
      positivity
  induction k with
  | zero =>
      simp [Real.Gamma_one]
  | succ n ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
      rw [ih]
      have hrec := phiGamma_half_succ_mul_moment n
      have hrec' :
          PhiGamma ⟨((n + 1 : ℕ) : ℝ) / 2, by
            apply Set.mem_Ioi.mpr
            have hn : 0 ≤ ((n + 1 : ℕ) : ℝ) / 2 := by positivity
            linarith⟩ * c (n + 1) = ((n + 1 : ℕ) : ℝ) * c n := by
        simpa only [c] using hrec
      have hnpos : c n ≠ 0 := (hcpos n).ne'
      have hn1pos : c (n + 1) ≠ 0 := (hcpos (n + 1)).ne'
      rw [Nat.factorial_succ]
      field_simp [hnpos, hn1pos]
      have hargSucc : (2 + ((n + 1 : ℕ) : ℝ)) / 2 =
          1 + ((n + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
      have hargN : (2 + (n : ℝ)) / 2 = 1 + (n : ℝ) / 2 := by ring
      rw [hargSucc, hargN]
      have hrec'' : PhiGamma ⟨((n + 1 : ℕ) : ℝ) / 2, by
            apply Set.mem_Ioi.mpr
            have hn : 0 ≤ ((n + 1 : ℕ) : ℝ) / 2 := by positivity
            linarith⟩ *
          (2 ^ (-((n + 1 : ℕ) : ℝ) / 2) *
            Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) / 2)) =
          ((n + 1 : ℕ) : ℝ) *
            (2 ^ (-(n : ℝ) / 2) * Real.Gamma (1 + (n : ℝ) / 2)) := by
        simpa only [c] using hrec'
      have hpow : (-(n : ℝ) / 2) = -((n : ℝ) / 2) := by ring
      have hpow2 : (2 : ℝ) ^ (-(n : ℝ) / 2) =
          2 ^ (-((n : ℝ) / 2)) := congrArg (fun x : ℝ => (2 : ℝ) ^ x) hpow
      calc
        _ = (n.factorial : ℝ) *
            (PhiGamma ⟨((n + 1 : ℕ) : ℝ) / 2, by
              apply Set.mem_Ioi.mpr
              have hn : 0 ≤ ((n + 1 : ℕ) : ℝ) / 2 := by positivity
              linarith⟩ *
              (2 ^ (-((n + 1 : ℕ) : ℝ) / 2) *
                Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) / 2))) := by ring_nf
        _ = (n.factorial : ℝ) * (((n + 1 : ℕ) : ℝ) *
            (2 ^ (-(n : ℝ) / 2) * Real.Gamma (1 + (n : ℝ) / 2))) := by
              rw [hrec'']
        _ = 2 ^ (-((n : ℝ) / 2)) * Real.Gamma (1 + (n : ℝ) / 2) *
            (↑((n + 1) * n.factorial) : ℝ) := by
              push_cast
              ring_nf

/-- The products of the tagged logarithmic moments are the factorial-to-Gamma ratios. -/
theorem taggedKilledProcess_logMoment_product
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P) (k : ℕ) :
    ∏ j ∈ Finset.Icc 1 k,
      -Real.log (∫⁻ ω, Subordinator.halfExp
        ((taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) 1).toENNReal) ^ j ∂P).toReal =
      (k.factorial : ℝ) /
        (2 ^ (-(k : ℝ) / 2) * Real.Gamma (1 + (k : ℝ) / 2)) := by
  let M : ℕ → ℝ≥0∞ := fun j => ∫⁻ ω, Subordinator.halfExp
    ((taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) 1).toENNReal) ^ j ∂P
  let a : ℕ → ℝ := fun j => -Real.log (M j).toReal
  obtain ⟨X, hXm, hX0, ⟨hmarkov, hX⟩⟩ :=
    taggedKilledProcess_markovDecomposition P e U he_meas he hU hU_ind
  have haPos : ∀ j, 0 < M j := by
    intro j
    exact taggedKilledProcess_halfExp_moment_pos P e U he_meas he hU hU_ind j
  have hkPos : ∀ j ∈ Finset.Icc 1 k, 0 < M j := by
    intro j _
    exact haPos j
  have hformula := taggedKilledProcess_occupationMoment_formula
    P e U he_meas he hU hU_ind k (by simpa only [M] using hkPos)
  have hgammaFormula := taggedKilledProcess_occupationMoment_eq_gamma
    P e U he_meas he hU hU_ind k
  have hENN : (k.factorial : ℝ≥0∞) /
      ∏ j ∈ Finset.Icc 1 k, ENNReal.ofReal (a j) =
      ENNReal.ofReal (2 ^ (-(k : ℝ) / 2) * Real.Gamma (1 + (k : ℝ) / 2)) := by
    calc
      _ = ∫⁻ ω, (∫⁻ s, Subordinator.halfExp
          ((taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) s).toENNReal)
          ∂lebesgueNNRealM) ^ k ∂P := hformula.symm
      _ = _ := hgammaFormula
  have hMle : ∀ j, M j ≤ 1 := by
    intro j
    have hle := Subordinator.killedMarkov_moment_le_one (P := P) X 1 j
    rw [hX] at hle
    simpa only [M] using hle
  have haNonneg : ∀ j, 0 ≤ a j := by
    intro j
    have htop : M j ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (hMle j) ENNReal.one_lt_top)
    have hrealPos : 0 < (M j).toReal :=
      ENNReal.toReal_pos (haPos j).ne' htop
    have hrealLe : (M j).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hMle j)
    dsimp [a]
    exact neg_nonneg.mpr (Real.log_nonpos hrealPos.le hrealLe)
  have hcNonneg : 0 ≤ 2 ^ (-(k : ℝ) / 2) * Real.Gamma (1 + (k : ℝ) / 2) :=
    le_of_lt (by
      apply mul_pos
      · exact Real.rpow_pos_of_pos (by norm_num) _
      · apply Real.Gamma_pos_of_pos
        positivity)
  have hdenom :
      (∏ j ∈ Finset.Icc 1 k, ENNReal.ofReal (a j)).toReal =
        ∏ j ∈ Finset.Icc 1 k, a j := by
    rw [ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro j hj
    rw [ENNReal.toReal_ofReal (haNonneg j)]
  have hreal := congrArg ENNReal.toReal hENN
  rw [ENNReal.toReal_div, hdenom, ENNReal.toReal_ofReal hcNonneg] at hreal
  simp only [ENNReal.toReal_natCast] at hreal
  have hprod : ∏ j ∈ Finset.Icc 1 k, a j ≠ 0 := by
    intro hz
    rw [hz, div_zero] at hreal
    have hgammaPos : 0 < 2 ^ (-(k : ℝ) / 2) * Real.Gamma (1 + (k : ℝ) / 2) := by
      apply mul_pos
      · exact Real.rpow_pos_of_pos (by norm_num) _
      · apply Real.Gamma_pos_of_pos
        positivity
    linarith
  have hc : 2 ^ (-(k : ℝ) / 2) * Real.Gamma (1 + (k : ℝ) / 2) ≠ 0 :=
    ne_of_gt (by
      apply mul_pos
      · exact Real.rpow_pos_of_pos (by norm_num) _
      · apply Real.Gamma_pos_of_pos
        positivity)
  have hmul : (2 ^ (-(k : ℝ) / 2) * Real.Gamma (1 + (k : ℝ) / 2)) *
      (∏ j ∈ Finset.Icc 1 k, a j) = (k.factorial : ℝ) := by
    calc
      _ = ((k.factorial : ℝ) / (∏ j ∈ Finset.Icc 1 k, a j)) *
          (∏ j ∈ Finset.Icc 1 k, a j) := by rw [← hreal]
      _ = _ := by field_simp [hprod]
  calc
    ∏ j ∈ Finset.Icc 1 k, a j =
        ((2 ^ (-(k : ℝ) / 2) * Real.Gamma (1 + (k : ℝ) / 2)) *
          (∏ j ∈ Finset.Icc 1 k, a j)) /
          (2 ^ (-(k : ℝ) / 2) * Real.Gamma (1 + (k : ℝ) / 2)) := by
            field_simp [hc]
    _ = (k.factorial : ℝ) /
        (2 ^ (-(k : ℝ) / 2) * Real.Gamma (1 + (k : ℝ) / 2)) := by rw [hmul]

/-- Every tagged half-exponential moment has the `PhiGamma` logarithmic exponent. -/
theorem taggedKilledProcess_logMoment_eq_phiGamma
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P) (k : ℕ) (hk : 1 ≤ k) :
    -Real.log (∫⁻ ω, Subordinator.halfExp
      ((taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) 1).toENNReal) ^ k ∂P).toReal =
      PhiGamma ⟨(k : ℝ) / 2, by
        apply Set.mem_Ioi.mpr
        have hk0 : 0 ≤ (k : ℝ) / 2 := by positivity
        linarith⟩ := by
  let M : ℕ → ℝ≥0∞ := fun j => ∫⁻ ω, Subordinator.halfExp
    ((taggedLampertiXi (e ω) (hU.aemeasurable.mk U ω) 1).toENNReal) ^ j ∂P
  let a : ℕ → ℝ := fun j => -Real.log (M j).toReal
  have hphiPos (j : ℕ) (hj : 1 ≤ j) :
      0 < PhiGamma ⟨(j : ℝ) / 2, by
        apply Set.mem_Ioi.mpr
        have hj0 : 0 ≤ (j : ℝ) / 2 := by positivity
        linarith⟩ := by
    rw [PhiGamma]
    apply div_pos
    · positivity
    · exact Real.Gamma_pos_of_pos (by positivity)
  have hprodLog (m : ℕ) := taggedKilledProcess_logMoment_product
    P e U he_meas he hU hU_ind m
  have hprodPhi (m : ℕ) := phiGamma_half_product_moment m
  have hpoint : ∀ m : ℕ, 1 ≤ m → a m =
      PhiGamma ⟨(m : ℝ) / 2, by
        apply Set.mem_Ioi.mpr
        have hm0 : 0 ≤ (m : ℝ) / 2 := by positivity
        linarith⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hlog := hprodLog (n + 1)
      have hphi := hprodPhi (n + 1)
      have hproducts :
          (∏ j ∈ Finset.Icc 1 (n + 1), a j) =
            ∏ j ∈ Finset.Icc 1 (n + 1),
              PhiGamma ⟨(j : ℝ) / 2, by
                apply Set.mem_Ioi.mpr
                have hj0 : 0 ≤ (j : ℝ) / 2 := by positivity
                linarith⟩ := by
        rw [hlog, hphi]
      have hprev :
          (∏ j ∈ Finset.Icc 1 n, a j) =
            ∏ j ∈ Finset.Icc 1 n,
              PhiGamma ⟨(j : ℝ) / 2, by
                apply Set.mem_Ioi.mpr
                have hj0 : 0 ≤ (j : ℝ) / 2 := by positivity
                linarith⟩ := by
        apply Finset.prod_congr rfl
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjn : j < n + 1 := Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2
        exact ih j hjn hj1
      have hprevPos : 0 < ∏ j ∈ Finset.Icc 1 n,
          PhiGamma ⟨(j : ℝ) / 2, by
            apply Set.mem_Ioi.mpr
            have hj0 : 0 ≤ (j : ℝ) / 2 := by positivity
            linarith⟩ := by
        apply Finset.prod_pos
        intro j hj
        exact hphiPos j (Finset.mem_Icc.mp hj).1
      have hlogFactorized := hlog
      have hphiFactorized := hphi
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)] at hlogFactorized
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)] at hphiFactorized
      have hproducts := hlogFactorized.trans hphiFactorized.symm
      have hlast : a (n + 1) = PhiGamma ⟨((n + 1 : ℕ) : ℝ) / 2, by
          apply Set.mem_Ioi.mpr
          have hn0 : 0 ≤ ((n + 1 : ℕ) : ℝ) / 2 := by positivity
          linarith⟩ := by
        rw [hprev] at hproducts
        exact (mul_left_cancel₀ hprevPos.ne' hproducts)
      simpa using hlast
  have hEq := hpoint k hk
  simpa only [M, a] using hEq

end LISPowerLaw.Proofs.TaggedLaw

end
