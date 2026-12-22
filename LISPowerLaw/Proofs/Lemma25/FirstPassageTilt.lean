module

public import LISPowerLaw.Proofs.Lemma25.TiltStateTail
public import LISPowerLaw.Proofs.Lemma25.TiltTransition
public import LISPowerLaw.Frozen.D83_firstPassageTime

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.Lemma25

/-- Any positive time at which the path is strictly above the level bounds
the strict first-passage infimum from above. -/
theorem firstPassage_le_time_of_state_gt
    {Ω : Type*} (η : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (x : ℝ) (t : ℝ≥0) (ht : 0 < t) (hxt : x < η t ω) :
    LISPowerLaw.firstPassageTime (fun s => η s ω) x ≤ (t : ℝ≥0∞) := by
  unfold LISPowerLaw.firstPassageTime
  exact iInf_le_of_le t (iInf_le_of_le ⟨ht, hxt⟩ le_rfl)

/-- If the strict first-passage infimum is later than `t`, the state at `t`
has not crossed the level. -/
theorem firstPassage_gt_time_state_le
    {Ω : Type*} (η : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (x : ℝ) (t : ℝ≥0) (ht : 0 < t)
    (hS : LISPowerLaw.firstPassageTime (fun s => η s ω) x > (t : ℝ≥0∞)) :
    η t ω ≤ x := by
  by_contra h
  have hxt : x < η t ω := lt_of_not_ge h
  have htmem : t ∈ {s : ℝ≥0 | 0 < s ∧ x < η s ω} := ⟨ht, hxt⟩
  have hInf : LISPowerLaw.firstPassageTime (fun s => η s ω) x ≤ (t : ℝ≥0∞) := by
    unfold LISPowerLaw.firstPassageTime
    exact iInf_le_of_le t (iInf_le_of_le htmem le_rfl)
  exact (not_lt_of_ge hInf) hS
/-- A nondecreasing path is already above the level at every time strictly
after its strict first-passage infimum. -/
theorem firstPassage_state_gt_after_inf
    {Ω : Type*} (η : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (x : ℝ) (t : ℝ≥0)
    (hmono : Monotone (fun s : ℝ≥0 => η s ω))
    (hS : LISPowerLaw.firstPassageTime (fun s => η s ω) x < (t : ℝ≥0∞)) :
    x < η t ω := by
  by_contra hxt
  have hlower : (t : ℝ≥0∞) ≤
      LISPowerLaw.firstPassageTime (fun s => η s ω) x := by
    unfold LISPowerLaw.firstPassageTime
    apply le_iInf
    intro s
    apply le_iInf
    intro hs
    by_contra hst
    have hst'' : s < t := by exact_mod_cast (lt_of_not_ge hst)
    have hst' : s ≤ t := hst''.le
    have hηst := hmono hst'
    linarith [hs.2]
  exact (not_lt_of_ge hlower) hS

/-- Right continuity turns strict lower bounds immediately after a time into
a weak lower bound at that time. -/
theorem continuousWithinAt_ge_of_gt_right
    {f : ℝ≥0 → ℝ} {t : ℝ≥0} {x : ℝ}
    (hcont : ContinuousWithinAt f (Set.Ici t) t)
    (hgt : ∀ u : ℝ≥0, t < u → x < f u) :
    x ≤ f t := by
  have hcont' := hcont.mono Set.Ioi_subset_Ici_self
  have hbound : ∀ᶠ u in 𝓝[>] t, x ≤ f u := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (hgt u hu).le
  exact ge_of_tendsto hcont' hbound

/-- At a finite strict first-passage infimum, a right-continuous nondecreasing
path has reached at least the level. -/
theorem firstPassage_state_ge_level_of_ne_top
    {Ω : Type*} (η : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (x : ℝ) (hmono : Monotone (fun t : ℝ≥0 => η t ω))
    (hcont : ∀ t : ℝ≥0,
      ContinuousWithinAt (fun s : ℝ≥0 => η s ω) (Set.Ici t) t)
    (hne : LISPowerLaw.firstPassageTime (fun s => η s ω) x ≠ ⊤) :
    x ≤ η (LISPowerLaw.firstPassageTime (fun s => η s ω) x).toNNReal ω := by
  let S := LISPowerLaw.firstPassageTime (fun s => η s ω) x
  let τ := S.toNNReal
  have hcast : (τ : ℝ≥0∞) = S := by
    dsimp [τ, S]
    exact ENNReal.coe_toNNReal hne
  apply continuousWithinAt_ge_of_gt_right (hcont τ)
  intro u hu
  have hSu : S < (u : ℝ≥0∞) := by
    rw [← hcast]
    exact_mod_cast hu
  have hcross := firstPassage_state_gt_after_inf η ω x u hmono hSu
  simpa [S, τ] using hcross

/-- Before its strict first-passage infimum, a monotone subordinator path is
at most the level; hence its left limit at passage is also at most the level. -/
theorem firstPassage_leftLimit_le_level_of_finite
    {Ω : Type*} (η : ℝ≥0 → Ω → ℝ) (ω : Ω) (x : ℝ)
    (hx : 0 ≤ x) (hzero : η 0 ω = 0)
    (hmono : Monotone (fun t : ℝ≥0 => η t ω))
    (hne : LISPowerLaw.firstPassageTime (fun s => η s ω) x ≠ ⊤) :
    Function.leftLim (fun t : ℝ≥0 => η t ω)
      (LISPowerLaw.firstPassageTime (fun s => η s ω) x).toNNReal ≤ x := by
  let S := LISPowerLaw.firstPassageTime (fun s => η s ω) x
  let τ := S.toNNReal
  have hcast : (τ : ℝ≥0∞) = S := by
    dsimp [τ, S]
    exact ENNReal.coe_toNNReal hne
  have hbefore : ∀ t : ℝ≥0, t < τ → η t ω ≤ x := by
    intro t ht
    by_cases ht0 : t = 0
    · simpa [ht0, hzero] using hx
    · have htpos : 0 < t := lt_of_le_of_ne bot_le (Ne.symm ht0)
      have hSt : (t : ℝ≥0∞) < S := by
        rw [← hcast]
        exact_mod_cast ht
      exact firstPassage_gt_time_state_le η ω x t htpos hSt
  change Function.leftLim (fun t : ℝ≥0 => η t ω) τ ≤ x
  by_cases hτ0 : τ = 0
  · rw [hτ0]
    rw [leftLim_eq_of_eq_bot (fun t : ℝ≥0 => η t ω) (by simp)]
    simpa [hzero] using hx
  · have hbound : ∀ᶠ t in 𝓝[<] τ, η t ω ≤ x := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hbefore t ht
    have hτpos : 0 < τ := lt_of_le_of_ne bot_le (Ne.symm hτ0)
    have hneBot : NeBot (𝓝[<] τ) := nhdsLT_neBot_of_exists_lt ⟨0, hτpos⟩
    exact @le_of_tendsto ℝ ℝ≥0 inferInstance inferInstance inferInstance
      (fun t : ℝ≥0 => η t ω) (Function.leftLim (fun t => η t ω) τ) x
      (𝓝[<] τ) hneBot (Monotone.tendsto_leftLim hmono τ) hbound
/-- A positive-level overshoot occurs at a positive-time path jump, and its
jump size exceeds the overshoot threshold. -/
theorem firstPassage_overshoot_forces_positive_jump
    {Ω : Type*} (η : ℝ≥0 → Ω → ℝ) (ω : Ω) (x y : ℝ)
    (hx : 0 < x) (hy : 0 ≤ y) (hzero : η 0 ω = 0)
    (hmono : Monotone (fun t : ℝ≥0 => η t ω))
    (hne : LISPowerLaw.firstPassageTime (fun s => η s ω) x ≠ ⊤)
    (hover : x + y < η
      (LISPowerLaw.firstPassageTime (fun s => η s ω) x).toNNReal ω) :
    0 < (LISPowerLaw.firstPassageTime (fun s => η s ω) x).toNNReal ∧
      Function.leftLim (fun t : ℝ≥0 => η t ω)
          (LISPowerLaw.firstPassageTime (fun s => η s ω) x).toNNReal <
        η (LISPowerLaw.firstPassageTime (fun s => η s ω) x).toNNReal ω ∧
      x + y - Function.leftLim (fun t : ℝ≥0 => η t ω)
          (LISPowerLaw.firstPassageTime (fun s => η s ω) x).toNNReal <
        η (LISPowerLaw.firstPassageTime (fun s => η s ω) x).toNNReal ω -
          Function.leftLim (fun t : ℝ≥0 => η t ω)
            (LISPowerLaw.firstPassageTime (fun s => η s ω) x).toNNReal := by
  let τ := (LISPowerLaw.firstPassageTime (fun s => η s ω) x).toNNReal
  have hleft : Function.leftLim (fun t : ℝ≥0 => η t ω) τ ≤ x :=
    firstPassage_leftLimit_le_level_of_finite η ω x hx.le hzero hmono hne
  have hτpos : 0 < τ := by
    by_contra hnot
    have hτle : τ ≤ 0 := le_of_not_gt hnot
    have hτzero : τ = 0 := le_antisymm hτle bot_le
    have hstate : η τ ω = 0 := by simpa [hτzero] using hzero
    rw [hstate] at hover
    linarith
  refine ⟨hτpos, ?_, ?_⟩
  · exact lt_of_le_of_lt hleft (lt_of_le_of_lt (by linarith) hover)
  · linarith
/-- Exponential Markov inequality for the lower tail of a subordinator state. -/
theorem subordinator_state_lower_tail_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) (q : ℝ) (hq : 0 < q)
    (t : ℝ≥0) (x : ℝ) :
    P {ω | η t ω ≤ x} ≤ ENNReal.ofReal (Real.exp
      (q * x - (t : ℝ) * ∫ z, 1 - Real.exp (-q * (z : ℝ)) ∂ν)) := by
  let A : Set Ω := {ω | η t ω ≤ x}
  let C : ℝ := Real.exp (q * x)
  let L : ℝ := ∫ z, 1 - Real.exp (-q * (z : ℝ)) ∂ν
  have htime := subordinator_time_aemeasurable P η ν hη t
  have hLap := hη.2.2.2.2 t q hq.le
  have hpoint : ∀ ω ∈ A,
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal C *
        ENNReal.ofReal (Real.exp (-q * η t ω)) := by
    intro ω hω
    have hreal : 1 ≤ Real.exp (q * x) * Real.exp (-q * η t ω) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      calc
        0 ≤ q * (x - η t ω) := mul_nonneg hq.le (sub_nonneg.mpr hω)
        _ = q * x + -q * η t ω := by ring
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    simpa [C] using ENNReal.ofReal_le_ofReal hreal
  have hG : AEMeasurable
      (fun ω => ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-q * η t ω)))
      (P.restrict A) := by
    have hE : AEMeasurable
        (fun ω => ENNReal.ofReal (Real.exp (-q * η t ω))) P :=
      ENNReal.measurable_ofReal.comp_aemeasurable hLap.1.aemeasurable
    exact hE.const_mul _ |>.restrict
  have hLaplin : ∫⁻ ω, ENNReal.ofReal (Real.exp (-q * η t ω)) ∂P =
      ENNReal.ofReal (Real.exp (-(t : ℝ) * L)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hLap.1
      (Filter.Eventually.of_forall fun ω => Real.exp_nonneg _), hLap.2.2]
  calc
    P A = ∫⁻ ω in A, (1 : ℝ≥0∞) ∂P := by rw [setLIntegral_one]
    _ ≤ ∫⁻ ω in A, ENNReal.ofReal C *
        ENNReal.ofReal (Real.exp (-q * η t ω)) ∂P :=
          setLIntegral_mono_ae hG (Filter.Eventually.of_forall fun ω => fun hω => hpoint ω hω)
    _ ≤ ∫⁻ ω, ENNReal.ofReal C *
        ENNReal.ofReal (Real.exp (-q * η t ω)) ∂P :=
          setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal C *
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-q * η t ω)) ∂P := by
          simpa only [Function.comp_apply] using
            (lintegral_const_mul'' (μ := P) (ENNReal.ofReal C)
              (ENNReal.measurable_ofReal.comp_aemeasurable hLap.1.aemeasurable))
    _ = ENNReal.ofReal (Real.exp (q * x - (t : ℝ) * L)) := by
          rw [hLaplin, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          apply congrArg ENNReal.ofReal
          calc
            C * Real.exp (-(t : ℝ) * L) =
                Real.exp (q * x) * Real.exp (-(t : ℝ) * L) := by rfl
            _ = Real.exp (q * x + -(t : ℝ) * L) := by rw [← Real.exp_add]
            _ = Real.exp (q * x - (t : ℝ) * L) := by congr 1; ring
    _ = _ := by rfl
/-- Exponential lower-tail control for the event that the level has not been
crossed by a fixed positive time. -/
theorem firstPassage_survival_lower_tail_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) (q : ℝ) (hq : 0 < q)
    (n : ℝ≥0) (hn : 0 < n) (x : ℝ) :
    P {ω : Ω | LISPowerLaw.firstPassageTime (fun s => η s ω) x > (n : ℝ≥0∞)} ≤
      ENNReal.ofReal (Real.exp
        (q * x - (n : ℝ) * ∫ z, 1 - Real.exp (-q * (z : ℝ)) ∂ν)) := by
  have hsubset :
      {ω : Ω | LISPowerLaw.firstPassageTime (fun s => η s ω) x > (n : ℝ≥0∞)} ⊆
        {ω : Ω | η n ω ≤ x} := by
    intro ω hω
    exact firstPassage_gt_time_state_le η ω x n hn hω
  calc
    P {ω : Ω | LISPowerLaw.firstPassageTime (fun s => η s ω) x > (n : ℝ≥0∞)} ≤
        P {ω : Ω | η n ω ≤ x} := measure_mono hsubset
    _ ≤ ENNReal.ofReal (Real.exp
        (q * x - (n : ℝ) * ∫ z, 1 - Real.exp (-q * (z : ℝ)) ∂ν)) :=
          subordinator_state_lower_tail_bound P η ν hη q hq n x

/-- A nonzero Lévy measure gives a strictly positive Laplace exponent. -/
theorem subordinator_laplace_exponent_pos
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) (hν : ν ≠ 0)
    (q : ℝ) (hq : 0 < q) :
    0 < ∫ z, 1 - Real.exp (-q * (z : ℝ)) ∂ν := by
  let f : Set.Ioi (0 : ℝ) → ℝ := fun z => 1 - Real.exp (-q * (z : ℝ))
  have hLap := hη.2.2.2.2 0 q hq.le
  have hfint : Integrable f ν := by simpa [f] using hLap.2.1
  have hfnonneg : 0 ≤ f := by
    intro z
    dsimp [f]
    have hz : -q * (z : ℝ) < 0 := by nlinarith [mul_pos hq z.property]
    exact sub_nonneg.mpr ((Real.exp_lt_one_iff).2 hz).le
  have hsupport : Function.support f = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro z
    change f z ≠ 0
    dsimp [f]
    have hz : -q * (z : ℝ) < 0 := by nlinarith [mul_pos hq z.property]
    exact ne_of_gt (sub_pos.mpr ((Real.exp_lt_one_iff).2 hz))
  have hmeasure : 0 < ν (Function.support f) := by
    rw [hsupport]
    apply pos_iff_ne_zero.mpr
    intro huniv
    exact hν (Measure.measure_univ_eq_zero.mp huniv)
  exact (integral_pos_iff_support_of_nonneg hfnonneg hfint).2 hmeasure

/-- A subordinator with nonzero Lévy measure crosses every fixed level in
finite time almost surely. -/
theorem firstPassage_finite_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) (hν : ν ≠ 0) (x : ℝ) :
    P {ω : Ω | LISPowerLaw.firstPassageTime (fun s => η s ω) x = ⊤} = 0 := by
  let L : ℝ := ∫ z, 1 - Real.exp (-(1 : ℝ) * (z : ℝ)) ∂ν
  have hL : 0 < L := by
    simpa [L] using subordinator_laplace_exponent_pos P η ν hη hν 1 zero_lt_one
  have hlin : Tendsto (fun n : ℕ => x - (n : ℝ) * L) atTop atBot := by
    rw [tendsto_atTop_atBot]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt ((x - b) / L)
    refine ⟨N, ?_⟩
    intro n hn
    have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmul' : (N : ℝ) * L ≤ (n : ℝ) * L :=
      mul_le_mul_of_nonneg_right hNle hL.le
    have hstrict : x - (N : ℝ) * L < b := by
      have hN' : x - b < (N : ℝ) * L := (div_lt_iff₀ hL).mp hN
      linarith
    linarith
  have hexp : Tendsto (fun n : ℕ => Real.exp (x - (n : ℝ) * L)) atTop (𝓝 0) := by
    exact Real.tendsto_exp_atBot.comp hlin
  have hbound : Tendsto
      (fun n : ℕ => ENNReal.ofReal (Real.exp (x - (n : ℝ) * L))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hexp
  have hmeasure_le : ∀ᶠ n : ℕ in atTop,
      P {ω : Ω | LISPowerLaw.firstPassageTime (fun s => η s ω) x = ⊤} ≤
        ENNReal.ofReal (Real.exp (x - (n : ℝ) * L)) := by
    filter_upwards [eventually_atTop.2 ⟨1, fun n hn => hn⟩] with n hn
    have hsubset :
        {ω : Ω | LISPowerLaw.firstPassageTime (fun s => η s ω) x = ⊤} ⊆
          {ω : Ω | LISPowerLaw.firstPassageTime (fun s => η s ω) x >
            (n : ℝ≥0∞)} := by
      intro ω hω
      change LISPowerLaw.firstPassageTime (fun s => η s ω) x = ⊤ at hω
      change LISPowerLaw.firstPassageTime (fun s => η s ω) x > (n : ℝ≥0∞)
      rw [hω]
      exact ENNReal.coe_lt_top
    have htail := firstPassage_survival_lower_tail_bound P η ν hη 1 zero_lt_one
      (n : ℝ≥0) (by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)) x
    exact (measure_mono hsubset).trans (by simpa [L] using htail)
  exact le_antisymm (ge_of_tendsto hbound hmeasure_le) bot_le

/-- Almost surely, the path has reached the level at its finite strict
first-passage infimum. -/
theorem firstPassage_state_ge_level_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν) (hν : ν ≠ 0) (x : ℝ) :
    ∀ᵐ ω ∂P, x ≤ η (LISPowerLaw.firstPassageTime (fun s => η s ω) x).toNNReal ω := by
  have hfinite : ∀ᵐ ω ∂P,
      LISPowerLaw.firstPassageTime (fun s => η s ω) x ≠ ⊤ := by
    rw [ae_iff]
    simpa using firstPassage_finite_ae P η ν hη hν x
  filter_upwards [hfinite, hη.2.1] with ω hfinite hpath
  exact firstPassage_state_ge_level_of_ne_top η ω x hpath.2.1 hpath.2.2 hfinite
/-- Change of measure at the first crossing on a two point time grid.  The two
equalities correspond to crossing at the first observation and crossing only
at the second observation. -/
theorem finite_tilt_two_time_firstPassage_change_measure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν)
    {a aStar : ℝ} (haStar : 0 < aStar)
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
    (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a)
    (s t n : ℝ≥0) (hst : s ≤ t) (htn : t ≤ n)
    (x b : ℝ) :
    (∫ ω, (if x < η s ω then Real.exp (-(aStar + b) * η s ω) else 0)
        ∂(finiteTiltMeasure P η a aStar n) =
      ∫ ω, (if x < η s ω then Real.exp (-a * (s : ℝ) - b * η s ω) else 0) ∂P) ∧
    (∫ ω, (if η s ω ≤ x ∧ x < η t ω then
        Real.exp (-(aStar + b) * η t ω) else 0)
        ∂(finiteTiltMeasure P η a aStar n) =
      ∫ ω, (if η s ω ≤ x ∧ x < η t ω then
        Real.exp (-a * (t : ℝ) - b * η t ω) else 0) ∂P) := by
  let φ₁ : ℝ → ℝ := fun y => if x < y then Real.exp (-(aStar + b) * y) else 0
  let φ₂ : ℝ × ℝ → ℝ := fun y =>
    if y.1 ≤ x ∧ x < y.2 then Real.exp (-(aStar + b) * y.2) else 0
  have hφ₁ : Measurable φ₁ := by
    apply Measurable.ite (measurableSet_lt measurable_const measurable_id)
    · fun_prop
    · exact measurable_const
  have hφ₂ : Measurable φ₂ := by
    apply Measurable.ite ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const measurable_snd))
    · fun_prop
    · exact measurable_const
  have hM₁ := finite_tilt_marginal_consistent
    P η ν hη haStar hext hval s n (le_trans hst htn) φ₁ hφ₁
  have hW₁ := finite_tilt_integral_eq_weighted_integral
    P η ν hη haStar hext hval s (fun ω => φ₁ (η s ω))
  have hM₂ := finite_tilt_pair_marginal_consistent
    P η ν hη haStar hext hval s t n hst htn φ₂ hφ₂
  have hW₂ := finite_tilt_integral_eq_weighted_integral
    P η ν hη haStar hext hval t
      (fun ω => φ₂ (η s ω, η t ω))
  constructor
  · calc
      _ = ∫ ω, φ₁ (η s ω) ∂(finiteTiltMeasure P η a aStar s) := by
            simpa [φ₁] using hM₁
      _ = ∫ ω, Real.exp (aStar * η s ω - (s : ℝ) * a) *
            φ₁ (η s ω) ∂P := by
            simpa [finiteTiltMeasure] using hW₁
      _ = _ := by
            apply integral_congr_ae
            filter_upwards with ω
            dsimp [φ₁]
            by_cases hcross : x < η s ω
            · simp [hcross]
              rw [← Real.exp_add]
              congr 1
              ring
            · simp [hcross]
  · calc
      _ = ∫ ω, φ₂ (η s ω, η t ω) ∂(finiteTiltMeasure P η a aStar t) := by
            simpa [φ₂] using hM₂
      _ = ∫ ω, Real.exp (aStar * η t ω - (t : ℝ) * a) *
            φ₂ (η s ω, η t ω) ∂P := by
            simpa [finiteTiltMeasure] using hW₂
      _ = _ := by
            apply integral_congr_ae
            filter_upwards with ω
            dsimp [φ₂]
            by_cases hcross : η s ω ≤ x ∧ x < η t ω
            · simp [hcross]
              rw [← Real.exp_add]
              congr 1
              ring
            · simp [hcross]

/-- Summing the two observation crossing identity over the intervals of an
arbitrary finite increasing time grid preserves the change of measure. -/
theorem finite_tilt_grid_firstPassage_change_measure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν)
    {a aStar : ℝ} (haStar : 0 < aStar)
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
    (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a)
    (m : ℕ) (times : ℕ → ℝ≥0) (n : ℝ≥0)
    (hinc : ∀ i, times i ≤ times (i + 1))
    (horizon : ∀ i, i < m → times (i + 1) ≤ n)
    (x b : ℝ) :
    (∑ i ∈ Finset.range m, ∫ ω,
      (if η (times i) ω ≤ x ∧ x < η (times (i + 1)) ω then
        Real.exp (-(aStar + b) * η (times (i + 1)) ω) else 0)
      ∂(finiteTiltMeasure P η a aStar n)) =
    ∑ i ∈ Finset.range m, ∫ ω,
      (if η (times i) ω ≤ x ∧ x < η (times (i + 1)) ω then
        Real.exp (-a * (times (i + 1) : ℝ) - b * η (times (i + 1)) ω) else 0)
      ∂P := by
  apply Finset.sum_congr rfl
  intro i hi
  have htimes : times i ≤ times (i + 1) := hinc i
  have htime : times (i + 1) ≤ n := horizon i (Finset.mem_range.mp hi)
  exact (finite_tilt_two_time_firstPassage_change_measure
    P η ν hη haStar hext hval (times i) (times (i + 1)) n htimes htime x b).2

/-- Along a nondecreasing path, at most one adjacent interval of an increasing
grid can contain the first strict crossing. -/
theorem finite_grid_firstPassage_crossing_unique
    {Ω : Type*} (η : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (m : ℕ) (times : ℕ → ℝ≥0)
    (hinc : ∀ i, times i ≤ times (i + 1))
    (hmono : Monotone (fun t : ℝ≥0 => η t ω)) (x : ℝ) :
    ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m,
      (η (times i) ω ≤ x ∧ x < η (times (i + 1)) ω) →
      (η (times j) ω ≤ x ∧ x < η (times (j + 1)) ω) → i = j := by
  have htimes : Monotone times := monotone_nat_of_le_succ hinc
  intro i hi j hj hci hcj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have htime : times (i + 1) ≤ times j := htimes (Nat.succ_le_of_lt hij)
    have hstate := hmono htime
    have hle : η (times (i + 1)) ω ≤ x := hstate.trans hcj.1
    exact (not_lt_of_ge hle) hci.2
  · have htime : times (j + 1) ≤ times i := htimes (Nat.succ_le_of_lt hji)
    have hstate := hmono htime
    have hle : η (times (j + 1)) ω ≤ x := hstate.trans hci.1
    exact (not_lt_of_ge hle) hcj.2

/-- A finite sequence that starts below the level and ends above it has an
adjacent strict crossing. -/
theorem finite_grid_firstPassage_crossing_exists
    {Ω : Type*} (η : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (m : ℕ) (times : ℕ → ℝ≥0) (x : ℝ)
    (hstart : η (times 0) ω ≤ x) (hend : x < η (times m) ω) :
    ∃ i ∈ Finset.range m,
      η (times i) ω ≤ x ∧ x < η (times (i + 1)) ω := by
  revert hstart hend
  induction m with
  | zero =>
      intro hstart hend
      exact False.elim ((not_lt_of_ge hstart) hend)
  | succ m ih =>
      intro hstart hend
      by_cases hmid : x < η (times m) ω
      · obtain ⟨i, hi, hcross⟩ := ih hstart hmid
        exact ⟨i, Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hi)
          (Nat.lt_succ_self m)), hcross⟩
      · refine ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), ?_, hend⟩
        exact le_of_not_gt hmid

/-- On a monotone path, the adjacent grid interval containing a strict
first-passage crossing is unique. Its exponentially weighted crossing
contribution is therefore bounded by the weight at the level. -/
theorem finite_grid_firstPassage_weight_sum_le
    {Ω : Type*} (η : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (times : ℕ → ℝ≥0) (htimes : Monotone times)
    (hηmono : Monotone (fun t : ℝ≥0 => η t ω))
    (m : ℕ) (x c : ℝ) (hc : 0 < c) :
    (∑ i ∈ Finset.range m,
      if η (times i) ω ≤ x ∧ x < η (times (i + 1)) ω then
        Real.exp (-c * η (times (i + 1)) ω) else 0) ≤ Real.exp (-c * x) := by
  have hseq : Monotone (fun i : ℕ => η (times i) ω) := by
    intro i j hij
    exact hηmono (htimes hij)
  induction m with
  | zero => simp; positivity
  | succ m ih =>
      rw [Finset.sum_range_succ]
      by_cases hmid : η (times m) ω ≤ x
      · have hprior : ∀ i ∈ Finset.range m,
            ¬ (η (times i) ω ≤ x ∧ x < η (times (i + 1)) ω) := by
          intro i hi hcross
          have hstep : i + 1 ≤ m := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
          have hend := hseq hstep
          exact (not_lt_of_ge (hend.trans hmid)) hcross.2
        have hpriorSum : (∑ i ∈ Finset.range m,
              if η (times i) ω ≤ x ∧ x < η (times (i + 1)) ω then
                Real.exp (-c * η (times (i + 1)) ω) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          simp [hprior i hi]
        rw [hpriorSum]
        by_cases hend : x < η (times (m + 1)) ω
        · have hcond : η (times m) ω ≤ x ∧ x < η (times (m + 1)) ω :=
            ⟨hmid, hend⟩
          have hbound : Real.exp (-c * η (times (m + 1)) ω) ≤ Real.exp (-c * x) := by
            apply Real.exp_le_exp.mpr
            exact mul_le_mul_of_nonpos_left (le_of_lt hend) (by linarith)
          simpa [hcond] using hbound
        · have hcond : ¬ (η (times m) ω ≤ x ∧ x < η (times (m + 1)) ω) :=
            fun h => hend h.2
          have hzero : 0 ≤ Real.exp (-c * x) := (Real.exp_pos _).le
          simpa [hcond] using hzero
      · have hmid' : x < η (times m) ω := lt_of_not_ge hmid
        have hterm : ¬ (η (times m) ω ≤ x ∧ x < η (times (m + 1)) ω) := by
          intro hcross
          exact (not_le_of_gt hmid') hcross.1
        have hIH := ih
        simpa [hterm] using hIH

/-- Integrating the finite-grid crossing estimate preserves its level bound
under any probability law with monotone nonnegative paths. -/
theorem finite_grid_firstPassage_weight_integral_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (η : ℝ≥0 → Ω → ℝ) (times : ℕ → ℝ≥0) (htimes : Monotone times)
    (m : ℕ) (x c : ℝ)
    (hc : 0 < c)
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun t : ℝ≥0 => η t ω))
    (hnonneg : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ η (times (i + 1)) ω)
    (hmeas : ∀ i, AEMeasurable (η (times i) : Ω → ℝ) μ) :
    (∑ i ∈ Finset.range m, ∫ ω,
      if η (times i) ω ≤ x ∧ x < η (times (i + 1)) ω then
        Real.exp (-c * η (times (i + 1)) ω) else 0 ∂μ) ≤ Real.exp (-c * x) := by
  let f : ℕ → Ω → ℝ := fun i ω =>
    if η (times i) ω ≤ x ∧ x < η (times (i + 1)) ω then
      Real.exp (-c * η (times (i + 1)) ω) else 0
  have hfmeas (i : ℕ) : AEMeasurable (f i) μ := by
    let φ : ℝ × ℝ → ℝ := fun z =>
      if z.1 ≤ x ∧ x < z.2 then Real.exp (-c * z.2) else 0
    have hφ : Measurable φ := by
      apply Measurable.ite
        ((measurableSet_le measurable_fst measurable_const).inter
          (measurableSet_lt measurable_const measurable_snd))
      · fun_prop
      · exact measurable_const
    have hpair : AEMeasurable (fun ω => (η (times i) ω, η (times (i + 1)) ω)) μ :=
      (hmeas i).prodMk (hmeas (i + 1))
    exact hφ.comp_aemeasurable hpair
  have hfint (i : ℕ) : Integrable (f i) μ := by
    apply Integrable.of_bound (hfmeas i).aestronglyMeasurable 1
    filter_upwards [hnonneg i] with ω hω
    change ‖if η (times i) ω ≤ x ∧ x < η (times (i + 1)) ω then
      Real.exp (-c * η (times (i + 1)) ω) else 0‖ ≤ 1
    by_cases hcross : η (times i) ω ≤ x ∧ x < η (times (i + 1)) ω
    · have hexp : Real.exp (-c * η (times (i + 1)) ω) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc.le hω])
      simpa [hcross, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hexp
    · simp [hcross]
  have hsumint : Integrable (fun ω => ∑ i ∈ Finset.range m, f i ω) μ := by
    have hsum : ∀ s : Finset ℕ, Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
          have heq : (fun ω => ∑ j ∈ insert i s, f j ω) =
              fun ω => f i ω + ∑ j ∈ s, f j ω := by
            funext ω
            exact Finset.sum_insert hi
          rw [heq]
          exact (hfint i).add ih
    exact hsum (Finset.range m)
  have hpoint : ∀ᵐ ω ∂μ,
      (∑ i ∈ Finset.range m, f i ω) ≤ Real.exp (-c * x) := by
    filter_upwards [hmono] with ω hω
    exact finite_grid_firstPassage_weight_sum_le η ω times htimes hω m x c hc
  calc
    (∑ i ∈ Finset.range m, ∫ ω, f i ω ∂μ) =
        ∫ ω, ∑ i ∈ Finset.range m, f i ω ∂μ := by
          symm
          exact integral_finsetSum (Finset.range m) (fun i hi => hfint i)
    _ ≤ ∫ _ω, Real.exp (-c * x) ∂μ :=
          integral_mono_ae hsumint (integrable_const _) hpoint
    _ = Real.exp (-c * x) := by simp

/-- Under a finite-horizon Esscher tilt, the weighted contributions from all
strict first-passage intervals of an increasing finite grid sum to at most
the exponential weight at the level. -/
theorem finite_tilt_grid_firstPassage_weight_integral_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : ℝ≥0 → Ω → ℝ) (ν : Measure (Set.Ioi (0 : ℝ)))
    (hη : IsSubordinatorLM η P ν)
    {a aStar : ℝ} (_ha : 0 ≤ a) (haStar : 0 < aStar)
    (hext : Integrable
      (fun z : Set.Ioi (0 : ℝ) => Real.exp (aStar * z) - 1) ν)
    (hval : ∫ z, (1 - Real.exp (aStar * (z : ℝ))) ∂ν = -a)
    (m : ℕ) (times : ℕ → ℝ≥0) (n : ℝ≥0)
    (hinc : ∀ i, times i ≤ times (i + 1))
    (horizon : ∀ i, i < m → times (i + 1) ≤ n)
    (x b : ℝ) (hc : 0 < aStar + b) :
    (∑ i ∈ Finset.range m, ∫ ω,
      if η (times i) ω ≤ x ∧ x < η (times (i + 1)) ω then
        Real.exp (-a * (times (i + 1) : ℝ) - b * η (times (i + 1)) ω) else 0
      ∂P) ≤ Real.exp (-(aStar + b) * x) := by
  let Q : Measure Ω := finiteTiltMeasure P η a aStar n
  have hQprob : IsProbabilityMeasure Q := by
    dsimp [Q, finiteTiltMeasure]
    exact finite_tilt_measure_isProbabilityMeasure P η ν hη haStar hext hval n
  have hQac : Q ≪ P := by
    change (P.withDensity (fun ω => ENNReal.ofReal
      (Real.exp (aStar * η n ω - (n : ℝ) * a)))) ≪ P
    exact MeasureTheory.withDensity_absolutelyContinuous P _
  have hmonoP : ∀ᵐ ω ∂P, Monotone (fun t : ℝ≥0 => η t ω) := by
    filter_upwards [hη.2.1] with ω hω
    exact hω.2.1
  have hmonoQ : ∀ᵐ ω ∂Q, Monotone (fun t : ℝ≥0 => η t ω) := by
    rw [ae_iff]
    exact hQac (ae_iff.mp hmonoP)
  have hnonnegQ (i : ℕ) : ∀ᵐ ω ∂Q, 0 ≤ η (times (i + 1)) ω := by
    have hpath : ∀ᵐ ω ∂Q,
        η 0 ω = 0 ∧ Monotone (fun t : ℝ≥0 => η t ω) := by
      have hpathP : ∀ᵐ ω ∂P,
          η 0 ω = 0 ∧ Monotone (fun t : ℝ≥0 => η t ω) := by
        filter_upwards [hη.2.1] with ω hω
        exact ⟨hω.1, hω.2.1⟩
      rw [ae_iff]
      exact hQac (ae_iff.mp hpathP)
    filter_upwards [hpath] with ω hω
    have htime : (0 : ℝ≥0) ≤ times (i + 1) := bot_le
    simpa [hω.1] using hω.2 htime
  have hstateQ (i : ℕ) : AEMeasurable (η (times i)) Q :=
    (subordinator_time_aemeasurable P η ν hη (times i)).mono_ac hQac
  have htimes : Monotone times := monotone_nat_of_le_succ hinc
  have hqbound := @finite_grid_firstPassage_weight_integral_le Ω _ Q hQprob
    η times htimes m x (aStar + b) hc hmonoQ hnonnegQ hstateQ
  have hchange := finite_tilt_grid_firstPassage_change_measure P η ν hη haStar hext hval
    m times n hinc horizon x b
  calc
    _ = ∑ i ∈ Finset.range m, ∫ ω,
        if η (times i) ω ≤ x ∧ x < η (times (i + 1)) ω then
          Real.exp (-(aStar + b) * η (times (i + 1)) ω) else 0 ∂Q := by
            simpa [Q] using hchange.symm
    _ ≤ Real.exp (-(aStar + b) * x) := hqbound
end LISPowerLaw.Proofs.Lemma25

end
