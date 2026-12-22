module

public import LISPowerLaw.Frozen.D83_firstPassageTime
public import LISPowerLaw.Frozen.D63_taggedFragmentLength
public import LISPowerLaw.Frozen.S95_taggedMarkedJumpMeasure_clock_ne_top
public import LISPowerLaw.Proofs.BalancedPoisson.PoissonBand

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- A time at which the process is strictly above the level bounds its first
passage infimum from above. -/
theorem firstPassageTime_le_of_above
    (ξ : ℝ≥0 → ℝ) (x : ℝ) {u : ℝ≥0} (hu : 0 < u) (hxu : x < ξ u) :
    firstPassageTime ξ x ≤ (u : ℝ≥0∞) := by
  unfold firstPassageTime
  exact iInf_le_of_le u (iInf_le_of_le ⟨hu, hxu⟩ le_rfl)

/-- The Lamperti exponential event is a strict crossing of the logarithmic
level used by `firstPassageTime`. -/
theorem log_inv_lt_of_exp_neg_lt {z ε : ℝ}
    (h : Real.exp (-z) < ε) : Real.log (1 / ε) < z := by
  have hlog := Real.log_lt_log (Real.exp_pos (-z)) h
  rw [Real.log_exp] at hlog
  have htarget : Real.log (1 / ε) = -Real.log ε := by
    rw [one_div, Real.log_inv]
  rw [htarget]
  linarith

/-- A small Lamperti exponential at a positive time places the level's first
passage before that time. -/
theorem firstPassageTime_le_of_exp_neg_lt
    (ξ : ℝ≥0 → ℝ) (ε : ℝ) {u : ℝ≥0} (hu : 0 < u)
    (h : Real.exp (-ξ u) < ε) :
    firstPassageTime ξ (Real.log (1 / ε)) ≤ (u : ℝ≥0∞) := by
  apply firstPassageTime_le_of_above ξ (Real.log (1 / ε)) hu
  exact log_inv_lt_of_exp_neg_lt h

/-- When the process starts at zero and `ε < 1`, exponential smallness at a
finite time itself certifies that the time is positive, so it bounds the first
passage without a separate positivity hypothesis. -/
theorem firstPassageTime_le_of_exp_neg_lt_of_zero
    (ξ : ℝ≥0 → ℝ) (ε : ℝ) (u : ℝ≥0) (hzero : ξ 0 = 0)
    (hε1 : ε < 1)
    (h : Real.exp (-ξ u) < ε) :
    firstPassageTime ξ (Real.log (1 / ε)) ≤ (u : ℝ≥0∞) := by
  have hu : 0 < u := by
    by_contra hnot
    have hu0 : u = 0 := le_antisymm (le_of_not_gt hnot) bot_le
    subst u
    simp [hzero] at h
    linarith
  exact firstPassageTime_le_of_exp_neg_lt ξ ε hu h

private theorem iInf_prop_lt_iff {α : Type*} [CompleteLinearOrder α]
    (p : Prop) [Decidable p] (a b : α) : (⨅ _ : p, a) < b ↔ p ∧ a < b := by
  by_cases hp : p <;> simp [hp]

/-- The first-passage infimum lies below a time precisely when a strict
crossing occurs before that time. -/
theorem firstPassageTime_lt_iff_exists_crossing
    (ξ : ℝ≥0 → ℝ) (x : ℝ) (t : ℝ≥0∞) :
    firstPassageTime ξ x < t ↔
      ∃ s : ℝ≥0, 0 < s ∧ x < ξ s ∧ (s : ℝ≥0∞) < t := by
  unfold firstPassageTime
  change (⨅ s : ℝ≥0, ⨅ (_ : 0 < s ∧ x < ξ s), (s : ℝ≥0∞)) < t ↔ _
  rw [iInf_lt_iff]
  simp only [iInf_prop_lt_iff, and_assoc]
/-- The tagged Lamperti clock is strictly increasing between two nonnegative
heights when the tagged fragment at the larger height is alive. -/
theorem taggedLampertiClock_strict_of_lt
    (e : C(I, ℝ)) (t : I) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbpos : 0 < taggedFragmentLength e t b) :
    taggedLampertiClock e t ⟨a, ha⟩ <
      taggedLampertiClock e t ⟨b, le_trans ha hab.le⟩ := by
  let f : ℝ → ℝ≥0∞ := fun r =>
    if taggedFragmentLength e t r = 0 then ⊤ else
      ENNReal.ofReal (1 / Real.sqrt (taggedFragmentLength e t r))
  have hFm : Measurable (taggedFragmentLength e t) :=
    (taggedFragmentLength_antitone e t).measurable
  have hf : Measurable f := by
    have hsqrt : Measurable (fun r : ℝ => Real.sqrt (taggedFragmentLength e t r)) :=
      hFm.sqrt
    have hinv : Measurable (fun r : ℝ =>
        1 / Real.sqrt (taggedFragmentLength e t r)) := measurable_const.div hsqrt
    dsimp [f]
    exact Measurable.ite (measurableSet_eq_fun hFm measurable_const)
      measurable_const (ENNReal.measurable_ofReal.comp hinv)
  have hpos : 0 < ∫⁻ r in Set.Ioc a b, f r ∂volume := by
    rw [setLIntegral_pos_iff hf]
    have hsubset : Set.Ioc a b ⊆ Function.support f ∩ Set.Ioc a b := by
      intro r hr
      refine ⟨?_, hr⟩
      rw [Function.mem_support]
      have hrFle : taggedFragmentLength e t b ≤ taggedFragmentLength e t r :=
        taggedFragmentLength_antitone e t hr.2
      have hrFpos : 0 < taggedFragmentLength e t r := lt_of_lt_of_le hbpos hrFle
      have hrFne : taggedFragmentLength e t r ≠ 0 := ne_of_gt hrFpos
      simp only [f, ite_eq_right hrFne]
      apply ne_of_gt
      apply ENNReal.ofReal_pos.mpr
      exact one_div_pos.mpr (Real.sqrt_pos.2 hrFpos)
    apply lt_of_lt_of_le ?_ (measure_mono hsubset)
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hsets : Set.Ioc (0 : ℝ) b =
      Set.Ioc (0 : ℝ) a ∪ Set.Ioc a b := by
    ext r
    simp only [Set.mem_Ioc, Set.mem_union]
    constructor
    · rintro ⟨hr0, hrb⟩
      by_cases hra : r ≤ a
      · exact Or.inl ⟨hr0, hra⟩
      · exact Or.inr ⟨lt_of_not_ge hra, hrb⟩
    · rintro (⟨hr0, hra⟩ | ⟨hra, hrb⟩)
      · exact ⟨hr0, le_trans hra hab.le⟩
      · exact ⟨lt_of_le_of_lt ha hra, hrb⟩
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioc a b) := by
    refine Set.disjoint_left.mpr ?_
    intro r hr₁ hr₂
    exact (not_lt_of_ge hr₁.2) hr₂.1
  have hsplit : taggedLampertiClock e t ⟨b, le_trans ha hab.le⟩ =
      taggedLampertiClock e t ⟨a, ha⟩ + ∫⁻ r in Set.Ioc a b, f r ∂volume := by
    unfold taggedLampertiClock
    change (∫⁻ r in Set.Ioc (0 : ℝ) b, f r ∂volume) = _
    rw [hsets, lintegral_union measurableSet_Ioc hdisj]
  have hFa : 0 < taggedFragmentLength e t a := by
    have hle : taggedFragmentLength e t b ≤ taggedFragmentLength e t a :=
      taggedFragmentLength_antitone e t (le_of_lt hab)
    exact lt_of_lt_of_le hbpos hle
  have hfinite : taggedLampertiClock e t ⟨a, ha⟩ ≠ ⊤ :=
    taggedMarkedJumpMeasure_clock_ne_top e t a ha hFa
  rw [hsplit]
  exact ENNReal.lt_add_right hfinite hpos.ne'
/-- The tagged Lamperti clock is monotone on nonnegative source heights. -/
theorem taggedLampertiClock_mono (e : C(I, ℝ)) (t : I) {a b : Set.Ici (0 : ℝ)}
    (hab : (a : ℝ) ≤ b) :
    taggedLampertiClock e t a ≤ taggedLampertiClock e t b := by
  apply lintegral_mono_set
  intro r hr
  exact ⟨hr.1, hr.2.trans hab⟩

/-- At the clock of a source height, the tagged Lamperti process recovers the
negative logarithm of that height's fragment length. -/
theorem taggedLampertiXi_at_taggedLampertiClock
    (e : C(I, ℝ)) (t : I) (ht : t ∈ Set.Ioo (0 : I) 1)
    {b : ℝ} (hb : 0 ≤ b) (hbmax : b < e t) :
    taggedLampertiXi e t (taggedLampertiClock e t ⟨b, hb⟩).toNNReal =
      ((-Real.log (taggedFragmentLength e t b) : ℝ) : EReal) := by
  have hFpos : 0 < taggedFragmentLength e t b := by
    have hfrag : t ∈ excursionFragment e b := ⟨ht, hbmax⟩
    rw [show taggedFragmentLength e t b =
      (volume (taggedCell e t b)).toReal by rfl]
    exact ENNReal.toReal_pos
      (ne_of_gt (LISPowerLaw.Proofs.FragmentCells.volume_taggedCell_pos hfrag))
      (measure_ne_top _ _)
  have hclockne : taggedLampertiClock e t ⟨b, hb⟩ ≠ ⊤ :=
    taggedMarkedJumpMeasure_clock_ne_top e t b hb hFpos
  have hcast : ((taggedLampertiClock e t ⟨b, hb⟩).toNNReal : ℝ≥0∞) =
      taggedLampertiClock e t ⟨b, hb⟩ := ENNReal.coe_toNNReal hclockne
  let S : Set ℝ := {x | ∃ hx : 0 ≤ x,
    taggedLampertiClock e t ⟨b, hb⟩ < taggedLampertiClock e t ⟨x, hx⟩}
  have hS_nonempty : S.Nonempty := by
    obtain ⟨x, hbx, hxmax⟩ := exists_between hbmax
    refine ⟨x, ?_⟩
    exact ⟨le_trans hb hbx.le,
      taggedLampertiClock_strict_of_lt e t hb hbx
        (by
          have hfrag : t ∈ excursionFragment e x := ⟨ht, hxmax⟩
          rw [show taggedFragmentLength e t x =
            (volume (taggedCell e t x)).toReal by rfl]
          exact ENNReal.toReal_pos
            (ne_of_gt (LISPowerLaw.Proofs.FragmentCells.volume_taggedCell_pos hfrag))
            (measure_ne_top _ _))⟩
  have hS_lower : ∀ x ∈ S, b ≤ x := by
    intro x hx
    rcases hx with ⟨hx0, hclock⟩
    by_contra hnot
    have hxb : x < b := lt_of_not_ge hnot
    have hmono : taggedLampertiClock e t ⟨x, hx0⟩ ≤
        taggedLampertiClock e t ⟨b, hb⟩ :=
      taggedLampertiClock_mono e t hxb.le
    exact (not_lt_of_ge hmono) hclock
  have hS_bdd : BddBelow S := ⟨b, hS_lower⟩
  have hS_inf : sInf S = b := by
    apply le_antisymm
    · by_contra hnot
      have hbs : b < sInf S := lt_of_not_ge hnot
      let y := (b + min (sInf S) (e t)) / 2
      have hyb : b < y := by
        dsimp [y]
        have hmin : b < min (sInf S) (e t) := lt_min hbs hbmax
        linarith
      have hys : y < sInf S := by
        dsimp [y]
        have hmin : min (sInf S) (e t) ≤ sInf S := min_le_left _ _
        linarith
      have hym : y < e t := by
        dsimp [y]
        have hmin : min (sInf S) (e t) ≤ e t := min_le_right _ _
        linarith
      obtain ⟨x, hbx, hxy⟩ := exists_between hyb
      have hx0 : 0 ≤ x := le_trans hb hbx.le
      have hfrag : t ∈ excursionFragment e x := ⟨ht, lt_trans hxy hym⟩
      have hposx : 0 < taggedFragmentLength e t x := by
        rw [show taggedFragmentLength e t x =
          (volume (taggedCell e t x)).toReal by rfl]
        exact ENNReal.toReal_pos
          (ne_of_gt (LISPowerLaw.Proofs.FragmentCells.volume_taggedCell_pos hfrag))
          (measure_ne_top _ _)
      have hxS : x ∈ S := ⟨hx0,
        taggedLampertiClock_strict_of_lt e t hb hbx hposx⟩
      have hle : sInf S ≤ x := csInf_le hS_bdd hxS
      exact (not_lt_of_ge hle) (lt_trans hxy hys)
    · exact le_csInf hS_nonempty hS_lower
  unfold taggedLampertiXi
  rw [hcast, hS_inf]
  simp [hFpos.ne']
/-- T119 monotonicity orders tagged branch heights by operational time:
every branch jump in a window before the inverse time of `c` has height at
most `c`. -/
theorem taggedMarkedJumpWindowSource_height_le_of_lamperti_cutoff
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I) (ht : t ∈ Set.Ioo (0 : I) 1)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (u : ℝ≥0)
    (x : {x : ℝ × Sign // 0 < x.1 ∧ x.1 ∈ branchingHeights e s x.2 ∧
      0 < taggedFragmentLength e t x.1 ∧
      taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1})
    (hx : x ∈ taggedMarkedJumpWindowSource e s t r u)
    (rho : ℝ≥0∞) (hrho : rho ≠ ⊤) (hcut : (u : ℝ≥0∞) ≤ rho)
    (hxiMono : Monotone fun v : ℝ≥0 => (taggedLampertiXi e t v).toReal)
    {c : ℝ}
    (hLamperti : taggedFragmentLength e t c =
      Real.exp (-(taggedLampertiXi e t rho.toNNReal).toReal)) :
    x.1.1 ≤ c := by
  let b : {b : ℝ // 0 ≤ b} := ⟨x.1.1, le_of_lt x.2.1⟩
  have hclockXu : (taggedLampertiClock e t b).toNNReal ≤ u := by
    simp only [taggedMarkedJumpWindowSource, Set.mem_preimage, Set.mem_prod,
      Set.mem_Iic] at hx
    exact hx.1
  have hcastRho : (rho.toNNReal : ℝ≥0∞) = rho := ENNReal.coe_toNNReal hrho
  have hcutNN : u ≤ rho.toNNReal := by
    apply ENNReal.coe_le_coe.mp
    rw [hcastRho]
    exact hcut
  have hxiOrder :
      (taggedLampertiXi e t (taggedLampertiClock e t b).toNNReal).toReal ≤
        (taggedLampertiXi e t rho.toNNReal).toReal :=
    hxiMono (le_trans hclockXu hcutNN)
  have hxiAtClock := taggedLampertiXi_at_taggedLampertiClock e t ht
    (le_of_lt x.2.1) (taggedFragmentLength_pos_height_lt_value e t x.1.1
      x.2.2.2.1)
  have hxiAtClockReal :
      (taggedLampertiXi e t (taggedLampertiClock e t b).toNNReal).toReal =
        -Real.log (taggedFragmentLength e t x.1.1) := by
    simpa only [EReal.toReal_coe] using congrArg EReal.toReal hxiAtClock
  by_contra hnot
  have hcb : c < x.1.1 := lt_of_not_ge hnot
  have hleft : taggedFragmentLengthLeft e t x.1.1 ≤ taggedFragmentLength e t c := by
    unfold taggedFragmentLengthLeft
    change (⨅ l : Set.Iio x.1.1, taggedFragmentLength e t l) ≤ _
    have hbdd : BddBelow (Set.range fun l : Set.Iio x.1.1 =>
        taggedFragmentLength e t l) := by
      refine ⟨0, ?_⟩
      rintro y ⟨l, rfl⟩
      change 0 ≤ (volume (taggedCell e t l)).toReal
      exact ENNReal.toReal_nonneg
    exact ciInf_le hbdd ⟨c, hcb⟩
  have hFbpos : 0 < taggedFragmentLength e t x.1.1 := x.2.2.2.1
  have hcross : taggedFragmentLength e t c ≤ taggedFragmentLength e t x.1.1 := by
    rw [hLamperti]
    calc
      Real.exp (-(taggedLampertiXi e t rho.toNNReal).toReal) ≤
          Real.exp (Real.log (taggedFragmentLength e t x.1.1)) := by
        apply Real.exp_le_exp.mpr
        linarith [hxiAtClockReal, hxiOrder]
      _ = taggedFragmentLength e t x.1.1 := Real.exp_log hFbpos
  have hstrict : taggedFragmentLength e t x.1.1 <
      taggedFragmentLengthLeft e t x.1.1 := x.2.2.2.2
  exact (not_lt_of_ge hcross) (lt_of_lt_of_le hstrict hleft)
/-- Chernoff's inequality for a measurable natural-valued count, in the
ENNReal form used before simplifying the exponential factor. -/
theorem measure_natCount_le_exp_le_lintegral_div
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℕ) (hN : Measurable N) (m : ℕ) {γ : ℝ} (hγ : γ < 0) :
    P {ω | (N ω : ℝ) ≤ m} ≤
      (∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (N ω : ℝ))) ∂P) /
        ENNReal.ofReal (Real.exp (γ * (m : ℝ))) := by
  let Z : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (γ * (N ω : ℝ)))
  have hZ : Measurable Z := by
    dsimp [Z]
    fun_prop
  have hbase : 0 < Real.exp (γ * (m : ℝ)) := Real.exp_pos _
  have hden0 : ENNReal.ofReal (Real.exp (γ * (m : ℝ))) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr hbase)
  have hsubset : {ω | (N ω : ℝ) ≤ m} ⊆
      {ω | ENNReal.ofReal (Real.exp (γ * (m : ℝ))) ≤ Z ω} := by
    intro ω hω
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hω hγ.le
  have hmarkov := meas_ge_le_lintegral_div (μ := P) hZ.aemeasurable hden0
    ENNReal.ofReal_ne_top
  simpa [Z] using (measure_mono hsubset).trans hmarkov

/-- A bound on a negative exponential moment gives the usual Chernoff tail,
with the denominator simplified into the factor `exp (-γ m)`. -/
theorem measure_natCount_le_of_exp_moment_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℕ) (hN : Measurable N) (m : ℕ) {γ A : ℝ}
    (hγ : γ < 0) (hA : 0 ≤ A)
    (hMoment : ∫⁻ ω, ENNReal.ofReal
      (Real.exp (γ * (N ω : ℝ))) ∂P ≤ ENNReal.ofReal A) :
    P {ω | (N ω : ℝ) ≤ m} ≤
      ENNReal.ofReal (Real.exp (-(γ * (m : ℝ))) * A) := by
  let D : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ * (m : ℝ)))
  have hDpos : D ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  have hprob := measure_natCount_le_exp_le_lintegral_div P N hN m hγ
  have hquot :
      (∫⁻ ω, ENNReal.ofReal (Real.exp (γ * (N ω : ℝ))) ∂P) / D ≤
        ENNReal.ofReal A / D := ENNReal.div_le_div_right hMoment D
  have hprod :
      ENNReal.ofReal (Real.exp (-(γ * (m : ℝ))) * A) * D = ENNReal.ofReal A := by
    change ENNReal.ofReal (Real.exp (-(γ * (m : ℝ))) * A) *
      ENNReal.ofReal (Real.exp (γ * (m : ℝ))) = ENNReal.ofReal A
    rw [← ENNReal.ofReal_mul (by positivity :
      0 ≤ Real.exp (-(γ * (m : ℝ))) * A)]
    congr 1
    have hexp : Real.exp (-(γ * (m : ℝ))) * Real.exp (γ * (m : ℝ)) = 1 := by
      rw [← Real.exp_add]
      rw [show -(γ * (m : ℝ)) + γ * (m : ℝ) = 0 by ring]
      simp
    calc
      (Real.exp (-(γ * (m : ℝ))) * A) * Real.exp (γ * (m : ℝ)) =
          A * (Real.exp (-(γ * (m : ℝ))) * Real.exp (γ * (m : ℝ))) := by ring
      _ = A := by rw [hexp, mul_one]
  have hquot' : ENNReal.ofReal A / D ≤
      ENNReal.ofReal (Real.exp (-(γ * (m : ℝ))) * A) := by
    apply (ENNReal.div_le_iff hDpos ENNReal.ofReal_ne_top).2
    rw [hprod]
  exact hprob.trans (hquot.trans hquot')

/-- An integrable random variable independent of the information at time `i`
has constant conditional expectation; an expectation bound therefore gives a
conditional bound. -/
theorem condExp_le_one_of_independent
    {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration ℕ m) (P : Measure Ω)
    [SigmaFiniteFiltration P F] (i : ℕ) (mInc : MeasurableSpace Ω)
    (hmeas : mInc ≤ m)
    (hIndep : Indep mInc (F i) P)
    (f : Ω → ℝ) (hf : StronglyMeasurable[mInc] f)
    (hbound : ∫ ω, f ω ∂P ≤ 1) :
    P[f | F i] ≤ᵐ[P] fun _ => 1 := by
  have hce := condExp_indep_eq hmeas (F.le i) hf hIndep
  filter_upwards [hce] with ω hω
  rw [hω]
  exact hbound

/-! The next two lemmas package the conditional-expectation step of the
discrete exponential supermartingale argument. -/
/-- Optional stopping for a nonnegative supermartingale on a bounded discrete
skeleton, obtained from Mathlib's submartingale stopping theorem by negation. -/
theorem integral_stoppedValue_le_of_neg_submartingale
    {Ω : Type*} [m : MeasurableSpace Ω]
    (F : Filtration ℕ m) (P : Measure Ω) [SigmaFiniteFiltration P F]
    (M : ℕ → Ω → ℝ)
    (hsub : Submartingale (fun n ω => -M n ω) F P)
    (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime F τ)
    (N : ℕ) (hbdd : ∀ ω, τ ω ≤ (N : WithTop ℕ)) :
    ∫ ω, M (τ ω).untopA ω ∂P ≤ ∫ ω, M 0 ω ∂P := by
  have hzero : IsStoppingTime F (fun _ : Ω => (0 : WithTop ℕ)) :=
    isStoppingTime_const F 0
  have hle : (fun _ : Ω => (0 : WithTop ℕ)) ≤ τ := by
    intro ω
    exact bot_le
  have hstop := hsub.expected_stoppedValue_mono hzero hτ hle hbdd
  have hneg := neg_le_neg hstop
  simpa [stoppedValue, integral_neg] using hneg

/-- First crossing of a level by an adapted discrete process is a stopping
time. This is the stopping-time step used for each fixed dyadic skeleton. -/
theorem discreteFirstCrossing_isStoppingTime
    {Ω : Type*} [MeasurableSpace Ω] (F : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → ℝ) (hX : Adapted F X) (a : ℝ) :
    IsStoppingTime F
      (fun ω => Function.hittingAfter (X · ω) {x : ℝ | a < x} 0) := by
  exact hX.isStoppingTime_hittingAfter measurableSet_Ioi
/-- The natural-number filtration sampled on the mesh `2⁻ʲ`. -/
noncomputable def dyadicFiltration {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration ℝ≥0 m) (j : ℕ) : Filtration ℕ m :=
  ⟨fun n => F ((n : ℝ≥0) / (2 : ℝ≥0) ^ j),
    (by
      intro a b hab
      apply F.mono
      change (a : ℝ≥0) * ((2 : ℝ≥0) ^ j)⁻¹ ≤
        (b : ℝ≥0) * ((2 : ℝ≥0) ^ j)⁻¹
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab)
        (inv_nonneg.mpr (by positivity))),
    fun n => F.le _⟩

/-- Round an extended operational time up to the next point of the dyadic
mesh. `ENat.ceil` sends an infinite time to `⊤`. -/
noncomputable def dyadicCeiling {Ω : Type*} (S : Ω → ℝ≥0∞) (j : ℕ) : Ω → WithTop ℕ :=
  fun ω => if S ω = ⊤ then ⊤ else
    (⌈(S ω).toNNReal * (2 : ℝ≥0) ^ j⌉₊ : WithTop ℕ)

/-- Rounding a finite nonnegative time up to a dyadic mesh converges to that
time. -/
theorem tendsto_dyadicCeilingTime (x : ℝ≥0) :
    Tendsto (fun j : ℕ =>
      (⌈x * (2 : ℝ≥0) ^ j⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ j)
      Filter.atTop (𝓝 x) := by
  let δ : ℕ → ℝ≥0 := fun j => (1 / 2 : ℝ≥0) ^ j
  have hδ : Tendsto δ Filter.atTop (𝓝 0) := by
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlow : ∀ j : ℕ, x ≤
      (⌈x * (2 : ℝ≥0) ^ j⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ j := by
    intro j
    rw [le_div_iff₀ (by positivity)]
    exact Nat.le_ceil (x * (2 : ℝ≥0) ^ j)
  have hhigh : ∀ j : ℕ,
      (⌈x * (2 : ℝ≥0) ^ j⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ j < x + δ j := by
    intro j
    have hceil : (⌈x * (2 : ℝ≥0) ^ j⌉₊ : ℝ≥0) <
        x * (2 : ℝ≥0) ^ j + 1 := Nat.ceil_lt_add_one (by positivity)
    have hdiv := div_lt_div_of_pos_right hceil (by positivity :
      0 < (2 : ℝ≥0) ^ j)
    have hdelta : δ j = ((2 : ℝ≥0) ^ j)⁻¹ := by
      dsimp [δ]
      rw [one_div_pow]
      norm_num
    rw [hdelta]
    convert hdiv using 1; field_simp
  have hupper : Tendsto (fun j : ℕ => x + δ j) Filter.atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds.add hδ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper (Filter.Eventually.of_forall hlow)
      (Filter.Eventually.of_forall fun j => (hhigh j).le)
/-- Convert bounded optional stopping to an ENNReal expectation bound when the
stopped supermartingale is nonnegative. -/
theorem lintegral_stoppedValue_le_of_neg_submartingale
    {Ω : Type*} [m : MeasurableSpace Ω]
    (F : Filtration ℕ m) (P : Measure Ω) [SigmaFiniteFiltration P F]
    (M : ℕ → Ω → ℝ)
    (hsub : Submartingale (fun n ω => -M n ω) F P)
    (hM : ∀ n ω, 0 ≤ M n ω)
    (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime F τ)
    (N : ℕ) (hbdd : ∀ ω, τ ω ≤ (N : WithTop ℕ)) :
    ∫⁻ ω, ENNReal.ofReal (M (τ ω).untopA ω) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (M 0 ω) ∂P := by
  let Z : Ω → ℝ := fun ω => M (τ ω).untopA ω
  have hZe : Z = stoppedValue M τ := by
    funext ω
    rfl
  have hZint : Integrable Z P := by
    rw [hZe]
    exact integrable_stoppedValue ℕ hτ
      (fun n => by simpa using (hsub.integrable n).neg) hbdd
  have hZnn : 0 ≤ᵐ[P] Z := Eventually.of_forall fun ω => hM (τ ω).untopA ω
  have hM0int : Integrable (M 0) P := by
    simpa using (hsub.integrable 0).neg
  have hM0nn : 0 ≤ᵐ[P] M 0 := Eventually.of_forall fun ω => hM 0 ω
  have hstop := integral_stoppedValue_le_of_neg_submartingale
    F P M hsub τ hτ N hbdd
  have hstop' : ∫ ω, Z ω ∂P ≤ ∫ ω, M 0 ω ∂P := by
    simpa [Z] using hstop
  rw [← ofReal_integral_eq_lintegral_ofReal hZint hZnn,
    ← ofReal_integral_eq_lintegral_ofReal hM0int hM0nn]
  exact ENNReal.ofReal_le_ofReal hstop'
/-- Fatou's lemma transfers a uniform bound on measurable ENNReal
approximants to the integral of their pointwise lower limit. -/
theorem lintegral_liminf_le_of_uniform_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → Ω → ℝ≥0∞) (hmeas : ∀ n, Measurable (f n))
    (C : ℝ≥0∞) (hbound : ∀ n, ∫⁻ ω, f n ω ∂P ≤ C) :
    ∫⁻ ω, Filter.liminf (fun n => f n ω) Filter.atTop ∂P ≤ C := by
  have hbdd : IsBoundedUnder (fun x y : ℝ≥0∞ => y ≤ x) Filter.atTop
      (fun n => ∫⁻ ω, f n ω ∂P) := by
    refine ⟨0, Filter.Eventually.of_forall ?_⟩
    intro n
    exact bot_le
  calc
    ∫⁻ ω, Filter.liminf (fun n => f n ω) Filter.atTop ∂P ≤
        Filter.liminf (fun n => ∫⁻ ω, f n ω ∂P) Filter.atTop :=
      lintegral_liminf_le (u := Filter.atTop) hmeas
    _ ≤ C := by
      apply Filter.liminf_le_of_le (hf := hbdd)
      intro b hb
      obtain ⟨n, hn⟩ :=
        (hb.mono fun n h => le_trans h (hbound n)).exists
      exact hn
/-- Any measurable approximating sequence that eventually dominates a target
inherits its uniform integral bound, including when the target is set to zero
on an infinite-stopping-time event. -/
theorem lintegral_le_of_le_liminf_uniform_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → Ω → ℝ≥0∞) (hmeas : ∀ n, Measurable (f n))
    (g : Ω → ℝ≥0∞) (C : ℝ≥0∞)
    (hbound : ∀ n, ∫⁻ ω, f n ω ∂P ≤ C)
    (hle : ∀ᵐ ω ∂P,
      g ω ≤ Filter.liminf (fun n => f n ω) Filter.atTop) :
    ∫⁻ ω, g ω ∂P ≤ C := by
  calc
    ∫⁻ ω, g ω ∂P ≤
        ∫⁻ ω, Filter.liminf (fun n => f n ω) Filter.atTop ∂P :=
      lintegral_mono_ae hle
    _ ≤ C := lintegral_liminf_le_of_uniform_bound P f hmeas C hbound

/-- Right continuity controls any sequence of times approaching from above;
this is the pathwise limit used when discretized stopping times decrease to a
first-passage time. -/
theorem tendsto_process_of_continuousWithinAt_of_approach_from_above
    {α : Type*} [Preorder α] [TopologicalSpace α]
    (f : α → ℝ) {u : α} (v : ℕ → α)
    (hcont : ContinuousWithinAt f (Set.Ici u) u)
    (hlim : Tendsto v Filter.atTop (𝓝 u))
    (hle : ∀ n, u ≤ v n) :
    Tendsto (fun n => f (v n)) Filter.atTop (𝓝 (f u)) := by
  apply hcont.tendsto.comp
  apply (tendsto_nhdsWithin_iff).2
  exact ⟨hlim, Filter.Eventually.of_forall fun n => hle n⟩

/-- Along the dyadic ceilings of a finite time, a right-continuous process
converges to its value at that time. -/
theorem tendsto_process_at_dyadicCeiling_of_ne_top
    (ξ : ℝ≥0 → ℝ) {S : ℝ≥0∞}
    (hright : ContinuousWithinAt ξ (Set.Ici S.toNNReal) S.toNNReal) :
    Tendsto (fun j : ℕ =>
      ξ ((⌈S.toNNReal * (2 : ℝ≥0) ^ j⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ j))
      Filter.atTop (𝓝 (ξ S.toNNReal)) := by
  apply tendsto_process_of_continuousWithinAt_of_approach_from_above
    ξ (fun j : ℕ =>
      (⌈S.toNNReal * (2 : ℝ≥0) ^ j⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ j)
    hright (tendsto_dyadicCeilingTime S.toNNReal)
  intro j
  rw [le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

/-- A finite first-passage time of a monotone right-continuous process reaches
at least the crossed level. -/
theorem firstPassageTime_level_le_of_monotone_rightContinuous
    (ξ : ℝ≥0 → ℝ) (x : ℝ)
    (hmono : Monotone ξ)
    (hright : ∀ t : ℝ≥0, ContinuousWithinAt ξ (Set.Ici t) t)
    {S : ℝ≥0∞} (hS : S = firstPassageTime ξ x) (hfinite : S ≠ ⊤) :
    x ≤ ξ S.toNNReal := by
  let v : ℕ → ℝ≥0 := fun n => S.toNNReal + ((n : ℝ≥0) + 1)⁻¹
  have hnat : Tendsto (fun n : ℕ => (n : ℝ≥0) + 1) Filter.atTop Filter.atTop := by
    exact tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (by positivity))
      (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  have hδ : Tendsto (fun n : ℕ => ((n : ℝ≥0) + 1)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnat
  have hv : Tendsto v Filter.atTop (𝓝 S.toNNReal) := by
    dsimp [v]
    simpa only [add_zero] using tendsto_const_nhds.add hδ
  have hSlt (n : ℕ) : S < (v n : ℝ≥0∞) := by
    have hstrict : S.toNNReal < v n := by
      dsimp [v]
      exact lt_add_of_pos_right _ (inv_pos.mpr (by positivity))
    rw [← ENNReal.coe_toNNReal hfinite]
    exact_mod_cast hstrict
  have hcross (n : ℕ) : x < ξ (v n) := by
    obtain ⟨s, _hspos, hsx, hst⟩ :=
      (firstPassageTime_lt_iff_exists_crossing ξ x (v n : ℝ≥0∞)).mp
        (by simpa [hS] using hSlt n)
    have hst' : s < v n := by exact_mod_cast hst
    exact lt_of_lt_of_le hsx (hmono hst'.le)
  have hlimit : Tendsto (fun n => ξ (v n)) Filter.atTop (𝓝 (ξ S.toNNReal)) :=
    tendsto_process_of_continuousWithinAt_of_approach_from_above
      ξ v (hright S.toNNReal) hv (fun n => le_of_lt (by
        dsimp [v]
        exact lt_add_of_pos_right _ (inv_pos.mpr (by positivity))))
  exact ge_of_tendsto hlimit (Filter.Eventually.of_forall fun n => (hcross n).le)

/-- At a first passage above `x`, the exponential weight of a count is
dominated by the combined height/count exponential, up to the height factor. -/
theorem exp_count_le_height_count_weight
    {κ γ x ξ n : ℝ} (hκ : 0 ≤ κ) (hlevel : x ≤ ξ) :
    Real.exp (γ * n) ≤
      Real.exp (-κ * x) * Real.exp (κ * ξ + γ * n) := by
  calc
    Real.exp (γ * n) = Real.exp (-κ * x + (κ * x + γ * n)) := by
      congr 1
      ring
    _ ≤ Real.exp (-κ * x + (κ * ξ + γ * n)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hlevel hκ]
    _ = Real.exp (-κ * x) * Real.exp (κ * ξ + γ * n) := by
      rw [← Real.exp_add]

/-- The height factor at the logarithmic threshold is the power appearing in
the proposition's final bound. -/
theorem exp_neg_kappa_log_inv_eq_rpow {ε κ : ℝ} (hε : 0 < ε) :
    Real.exp (-κ * Real.log (1 / ε)) = ε ^ κ := by
  rw [Real.rpow_def_of_pos hε]
  congr 1
  rw [one_div, Real.log_inv]
  ring

/-- The Poisson correction integrand is nonpositive on positive jump sizes. -/
theorem setIntegral_one_sub_exp_nonpos
    (μ : Measure (Set.Ioi (0 : ℝ))) (B : Set (Set.Ioi (0 : ℝ)))
    (hB : MeasurableSet B) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ x in B, (1 - Real.exp (κ * (x : ℝ))) ∂μ ≤ 0 := by
  apply setIntegral_nonpos hB
  intro x hx
  apply sub_nonpos.mpr
  exact Real.one_le_exp (mul_nonneg hκ (le_of_lt x.2))
end LISPowerLaw.Proofs.BalancedPoisson
end
