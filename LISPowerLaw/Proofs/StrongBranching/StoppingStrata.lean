module

public import Mathlib
public import LISPowerLaw.Frozen.D101_branchingPast
public import LISPowerLaw.Proofs.StrongBranching.DyadicApprox
public import LISPowerLaw.Proofs.StrongBranching.PastMonotonicity

/-! Measurability of finite stopping-height strata once past monotonicity is supplied. -/

@[expose] public section

namespace LISPowerLaw.Proofs.StrongBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- A stopping-height slice over an event is measurable at the upper endpoint when the pasts
are nested between the two deterministic levels. This is the measurable-set step for a dyadic
stopping-height decomposition. -/
theorem measurableSet_stoppingStratum
    {Ω : Type*} {k : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin k → Ω → I)
    (τ : Ω → EReal) (A : Set Ω) (lo hi : ℝ)
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (hmono : branchingPast e s U ⟨lo, hlo⟩ ≤ branchingPast e s U ⟨hi, hhi⟩)
    (hAhi : MeasurableSet[branchingPast e s U ⟨hi, hhi⟩]
      (A ∩ {ω | τ ω ≤ hi}))
    (hAlo : MeasurableSet[branchingPast e s U ⟨lo, hlo⟩]
      (A ∩ {ω | τ ω ≤ lo})) :
    MeasurableSet[branchingPast e s U ⟨hi, hhi⟩]
      (Set.diff (A ∩ {ω | τ ω ≤ hi}) (A ∩ {ω | τ ω ≤ lo})) := by
  have hAlo' : MeasurableSet[branchingPast e s U ⟨hi, hhi⟩]
      (A ∩ {ω | τ ω ≤ lo}) := hmono _ hAlo
  exact hAhi.diff hAlo'
/-- A half-open band between two nonnegative rational heights is measurable at the upper past
whenever its endpoint sublevel events are measurable at their respective pasts. -/
theorem measurableSet_rationalHeightBand
    {Ω : Type*} {k : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin k → Ω → I)
    (x : Ω → ℝ) (A : Set Ω) (a b : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b)
    (hAhi : MeasurableSet[branchingPast e s U
      ⟨(b : ℝ), by change (0 : ℝ) ≤ (b : ℝ); exact_mod_cast hb⟩]
      (A ∩ {ω | x ω ≤ (b : ℝ)}))
    (hAlo : MeasurableSet[branchingPast e s U
      ⟨(a : ℝ), by change (0 : ℝ) ≤ (a : ℝ); exact_mod_cast ha⟩]
      (A ∩ {ω | x ω ≤ (a : ℝ)})) :
    MeasurableSet[branchingPast e s U
      ⟨(b : ℝ), by change (0 : ℝ) ≤ (b : ℝ); exact_mod_cast hb⟩]
      (A ∩ {ω | (a : ℝ) < x ω ∧ x ω ≤ (b : ℝ)}) := by
  let alo : Set.Ici (0 : ℝ) := ⟨(a : ℝ), by
    change (0 : ℝ) ≤ (a : ℝ)
    exact_mod_cast ha⟩
  let bhi : Set.Ici (0 : ℝ) := ⟨(b : ℝ), by
    change (0 : ℝ) ≤ (b : ℝ)
    exact_mod_cast hb⟩
  have habR : (alo : ℝ) ≤ (bhi : ℝ) := by
    change (a : ℝ) ≤ (b : ℝ)
    exact_mod_cast hab
  have hmono : branchingPast e s U alo ≤ branchingPast e s U bhi := by
    simpa [alo, bhi] using branchingPast_mono_rational e s U a b ha hb hab
  have hAhi' : MeasurableSet[branchingPast e s U bhi]
      (A ∩ {ω | ((x ω : ℝ) : EReal) ≤ (b : ℝ)}) := by
    simpa only [EReal.coe_le_coe_iff] using hAhi
  have hAlo' : MeasurableSet[branchingPast e s U alo]
      (A ∩ {ω | ((x ω : ℝ) : EReal) ≤ (a : ℝ)}) := by
    simpa only [EReal.coe_le_coe_iff] using hAlo
  have hstratum := measurableSet_stoppingStratum e s U
    (fun ω => (x ω : EReal)) A (a : ℝ) (b : ℝ) alo.property bhi.property
    hmono hAhi' hAlo'
  have hEq : A ∩ {ω | (a : ℝ) < x ω ∧ x ω ≤ (b : ℝ)} =
      Set.diff (A ∩ {ω | ((x ω : ℝ) : EReal) ≤ (b : ℝ)})
        (A ∩ {ω | ((x ω : ℝ) : EReal) ≤ (a : ℝ)}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
      EReal.coe_le_coe_iff]
    constructor
    · rintro ⟨hA, hlo, hhi⟩
      exact ⟨⟨hA, hhi⟩, fun hle => (not_lt_of_ge hle.2) hlo⟩
    · rintro ⟨⟨hA, hhi⟩, hnotlo⟩
      refine ⟨hA, ?_, hhi⟩
      exact lt_of_not_ge fun hle => hnotlo ⟨hA, hle⟩
  rw [hEq]
  exact hstratum

/-- Localizing to finite stopping heights lets the rational-band lemma be applied to `EReal.toReal`.
This is the measurable dyadic-stratum step on the event where the stopping height is finite. -/
theorem measurableSet_finiteStoppingHeightBand
    {Ω : Type*} {k : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin k → Ω → I)
    (τ : Ω → EReal) (A : Set Ω) (a b : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b)
    (hfinite : ∀ ω ∈ A, ∃ r : ℝ, τ ω = (r : EReal))
    (hAhi : MeasurableSet[branchingPast e s U
      ⟨(b : ℝ), by change (0 : ℝ) ≤ (b : ℝ); exact_mod_cast hb⟩]
      (A ∩ {ω | τ ω ≤ (b : ℝ)}))
    (hAlo : MeasurableSet[branchingPast e s U
      ⟨(a : ℝ), by change (0 : ℝ) ≤ (a : ℝ); exact_mod_cast ha⟩]
      (A ∩ {ω | τ ω ≤ (a : ℝ)})) :
    MeasurableSet[branchingPast e s U
      ⟨(b : ℝ), by change (0 : ℝ) ≤ (b : ℝ); exact_mod_cast hb⟩]
      (A ∩ {ω | (a : ℝ) < (τ ω).toReal ∧ (τ ω).toReal ≤ (b : ℝ)}) := by
  have hAhi' : MeasurableSet[branchingPast e s U
      ⟨(b : ℝ), by change (0 : ℝ) ≤ (b : ℝ); exact_mod_cast hb⟩]
      (A ∩ {ω | (τ ω).toReal ≤ (b : ℝ)}) := by
    have hEq : A ∩ {ω | (τ ω).toReal ≤ (b : ℝ)} =
        A ∩ {ω | τ ω ≤ (b : ℝ)} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hω, hle⟩
        obtain ⟨r, hr⟩ := hfinite ω hω
        have hleR : r ≤ (b : ℝ) := by simpa [hr] using hle
        exact ⟨hω, by simpa [hr] using EReal.coe_le_coe_iff.mpr hleR⟩
      · rintro ⟨hω, hle⟩
        obtain ⟨r, hr⟩ := hfinite ω hω
        have hleE : (r : EReal) ≤ ((b : ℝ) : EReal) := by simpa [hr] using hle
        exact ⟨hω, by simpa [hr] using EReal.coe_le_coe_iff.mp hleE⟩
    rw [hEq]
    exact hAhi
  have hAlo' : MeasurableSet[branchingPast e s U
      ⟨(a : ℝ), by change (0 : ℝ) ≤ (a : ℝ); exact_mod_cast ha⟩]
      (A ∩ {ω | (τ ω).toReal ≤ (a : ℝ)}) := by
    have hEq : A ∩ {ω | (τ ω).toReal ≤ (a : ℝ)} =
        A ∩ {ω | τ ω ≤ (a : ℝ)} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hω, hle⟩
        obtain ⟨r, hr⟩ := hfinite ω hω
        have hleR : r ≤ (a : ℝ) := by simpa [hr] using hle
        exact ⟨hω, by simpa [hr] using EReal.coe_le_coe_iff.mpr hleR⟩
      · rintro ⟨hω, hle⟩
        obtain ⟨r, hr⟩ := hfinite ω hω
        have hleE : (r : EReal) ≤ ((a : ℝ) : EReal) := by simpa [hr] using hle
        exact ⟨hω, by simpa [hr] using EReal.coe_le_coe_iff.mp hleE⟩
    rw [hEq]
    exact hAlo
  exact measurableSet_rationalHeightBand e s U (fun ω => (τ ω).toReal) A
    a b ha hb hab hAhi' hAlo'

/-- A dyadic ceiling stratum of a finite stopping height is measurable at its upper dyadic past. -/
theorem measurableSet_finiteDyadicStoppingStratum
    {Ω : Type*} {k' : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin k' → Ω → I)
    (τ : Ω → EReal) (A : Set Ω) (n k : ℕ)
    (hfinite : ∀ ω ∈ A, ∃ r : ℝ, τ ω = (r : EReal))
    (hAτ : ∀ h : ℝ, ∀ hh : 0 ≤ h,
      MeasurableSet[branchingPast e s U ⟨h, hh⟩]
        (A ∩ {ω | τ ω ≤ (h : EReal)})) :
    MeasurableSet[branchingPast e s U
      ⟨(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n), by
        change (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
        positivity⟩]
      (A ∩ {ω | dyadicCeiling ((τ ω).toReal) n =
        ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n}) := by
  let a : ℚ := (k : ℚ) / (2 : ℚ) ^ n
  let b : ℚ := ((k + 1 : ℕ) : ℚ) / (2 : ℚ) ^ n
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hab : a ≤ b := by
    dsimp [a, b]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)
  have hbReal : 0 ≤ (b : ℝ) := by exact_mod_cast hb
  have haCast : (a : ℝ) = (k : ℝ) / (2 : ℝ) ^ n := by
    simp [a, Rat.cast_div, Rat.cast_pow]
  have hbCast : (b : ℝ) = ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    simp [b, Rat.cast_div, Rat.cast_pow]
  have hband := measurableSet_finiteStoppingHeightBand e s U τ A a b ha hb hab
    hfinite
    (by simpa only [hbCast] using hAτ (b : ℝ) (by positivity))
    (by simpa only [haCast] using hAτ (a : ℝ) (by positivity))
  have hEq : A ∩ {ω | dyadicCeiling ((τ ω).toReal) n =
      ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n} =
      A ∩ {ω | (a : ℝ) < (τ ω).toReal ∧ (τ ω).toReal ≤ (b : ℝ)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [dyadicCeiling_eq_succ_div_iff]
    simp only [haCast, hbCast]
  rw [hEq]
  have hlevel :
      (⟨((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by
        change (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
        positivity⟩ : Set.Ici (0 : ℝ)) = ⟨(b : ℝ), hbReal⟩ := by
    apply Subtype.ext
    exact hbCast.symm
  convert hband using 1
  exact congrArg (branchingPast e s U) hlevel

/-- The zero-height dyadic stratum is measurable at height zero on an event where the stopping
height is finite and nonnegative. -/
theorem measurableSet_finiteZeroDyadicStoppingStratum
    {Ω : Type*} {k : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin k → Ω → I)
    (τ : Ω → EReal) (A : Set Ω) (n : ℕ)
    (hfinite : ∀ ω ∈ A, ∃ r : ℝ, τ ω = (r : EReal))
    (hnonneg : ∀ ω ∈ A, 0 ≤ (τ ω).toReal)
    (hA0 : MeasurableSet[branchingPast e s U ⟨0, le_rfl⟩]
      (A ∩ {ω | τ ω ≤ (0 : EReal)})) :
    MeasurableSet[branchingPast e s U ⟨0, le_rfl⟩]
      (A ∩ {ω | dyadicCeiling ((τ ω).toReal) n = 0}) := by
  have hEq : A ∩ {ω | dyadicCeiling ((τ ω).toReal) n = 0} =
      A ∩ {ω | τ ω ≤ (0 : EReal)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hω, hceil⟩
      obtain ⟨r, hr⟩ := hfinite ω hω
      have hrnonneg : 0 ≤ r := by simpa [hr] using hnonneg ω hω
      have hreal : (τ ω).toReal = r := by simp [hr]
      have hceil' : dyadicCeiling r n = 0 := by simpa [hreal] using hceil
      have hrle : r ≤ dyadicCeiling r n := (dyadicCeiling_bounds r hrnonneg n).1
      have hrzero : r = 0 := by rw [hceil'] at hrle; exact le_antisymm hrle hrnonneg
      have hrle0 : r ≤ 0 := le_of_eq hrzero
      have hτle : τ ω ≤ (0 : EReal) := by
        simpa [hr] using EReal.coe_le_coe_iff.mpr hrle0
      exact ⟨hω, hτle⟩
    · rintro ⟨hω, hτ⟩
      obtain ⟨r, hr⟩ := hfinite ω hω
      have hrnonneg : 0 ≤ r := by simpa [hr] using hnonneg ω hω
      have hle : (r : EReal) ≤ (0 : EReal) := by simpa [hr] using hτ
      have hrle : r ≤ 0 := EReal.coe_le_coe_iff.mp hle
      have hrzero : r = 0 := le_antisymm hrle hrnonneg
      subst r
      have hreal : (τ ω).toReal = 0 := by simp [hr]
      exact ⟨hω, by simp [hreal, dyadicCeiling]⟩
  rw [hEq]
  exact hA0

/-- Every dyadic-ceiling stratum, including the zero stratum, is measurable at its grid height
when the stopping height is finite on the event. -/
theorem measurableSet_finiteDyadicCeilingStratum
    {Ω : Type*} {k' : ℕ} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Fin k' → Ω → I)
    (τ : Ω → EReal) (A : Set Ω) (n k : ℕ)
    (hfinite : ∀ ω ∈ A, ∃ r : ℝ, τ ω = (r : EReal))
    (hnonneg : ∀ ω ∈ A, 0 ≤ (τ ω).toReal)
    (hAτ : ∀ h : ℝ, ∀ hh : 0 ≤ h,
      MeasurableSet[branchingPast e s U ⟨h, hh⟩]
        (A ∩ {ω | τ ω ≤ (h : EReal)})) :
    MeasurableSet[branchingPast e s U
      ⟨(k : ℝ) / (2 : ℝ) ^ n,
        (by positivity : (0 : ℝ) ≤ (k : ℝ) / (2 : ℝ) ^ n)⟩]
      (A ∩ {ω | dyadicCeiling ((τ ω).toReal) n =
        (k : ℝ) / (2 : ℝ) ^ n}) := by
  cases k with
  | zero =>
    convert measurableSet_finiteZeroDyadicStoppingStratum e s U τ A n hfinite
      hnonneg (hAτ 0 le_rfl) using 1 <;> simp
  | succ k =>
    simpa [Nat.succ_eq_add_one] using
      measurableSet_finiteDyadicStoppingStratum e s U τ A n k hfinite
        hAτ

/-- The dyadic ceilings of a nonnegative real-valued height partition an event, including the
zero-height stratum. -/
theorem dyadicCeiling_strata_iUnion_eq
    {Ω : Type*} (x : Ω → ℝ) (A : Set Ω) (n : ℕ) :
    (⋃ k : ℕ, A ∩ {ω | dyadicCeiling (x ω) n = (k : ℝ) / (2 : ℝ) ^ n}) = A := by
  ext ω
  constructor
  · intro hω
    rcases Set.mem_iUnion.mp hω with ⟨k, hω⟩
    exact hω.1
  · intro hω
    refine Set.mem_iUnion.mpr ⟨Nat.ceil (x ω * (2 : ℝ) ^ n), hω, ?_⟩
    simp [dyadicCeiling]

/-- Integrals over a finite nonnegative stopping event split as a sum over all dyadic-ceiling
strata. Null-measurability suffices for the measure decomposition.
-/
theorem lintegral_dyadicCeiling_strata
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Ω → ℝ) (A : Set Ω) (n : ℕ) (F : Ω → ℝ≥0∞)
    (hnull : ∀ k : ℕ,
      NullMeasurableSet (A ∩ {ω | dyadicCeiling (x ω) n = (k : ℝ) / (2 : ℝ) ^ n}) μ) :
    ∫⁻ ω in A, F ω ∂μ = ∑' k : ℕ,
      ∫⁻ ω in A ∩ {ω | dyadicCeiling (x ω) n = (k : ℝ) / (2 : ℝ) ^ n}, F ω ∂μ := by
  let stratum : ℕ → Set Ω := fun k =>
    A ∩ {ω | dyadicCeiling (x ω) n = (k : ℝ) / (2 : ℝ) ^ n}
  have hdisjoint : Pairwise (fun k l => Disjoint (stratum k) (stratum l)) := by
    intro k l hkl
    rw [Set.disjoint_left]
    intro ω hωk hωl
    have hgrid : (k : ℝ) / (2 : ℝ) ^ n = (l : ℝ) / (2 : ℝ) ^ n :=
      hωk.2.symm.trans hωl.2
    have hpow : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) _
    have hkeq : (k : ℝ) = l := by
      have hmul := congrArg (fun z : ℝ => z * (2 : ℝ) ^ n) hgrid
      field_simp [ne_of_gt hpow] at hmul
      linarith
    have : k = l := by exact_mod_cast hkeq
    exact hkl this
  calc
    ∫⁻ ω in A, F ω ∂μ =
        ∫⁻ ω in ⋃ k : ℕ, stratum k, F ω ∂μ := by
          rw [dyadicCeiling_strata_iUnion_eq x A n]
    _ = ∑' k : ℕ, ∫⁻ ω in stratum k, F ω ∂μ :=
      lintegral_iUnion₀ (fun k => by simpa [stratum] using hnull k)
        hdisjoint.aedisjoint F

/-- If the fixed-height identity has the same right-hand factor on every dyadic stratum, then
its sum is the identity on the whole stopping event. -/
theorem lintegral_dyadicCeiling_strata_mul
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Ω → ℝ) (A : Set Ω) (n : ℕ) (F : Ω → ℝ≥0∞) (c : ℝ≥0∞)
    (hnull : ∀ k : ℕ,
      NullMeasurableSet (A ∩ {ω | dyadicCeiling (x ω) n = (k : ℝ) / (2 : ℝ) ^ n}) μ)
    (hidentity : ∀ k : ℕ,
      ∫⁻ ω in A ∩ {ω | dyadicCeiling (x ω) n = (k : ℝ) / (2 : ℝ) ^ n}, F ω ∂μ =
        μ (A ∩ {ω | dyadicCeiling (x ω) n = (k : ℝ) / (2 : ℝ) ^ n}) * c) :
    ∫⁻ ω in A, F ω ∂μ = μ A * c := by
  have hdisjoint : Pairwise (fun k l : ℕ =>
      Disjoint
        (A ∩ {ω | dyadicCeiling (x ω) n = (k : ℝ) / (2 : ℝ) ^ n})
        (A ∩ {ω | dyadicCeiling (x ω) n = (l : ℝ) / (2 : ℝ) ^ n})) := by
    intro k l hkl
    rw [Set.disjoint_left]
    intro ω hωk hωl
    have hgrid : (k : ℝ) / (2 : ℝ) ^ n = (l : ℝ) / (2 : ℝ) ^ n :=
      hωk.2.symm.trans hωl.2
    have hpow : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) _
    have hkeq : (k : ℝ) = l := by
      have hmul := congrArg (fun z : ℝ => z * (2 : ℝ) ^ n) hgrid
      field_simp [ne_of_gt hpow] at hmul
      linarith
    have : k = l := by exact_mod_cast hkeq
    exact hkl this
  calc
    ∫⁻ ω in A, F ω ∂μ =
        ∑' k : ℕ,
          ∫⁻ ω in A ∩ {ω | dyadicCeiling (x ω) n = (k : ℝ) / (2 : ℝ) ^ n},
            F ω ∂μ :=
      lintegral_dyadicCeiling_strata μ x A n F hnull
    _ = ∑' k : ℕ,
          μ (A ∩ {ω | dyadicCeiling (x ω) n = (k : ℝ) / (2 : ℝ) ^ n}) * c :=
      tsum_congr hidentity
    _ = (∑' k : ℕ,
          μ (A ∩ {ω | dyadicCeiling (x ω) n = (k : ℝ) / (2 : ℝ) ^ n})) * c :=
      ENNReal.tsum_mul_right
        (f := fun k : ℕ =>
          μ (A ∩ {ω | dyadicCeiling (x ω) n = (k : ℝ) / (2 : ℝ) ^ n}))
        (a := c)
    _ = μ (⋃ k : ℕ,
          A ∩ {ω | dyadicCeiling (x ω) n = (k : ℝ) / (2 : ℝ) ^ n}) * c := by
      rw [measure_iUnion₀ hdisjoint.aedisjoint hnull]
    _ = μ A * c := by rw [dyadicCeiling_strata_iUnion_eq]

end LISPowerLaw.Proofs.StrongBranching

end
