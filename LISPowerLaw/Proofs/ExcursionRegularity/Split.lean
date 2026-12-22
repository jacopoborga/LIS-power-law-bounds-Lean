module

public import LISPowerLaw.Proofs.Regularity.Core
public import LISPowerLaw.Proofs.Regularity.BrownianBridge
public import LISPowerLaw.Proofs.ExcursionRegularity.Positivity
public import LISPowerLaw.Frozen.D10_vervaat
public import LISPowerLaw.Proofs.Brownian.FirstArgminMeasurable
public import LISPowerLaw.Proofs.Regularity.BrownianMinima

/-! Algebraic reductions for the no-equal-split property of excursion intervals. -/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped unitInterval NNReal

namespace LISPowerLaw.Proofs.ExcursionRegularity

/-- The Vervaat transform of an endpoint-matched path is zero at both endpoints. -/
theorem vervaat_endpoints_zero (f : C(I, ℝ)) (hend : f 0 = f 1) :
    LISPowerLaw.vervaat f 0 = 0 ∧ LISPowerLaw.vervaat f 1 = 0 := by
  let τ : I := LISPowerLaw.firstArgmin f
  have hzero : LISPowerLaw.vervaat f 0 = 0 := by
    by_cases hτ : τ = 1
    · simp [LISPowerLaw.vervaat, τ, hτ, hend]
    · have hτlt : (τ : ℝ) < 1 := by
        by_contra h
        have heq : τ = 1 := Subtype.ext (le_antisymm τ.2.2 (le_of_not_gt h))
        exact hτ heq
      have hfract : Int.fract (τ : ℝ) = (τ : ℝ) :=
        Int.fract_eq_self.mpr ⟨τ.2.1, hτlt⟩
      simp [LISPowerLaw.vervaat, τ, hfract]
  have hendV : LISPowerLaw.vervaat f 1 = LISPowerLaw.vervaat f 0 := by
    simp [LISPowerLaw.vervaat, Int.fract_add_one]
  exact ⟨hzero, hendV.trans hzero⟩

/-- Almost every excursion has zero values at both endpoints, transferred from the Vervaat bridge
law. -/
theorem ae_excursion_endpoints_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (e : Ω → C(I, ℝ))
    (he : LISPowerLaw.IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P, e ω 0 = 0 ∧ e ω 1 = 0 := by
  rcases he with ⟨Ω', mΩ', P', W, hcont, hP, hP', hW, he_raw, hv_raw, hlaw⟩
  let V : Ω' → I → ℝ := fun ω =>
    LISPowerLaw.vervaat (LISPowerLaw.bridgePath W hcont ω)
  have hVzero : ∀ᵐ ω ∂P', V ω 0 = 0 ∧ V ω 1 = 0 := by
    filter_upwards [LISPowerLaw.Proofs.Regularity.ae_bridgePath_endpoints_eq hW hcont]
      with ω hend
    exact vervaat_endpoints_zero (LISPowerLaw.bridgePath W hcont ω) hend
  let Bad : Set (I → ℝ) := {f | ¬ (f 0 = 0 ∧ f 1 = 0)}
  have hBad : MeasurableSet Bad := by measurability
  have hzeroV : P' {ω | V ω ∈ Bad} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hVzero] with ω hω
    simpa [Bad] using hω
  have hzeroE : P {ω | (e ω : I → ℝ) ∈ Bad} = 0 := by
    calc
      P {ω | (e ω : I → ℝ) ∈ Bad} = (P.map (fun ω => (e ω : I → ℝ))) Bad := by
        symm
        exact Measure.map_apply_of_aemeasurable he_raw hBad
      _ = (P'.map V) Bad := by rw [hlaw]
      _ = P' {ω | V ω ∈ Bad} := Measure.map_apply_of_aemeasurable hv_raw hBad
      _ = 0 := hzeroV
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzeroE] with ω hω
  simpa [Bad] using hω
/-- The last time before `m` at which the path is strictly below its value at `m`. -/
noncomputable def excursionLeftBoundary (f : C(I, ℝ)) (m : I) : I :=
  sSup {t : I | t ≤ m ∧ f t < f m}

/-- The first time after `m` at which the path is strictly below its value at `m`. -/
noncomputable def excursionRightBoundary (f : C(I, ℝ)) (m : I) : I :=
  sInf {t : I | m ≤ t ∧ f t < f m}

/-- A rational time in the unit interval, viewed as a point of `I`. -/
def excursionRationalUnitPoint (r : ℚ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) : I :=
  ⟨(r : ℝ), ⟨by exact_mod_cast hr₀, by exact_mod_cast hr₁⟩⟩

/-- Affinely parametrize a closed subinterval of `I` by the full unit interval. -/
noncomputable def affineIntervalParam (a b : I) : C(I, I) := by
  refine ⟨fun t => ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ), ?_⟩, ?_⟩
  · constructor
    · exact add_nonneg
        (mul_nonneg (by linarith [t.property.2]) a.property.1)
        (mul_nonneg t.property.1 b.property.1)
    · have hta : (1 - (t : ℝ)) * (a : ℝ) ≤ 1 - (t : ℝ) :=
        by simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left a.property.2 (by linarith [t.property.2]))
      have htb : (t : ℝ) * (b : ℝ) ≤ (t : ℝ) :=
        by simpa only [mul_one] using mul_le_mul_of_nonneg_left b.property.2 t.property.1
      nlinarith [t.property.1, t.property.2]
  · fun_prop

/-- The first global minimizer of `f` after rescaling `[0,1]` onto `[a,b]`. -/
noncomputable def affineIntervalFirstArgmin (f : C(I, ℝ)) (a b : I) : I :=
  affineIntervalParam a b
    (LISPowerLaw.firstArgmin (f.comp (affineIntervalParam a b)))

/-- For fixed endpoints, the first minimizer on the interval between them is measurable in the
continuous path. -/
theorem measurable_affineIntervalFirstArgmin (a b : I) :
    Measurable (fun f : C(I, ℝ) => affineIntervalFirstArgmin f a b) := by
  let u := affineIntervalParam a b
  have hu : Continuous (fun f : C(I, ℝ) => f.comp u) := by
    change Continuous (ContinuousMap.compRightAlgHom ℝ ℝ u)
    exact ContinuousMap.compRightAlgHom_continuous (R := ℝ) (A := ℝ) u
  have hm : Measurable (fun f : C(I, ℝ) => LISPowerLaw.firstArgmin (f.comp u)) :=
    LISPowerLaw.Brownian.measurable_firstArgmin.comp hu.measurable
  have huEval : Continuous (fun t : I => u t) := u.continuous
  change Measurable (fun f : C(I, ℝ) => u (LISPowerLaw.firstArgmin (f.comp u)))
  exact huEval.measurable.comp hm

/-- The first argmin belongs to the set of global minimizers. -/
theorem firstArgmin_is_minimum (f : C(I, ℝ)) :
    ∀ u : I, f (LISPowerLaw.firstArgmin f) ≤ f u := by
  let S : Set I := {s | ∀ u : I, f s ≤ f u}
  have hclosed : IsClosed S := by
    rw [show S = ⋂ u : I, {s : I | f s ≤ f u} by ext s; simp [S]]
    exact isClosed_iInter fun u => isClosed_le f.continuous continuous_const
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set I).Nonempty) f.continuous.continuousOn
  have hne : S.Nonempty := ⟨s₀, fun u => hmin (Set.mem_univ u)⟩
  have hmem : LISPowerLaw.firstArgmin f ∈ S := by
    change sInf S ∈ S
    exact hclosed.csInf_mem hne (OrderBot.bddBelow _)
  exact hmem

/-- The affine parametrization stays between its two endpoints. -/
theorem affineIntervalParam_bounds (a b s : I) (hab : a ≤ b) :
    a ≤ affineIntervalParam a b s ∧ affineIntervalParam a b s ≤ b := by
  change (a : ℝ) ≤ (1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ) ∧
    (1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ) ≤ (b : ℝ)
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  constructor
  · have hdiff := mul_nonneg s.property.1 (sub_nonneg.mpr habR)
    nlinarith [hdiff]
  · have hdiff := mul_nonneg (sub_nonneg.mpr s.property.2)
      (sub_nonneg.mpr habR)
    nlinarith [hdiff]

/-- Every value in `[a,b]` is attained by the affine interval parametrization when `a<b`. -/
theorem exists_affineIntervalParam_eq (a b t : I) (hab : (a : ℝ) < (b : ℝ))
    (hat : (a : ℝ) ≤ (t : ℝ)) (htb : (t : ℝ) ≤ (b : ℝ)) :
    ∃ s : I, affineIntervalParam a b s = t := by
  let s : I := ⟨((t : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)),
    ⟨div_nonneg (sub_nonneg.mpr hat) (le_of_lt (sub_pos.mpr hab)), by
      rw [div_le_one₀ (sub_pos.mpr hab)]
      exact sub_le_sub_right htb (a : ℝ)⟩⟩
  refine ⟨s, ?_⟩
  apply Subtype.ext
  change (1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ) = (t : ℝ)
  have hsval : (s : ℝ) = ((t : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) := rfl
  rw [hsval]
  field_simp
  ring

/-- If a path has a unique strict minimum on `[a,b]`, its first interval argmin is that point. -/
theorem affineIntervalFirstArgmin_eq_of_unique_minimum (f : C(I, ℝ)) (a b m : I)
    (hab : (a : ℝ) < (b : ℝ)) (ham : (a : ℝ) ≤ (m : ℝ)) (hmb : (m : ℝ) ≤ (b : ℝ))
    (huniq : ∀ t : I, (a : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ (b : ℝ) →
      t ≠ m → f m < f t) :
    affineIntervalFirstArgmin f a b = m := by
  let u := affineIntervalParam a b
  let z := LISPowerLaw.firstArgmin (f.comp u)
  let x := u z
  have hxI : (a : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (b : ℝ) := by
    exact affineIntervalParam_bounds a b z (le_of_lt hab)
  obtain ⟨s, hs⟩ := exists_affineIntervalParam_eq a b m hab ham hmb
  have hxmin : f x ≤ f m := by
    have h := firstArgmin_is_minimum (f.comp u) s
    dsimp [x, z, u] at h
    simpa [affineIntervalFirstArgmin, u, hs] using h
  apply Subtype.ext
  by_contra hne
  have hneSub : x ≠ m := by
    intro heq
    apply hne
    exact congrArg (fun t : I => (t : ℝ)) heq
  have hlt := huniq x hxI.1 hxI.2 hneSub
  exact (not_lt_of_ge hxmin) hlt

/-- The first interval argmin depends only on path values inside the interval. -/
theorem affineIntervalFirstArgmin_eq_of_eqOn (f g : C(I, ℝ)) (a b : I)
    (hab : a ≤ b)
    (heq : ∀ t : I, (a : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ (b : ℝ) → f t = g t) :
    affineIntervalFirstArgmin f a b = affineIntervalFirstArgmin g a b := by
  let u := affineIntervalParam a b
  have hpath : f.comp u = g.comp u := by
    apply ContinuousMap.ext
    intro s
    have hs := affineIntervalParam_bounds a b s hab
    exact heq (u s) (by exact_mod_cast hs.1) (by exact_mod_cast hs.2)
  unfold affineIntervalFirstArgmin
  exact congrArg u (congrArg LISPowerLaw.firstArgmin hpath)

/-- The left below-level boundary is unchanged when two paths agree up to the minimum time. -/
theorem excursionLeftBoundary_eq_of_eqOn_left (f g : C(I, ℝ)) (m : I)
    (heq : ∀ t : I, t ≤ m → f t = g t) :
    excursionLeftBoundary f m = excursionLeftBoundary g m := by
  have hsets : {t : I | t ≤ m ∧ f t < f m} = {t : I | t ≤ m ∧ g t < g m} := by
    ext t
    constructor <;> intro ht
    · change t ≤ m ∧ f t < f m at ht
      change t ≤ m ∧ g t < g m
      rw [heq t ht.1, heq m le_rfl] at ht
      exact ht
    · change t ≤ m ∧ g t < g m at ht
      change t ≤ m ∧ f t < f m
      rw [← heq t ht.1, ← heq m le_rfl] at ht
      exact ht
  unfold excursionLeftBoundary
  rw [hsets]

/-- The supremum of rational times at or before `m` where `f` is strictly below `f m`.
This countable version is the measurable representation of the left split boundary. -/
noncomputable def rationalExcursionLeftBoundary (f : C(I, ℝ)) (m : I) : ℝ :=
  ⨆ r : {r : ℚ // 0 ≤ r ∧ r ≤ 1},
    if (r.1 : ℝ) ≤ (m : ℝ) ∧
        f (excursionRationalUnitPoint r.1 r.2.1 r.2.2) < f m then
      (r.1 : ℝ) else 0

/-- The rational left-boundary approximation is measurable jointly in the path and time. -/
theorem measurable_rationalExcursionLeftBoundary :
    Measurable (fun z : C(I, ℝ) × I => rationalExcursionLeftBoundary z.1 z.2) := by
  change Measurable (fun z : C(I, ℝ) × I =>
    ⨆ r : {r : ℚ // 0 ≤ r ∧ r ≤ 1},
      if (r.1 : ℝ) ≤ (z.2 : ℝ) ∧
          z.1 (excursionRationalUnitPoint r.1 r.2.1 r.2.2) < z.1 z.2 then
        (r.1 : ℝ) else 0)
  apply Measurable.iSup
  intro r
  let t : I := excursionRationalUnitPoint r.1 r.2.1 r.2.2
  have ht : Measurable (fun z : C(I, ℝ) × I => z.1 t) := by
    exact (continuous_eval.comp (continuous_fst.prodMk continuous_const)).measurable
  have hm : Measurable (fun z : C(I, ℝ) × I => z.1 z.2) :=
    (continuous_eval.comp (continuous_fst.prodMk continuous_snd)).measurable
  have hcond : MeasurableSet {z : C(I, ℝ) × I |
      (t : ℝ) ≤ (z.2 : ℝ) ∧ z.1 t < z.1 z.2} := by
    measurability
  exact Measurable.ite hcond measurable_const measurable_const

/-- Continuity makes the countable rational supremum agree with the last below-level time. -/
theorem rationalExcursionLeftBoundary_eq (f : C(I, ℝ)) (m : I) :
    rationalExcursionLeftBoundary f m = (excursionLeftBoundary f m : ℝ) := by
  let A : Set I := {t | t ≤ m ∧ f t < f m}
  have hbound : BddAbove A := ⟨m, fun t ht => ht.1⟩
  have hRle : rationalExcursionLeftBoundary f m ≤ (excursionLeftBoundary f m : ℝ) := by
    unfold rationalExcursionLeftBoundary
    apply Real.iSup_le
    · intro r
      by_cases hc : (r.1 : ℝ) ≤ (m : ℝ) ∧
        f (excursionRationalUnitPoint r.1 r.2.1 r.2.2) < f m
      · rw [ite_eq_left hc]
        have hrmem : excursionRationalUnitPoint r.1 r.2.1 r.2.2 ∈ A := by
          exact ⟨by exact_mod_cast hc.1, hc.2⟩
        exact le_csSup hbound hrmem
      · rw [ite_eq_right hc]
        exact (excursionLeftBoundary f m).property.1
    · exact (excursionLeftBoundary f m).property.1
  have hRbound : rationalExcursionLeftBoundary f m ≤ 1 := by
    unfold rationalExcursionLeftBoundary
    apply Real.iSup_le
    · intro r
      by_cases hc : (r.1 : ℝ) ≤ (m : ℝ) ∧
        f (excursionRationalUnitPoint r.1 r.2.1 r.2.2) < f m
      · rw [ite_eq_left hc]
        exact_mod_cast r.2.2
      · rw [ite_eq_right hc]
        norm_num
    · norm_num
  have hRbdd : BddAbove (Set.range fun r : {r : ℚ // 0 ≤ r ∧ r ≤ 1} =>
      if (r.1 : ℝ) ≤ (m : ℝ) ∧
          f (excursionRationalUnitPoint r.1 r.2.1 r.2.2) < f m then (r.1 : ℝ) else 0) := by
    refine ⟨1, ?_⟩
    rintro y ⟨r, rfl⟩
    change (if (r.1 : ℝ) ≤ (m : ℝ) ∧
        f (excursionRationalUnitPoint r.1 r.2.1 r.2.2) < f m then
        (r.1 : ℝ) else 0) ≤ 1
    by_cases hc : (r.1 : ℝ) ≤ (m : ℝ) ∧
        f (excursionRationalUnitPoint r.1 r.2.1 r.2.2) < f m
    · rw [ite_eq_left hc]
      exact_mod_cast r.2.2
    · rw [ite_eq_right hc]
      norm_num
  have hRbase : 0 ≤ rationalExcursionLeftBoundary f m := by
    unfold rationalExcursionLeftBoundary
    apply Real.iSup_nonneg
    intro r
    by_cases hc : (r.1 : ℝ) ≤ (m : ℝ) ∧
        f (excursionRationalUnitPoint r.1 r.2.1 r.2.2) < f m
    · rw [ite_eq_left hc]
      exact_mod_cast r.2.1
    · rw [ite_eq_right hc]
  let rI : I := ⟨rationalExcursionLeftBoundary f m, hRbase, hRbound⟩
  have hsubset : ∀ t ∈ A, t ≤ rI := by
    intro t ht
    have htm : (t : ℝ) < (m : ℝ) := by
      by_contra h
      have hEq : t = m := Subtype.ext (le_antisymm ht.1 (le_of_not_gt h))
      subst t
      exact (lt_irrefl (f m)) ht.2
    have hopen : IsOpen {u : I | f u < f m} :=
      isOpen_lt f.continuous continuous_const
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds ht.2)
    let δ : ℝ := min ε (((m : ℝ) - (t : ℝ)) / 2)
    have hδ : 0 < δ := by
      dsimp [δ]
      exact lt_min hε (by linarith)
    obtain ⟨r, htr, hrupper⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + δ by linarith)
    have hr_lt_m : (r : ℝ) < (m : ℝ) := by
      have hδm : δ ≤ ((m : ℝ) - (t : ℝ)) / 2 := min_le_right _ _
      exact lt_of_lt_of_le hrupper (by linarith)
    have hr0 : 0 ≤ r := by exact_mod_cast (le_trans t.property.1 (le_of_lt htr))
    have hr1 : r ≤ 1 := by exact_mod_cast (le_trans hr_lt_m.le m.property.2)
    let rPoint : I := excursionRationalUnitPoint r hr0 hr1
    have hdistReal : dist (r : ℝ) (t : ℝ) < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith [htr, hε]
      · have hδε : δ ≤ ε := min_le_left _ _
        linarith [htr, hrupper]
    have hdist : dist rPoint t < ε := by
      simpa [rPoint, excursionRationalUnitPoint, Subtype.dist_eq] using hdistReal
    have hbelow : f rPoint < f m := hball (Metric.mem_ball.mpr hdist)
    have hcond : (r : ℝ) ≤ (m : ℝ) ∧ f rPoint < f m := ⟨hr_lt_m.le, hbelow⟩
    have hleTerm : (r : ℝ) ≤ rationalExcursionLeftBoundary f m := by
      unfold rationalExcursionLeftBoundary
      have hleIdx := le_ciSup hRbdd ⟨r, ⟨hr0, hr1⟩⟩
      rw [ite_eq_left hcond] at hleIdx
      exact hleIdx
    have hrbound : (t : ℝ) ≤ rationalExcursionLeftBoundary f m := le_trans (le_of_lt htr) hleTerm
    exact_mod_cast hrbound
  have hle : excursionLeftBoundary f m ≤ rI := by
    apply sSup_le
    intro t ht
    exact hsubset t (by simpa [A] using ht)
  have hleReal : (excursionLeftBoundary f m : ℝ) ≤ rationalExcursionLeftBoundary f m := by
    exact_mod_cast hle
  exact le_antisymm hRle hleReal

/-- The infimum of rational times at or after `m` where `f` is strictly below `f m`.
This countable version is the measurable representation of the right split boundary. -/
noncomputable def rationalExcursionRightBoundary (f : C(I, ℝ)) (m : I) : ℝ :=
  ⨅ r : {r : ℚ // 0 ≤ r ∧ r ≤ 1},
    if (m : ℝ) ≤ (r.1 : ℝ) ∧
        f (excursionRationalUnitPoint r.1 r.2.1 r.2.2) < f m then
      (r.1 : ℝ) else 1

/-- The rational right-boundary approximation is measurable jointly in the path and time. -/
theorem measurable_rationalExcursionRightBoundary :
    Measurable (fun z : C(I, ℝ) × I => rationalExcursionRightBoundary z.1 z.2) := by
  change Measurable (fun z : C(I, ℝ) × I =>
    ⨅ r : {r : ℚ // 0 ≤ r ∧ r ≤ 1},
      if (z.2 : ℝ) ≤ (r.1 : ℝ) ∧
          z.1 (excursionRationalUnitPoint r.1 r.2.1 r.2.2) < z.1 z.2 then
        (r.1 : ℝ) else 1)
  apply Measurable.iInf
  intro r
  let t : I := excursionRationalUnitPoint r.1 r.2.1 r.2.2
  have hcond : MeasurableSet {z : C(I, ℝ) × I |
      (z.2 : ℝ) ≤ (r.1 : ℝ) ∧ z.1 t < z.1 z.2} := by
    measurability
  exact Measurable.ite hcond measurable_const measurable_const

set_option linter.style.haveILetI false in
/-- Continuity makes the countable rational infimum agree with the first below-level time. -/
theorem rationalExcursionRightBoundary_eq (f : C(I, ℝ)) (m : I) :
    rationalExcursionRightBoundary f m = (excursionRightBoundary f m : ℝ) := by
  let A : Set I := {t | m ≤ t ∧ f t < f m}
  have hbound : BddBelow A := ⟨m, fun t ht => ht.1⟩
  have hRlower : BddBelow (Set.range fun r : {r : ℚ // 0 ≤ r ∧ r ≤ 1} =>
      if (m : ℝ) ≤ (r.1 : ℝ) ∧
          f (excursionRationalUnitPoint r.1 r.2.1 r.2.2) < f m then (r.1 : ℝ) else 1) := by
    refine ⟨0, ?_⟩
    rintro y ⟨r, rfl⟩
    change 0 ≤ if (m : ℝ) ≤ (r.1 : ℝ) ∧
        f (excursionRationalUnitPoint r.1 r.2.1 r.2.2) < f m then
        (r.1 : ℝ) else 1
    split_ifs with hc
    · exact_mod_cast r.2.1
    · norm_num
  have hRnonneg : 0 ≤ rationalExcursionRightBoundary f m :=
    Real.iInf_nonneg (fun r => by
      by_cases hc : (m : ℝ) ≤ (r.1 : ℝ) ∧
          f (excursionRationalUnitPoint r.1 r.2.1 r.2.2) < f m
      · rw [ite_eq_left hc]
        exact_mod_cast r.2.1
      · rw [ite_eq_right hc]
        norm_num)
  letI : Nonempty {r : ℚ // 0 ≤ r ∧ r ≤ 1} := ⟨⟨0, by norm_num, by norm_num⟩⟩
  have hRle1 : rationalExcursionRightBoundary f m ≤ 1 := by
    unfold rationalExcursionRightBoundary
    let rone : {r : ℚ // 0 ≤ r ∧ r ≤ 1} := ⟨1, by norm_num, by norm_num⟩
    have hidx := ciInf_le hRlower rone
    have hval : (if (m : ℝ) ≤ (rone.1 : ℝ) ∧
        f (excursionRationalUnitPoint rone.1 rone.2.1 rone.2.2) < f m then
          (rone.1 : ℝ) else 1) = 1 := by
      by_cases hc : (m : ℝ) ≤ (rone.1 : ℝ) ∧
          f (excursionRationalUnitPoint rone.1 rone.2.1 rone.2.2) < f m
      · rw [ite_eq_left hc]
        norm_num [rone]
      · rw [ite_eq_right hc]
    rw [hval] at hidx
    exact hidx
  let dI : I := ⟨rationalExcursionRightBoundary f m, hRnonneg, hRle1⟩
  have hRle : (excursionRightBoundary f m : ℝ) ≤ rationalExcursionRightBoundary f m := by
    apply le_ciInf
    intro r
    by_cases hc : (m : ℝ) ≤ (r.1 : ℝ) ∧
        f (excursionRationalUnitPoint r.1 r.2.1 r.2.2) < f m
    · rw [ite_eq_left hc]
      have hrmem : excursionRationalUnitPoint r.1 r.2.1 r.2.2 ∈ A := by
        exact ⟨by exact_mod_cast hc.1, hc.2⟩
      exact csInf_le hbound hrmem
    · rw [ite_eq_right hc]
      exact (excursionRightBoundary f m).property.2
  have hsubset : ∀ t ∈ A, dI ≤ t := by
    intro t ht
    have htm : (m : ℝ) < (t : ℝ) := by
      by_contra h
      have hEq : t = m := Subtype.ext (le_antisymm (le_of_not_gt h) ht.1)
      subst t
      exact (lt_irrefl (f m)) ht.2
    have hopen : IsOpen {u : I | f u < f m} :=
      isOpen_lt f.continuous continuous_const
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds ht.2)
    let δ : ℝ := min ε (((t : ℝ) - (m : ℝ)) / 2)
    have hδ : 0 < δ := by
      dsimp [δ]
      exact lt_min hε (by linarith)
    obtain ⟨r, hrLower, hrt⟩ := exists_rat_btwn (show (t : ℝ) - δ < (t : ℝ) by linarith)
    have hm_lt_r : (m : ℝ) < (r : ℝ) := by
      have hδm : δ ≤ ((t : ℝ) - (m : ℝ)) / 2 := min_le_right _ _
      linarith
    have hr0 : 0 ≤ r := by exact_mod_cast (le_trans m.property.1 hm_lt_r.le)
    have hr1 : r ≤ 1 := by exact_mod_cast (le_trans hrt.le t.property.2)
    let rPoint : I := excursionRationalUnitPoint r hr0 hr1
    have hdistReal : dist (r : ℝ) (t : ℝ) < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · have hδε : δ ≤ ε := min_le_left _ _
        linarith [hrLower]
      · linarith [hrt, hε]
    have hdist : dist rPoint t < ε := by
      simpa [rPoint, excursionRationalUnitPoint, Subtype.dist_eq] using hdistReal
    have hbelow : f rPoint < f m := hball (Metric.mem_ball.mpr hdist)
    have hcond : (m : ℝ) ≤ (r : ℝ) ∧ f rPoint < f m := ⟨hm_lt_r.le, hbelow⟩
    have hidx := ciInf_le hRlower ⟨r, ⟨hr0, hr1⟩⟩
    have hterm : rationalExcursionRightBoundary f m ≤ (r : ℝ) := by
      have hcond' : (m : ℝ) ≤ ((⟨r, ⟨hr0, hr1⟩⟩ : {r : ℚ // 0 ≤ r ∧ r ≤ 1}).1 : ℝ) ∧
          f (excursionRationalUnitPoint r hr0 hr1) < f m := hcond
      rw [ite_eq_left hcond'] at hidx
      exact hidx
    have hrbound : rationalExcursionRightBoundary f m ≤ (t : ℝ) :=
      le_trans hterm (by exact_mod_cast hrt.le)
    exact_mod_cast hrbound
  have hle : dI ≤ excursionRightBoundary f m := by
    apply le_sInf
    intro t ht
    exact hsubset t (by simpa [A] using ht)
  have hleReal : rationalExcursionRightBoundary f m ≤
      (excursionRightBoundary f m : ℝ) := by
    exact_mod_cast hle
  exact le_antisymm hleReal hRle

/-- The two countable split durations at the first minimizer of a fixed interval. -/
noncomputable def rationalIntervalSplitDurations (f : C(I, ℝ)) (a b : I) : ℝ × ℝ :=
  let m := affineIntervalFirstArgmin f a b
  (m - rationalExcursionLeftBoundary f m,
    rationalExcursionRightBoundary f m - m)

/-- For fixed interval endpoints, both rationally represented split durations are measurable
functions of the path. -/
theorem measurable_rationalIntervalSplitDurations (a b : I) :
    Measurable (fun f : C(I, ℝ) => rationalIntervalSplitDurations f a b) := by
  let m : C(I, ℝ) → I := fun f => affineIntervalFirstArgmin f a b
  have hm : Measurable m := measurable_affineIntervalFirstArgmin a b
  have hpair : Measurable (fun f : C(I, ℝ) => (f, m f)) :=
    measurable_id.prodMk hm
  have hleft : Measurable (fun f : C(I, ℝ) => rationalExcursionLeftBoundary f (m f)) :=
    measurable_rationalExcursionLeftBoundary.comp hpair
  have hright : Measurable (fun f : C(I, ℝ) => rationalExcursionRightBoundary f (m f)) :=
    measurable_rationalExcursionRightBoundary.comp hpair
  have hmReal : Measurable (fun f : C(I, ℝ) => (m f : ℝ)) :=
    continuous_subtypeVal.measurable.comp hm
  change Measurable (fun f : C(I, ℝ) =>
    (m f - rationalExcursionLeftBoundary f (m f),
      rationalExcursionRightBoundary f (m f) - m f))
  exact (hmReal.sub hleft).prodMk (hright.sub hmReal)

/-- Equality of rationally represented adjacent durations at a fixed interval argmin is a
measurable event in path space. -/
theorem measurableSet_rationalIntervalEqualSplit (a b : I) :
    MeasurableSet {f : C(I, ℝ) | (rationalIntervalSplitDurations f a b).1 =
      (rationalIntervalSplitDurations f a b).2} := by
  have h := measurable_rationalIntervalSplitDurations a b
  have hleft : Measurable (fun f : C(I, ℝ) =>
      (rationalIntervalSplitDurations f a b).1) := h.fst
  have hright : Measurable (fun f : C(I, ℝ) =>
      (rationalIntervalSplitDurations f a b).2) := h.snd
  exact measurableSet_eq_fun hleft hright
/-- The atomless bridge coordinate formed by subtracting two equal-length disjoint Brownian
increments. -/
def bridgePlateauCoordinate {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (b c d e : ℝ≥0) : Ω → ℝ :=
  fun ω => (W c ω - W b ω) - (W e ω - W d ω)

/-- The coordinate from two disjoint positive Brownian gaps has no atoms. -/
theorem ae_bridgePlateauCoordinate_ne_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) {b c d e : ℝ≥0}
    (hbc : b < c) (hcd : c ≤ d) (hde : d < e) (z : ℝ) :
    ∀ᵐ ω ∂P, bridgePlateauCoordinate W b c d e ω ≠ z := by
  let U : Ω → ℝ := fun ω => W c ω - W b ω
  let V : Ω → ℝ := fun ω => W e ω - W d ω
  have hind : IndepFun U V P :=
    LISPowerLaw.Proofs.Regularity.brownian_disjoint_increments_independent hW
      hbc.le hcd hde.le
  have hvar : nnDist (c : ℝ) (b : ℝ) ≠ 0 := by
    intro hz
    have hzR : (nnDist (c : ℝ) (b : ℝ) : ℝ) = 0 := by exact_mod_cast hz
    have hdist : dist (c : ℝ) (b : ℝ) = 0 := by simpa only [dist_nnDist] using hzR
    have hcb : (c : ℝ) = b := dist_eq_zero.mp hdist
    exact (ne_of_gt (by exact_mod_cast hbc)) hcb
  have hatom : NullSingletonClass (Measure.map U P) := by
    have hlaw := hW.hasLaw_sub c b
    change NullSingletonClass (Measure.map (W c - W b) P)
    rw [hlaw.map_eq]
    exact nullSingletonClass_gaussianReal hvar
  have hU : AEMeasurable U P := (hW.aemeasurable c).sub (hW.aemeasurable b)
  have hV : AEMeasurable V P := (hW.aemeasurable e).sub (hW.aemeasurable d)
  have hsum := LISPowerLaw.Proofs.Regularity.ae_indep_sum_ne_const_of_atomless
    hU hV.neg (hind.neg_right) hatom z
  filter_upwards [hsum] with ω hω
  simpa [bridgePlateauCoordinate, U, V, sub_eq_add_neg] using hω

/-- The law of the plateau coordinate assigns zero mass to every singleton. -/
theorem bridgePlateauCoordinate_nullSingletonClass {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) {b c d e : ℝ≥0}
    (hbc : b < c) (hcd : c ≤ d) (hde : d < e) :
    NullSingletonClass (Measure.map (bridgePlateauCoordinate W b c d e) P) := by
  constructor
  intro z
  have hcoord : AEMeasurable (bridgePlateauCoordinate W b c d e) P := by
    exact ((hW.aemeasurable c).sub (hW.aemeasurable b)).sub
      ((hW.aemeasurable e).sub (hW.aemeasurable d))
  have hset : MeasurableSet ({z} : Set ℝ) := measurableSet_singleton z
  rw [Measure.map_apply_of_aemeasurable hcoord hset]
  exact (measure_eq_zero_iff_ae_notMem).2 (ae_bridgePlateauCoordinate_ne_const hW hbc hcd hde z)

/-- The normalized covariance shape associated with the two-gap coordinate. -/
noncomputable def bridgePlateauProfile (b c d e : ℝ≥0) : C(I, ℝ) := by
  let den : ℝ := 2 * ((c : ℝ) - (b : ℝ))
  let shape : I → ℝ := fun t =>
    (min (t : ℝ) (c : ℝ) - min (t : ℝ) (b : ℝ)) -
      (min (t : ℝ) (e : ℝ) - min (t : ℝ) (d : ℝ))
  refine ⟨fun t => shape t / den, ?_⟩
  dsimp [den]
  fun_prop

/-- Remove the projected coordinate from the Brownian bridge path. -/
noncomputable def bridgePlateauResidualPath {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ ω, Continuous fun t => W t ω) (b c d e : ℝ≥0) (ω : Ω) : C(I, ℝ) :=
  LISPowerLaw.bridgePath W hcont ω -
    bridgePlateauProfile b c d e * ContinuousMap.const I (bridgePlateauCoordinate W b c d e ω)

/-- The variance of the difference of equal-length disjoint gaps is twice one gap length. -/
theorem covariance_bridgePlateauCoordinate_self {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) {b c d e : ℝ≥0}
    (hbc : b < c) (hcd : c ≤ d) (hde : d < e)
    (hlen : (c : ℝ) - (b : ℝ) = (e : ℝ) - (d : ℝ)) :
    cov[bridgePlateauCoordinate W b c d e, bridgePlateauCoordinate W b c d e; P] =
      2 * ((c : ℝ) - (b : ℝ)) := by
  let U : Ω → ℝ := fun ω => W c ω - W b ω
  let V : Ω → ℝ := fun ω => W e ω - W d ω
  let hpre := hW.toIsPreBrownianReal
  have hmem (t : ℝ≥0) : MemLp (W t) 2 P :=
    hpre.isGaussianProcess.hasGaussianLaw_eval t |>.memLp_two
  have hUmem : MemLp U 2 P := (hmem c).sub (hmem b)
  have hVmem : MemLp V 2 P := (hmem e).sub (hmem d)
  have hUU : cov[U, U; P] = (c : ℝ) - (b : ℝ) := by
    change cov[W c - W b, W c - W b; P] = _
    rw [covariance_sub_sub (hmem c) (hmem b) (hmem c) (hmem b),
      hpre.covariance_eval, hpre.covariance_eval, hpre.covariance_eval, hpre.covariance_eval]
    have hbcR : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast hbc.le
    simp only [NNReal.coe_min, min_self, min_eq_right hbcR, min_eq_left hbcR]
    ring
  have hVV : cov[V, V; P] = (e : ℝ) - (d : ℝ) := by
    change cov[W e - W d, W e - W d; P] = _
    rw [covariance_sub_sub (hmem e) (hmem d) (hmem e) (hmem d),
      hpre.covariance_eval, hpre.covariance_eval, hpre.covariance_eval, hpre.covariance_eval]
    have hdeR : (d : ℝ) ≤ (e : ℝ) := by exact_mod_cast hde.le
    simp only [NNReal.coe_min, min_self, min_eq_right hdeR, min_eq_left hdeR]
    ring
  have hUV : cov[U, V; P] = 0 := by
    change cov[W c - W b, W e - W d; P] = 0
    rw [covariance_sub_sub (hmem c) (hmem b) (hmem e) (hmem d),
      hpre.covariance_eval, hpre.covariance_eval, hpre.covariance_eval, hpre.covariance_eval]
    have hbcR : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast hbc.le
    have hcdR : (c : ℝ) ≤ (d : ℝ) := by exact_mod_cast hcd
    have hdeR : (d : ℝ) ≤ (e : ℝ) := by exact_mod_cast hde.le
    simp only [NNReal.coe_min]
    rw [min_eq_left (le_trans hcdR hdeR), min_eq_left hcdR,
      min_eq_left (le_trans hbcR (le_trans hcdR hdeR)),
      min_eq_left (le_trans hbcR hcdR)]
    ring
  have hVU : cov[V, U; P] = 0 := by rw [covariance_comm, hUV]
  change cov[U - V, U - V; P] = _
  rw [covariance_sub_sub hUmem hVmem hUmem hVmem, hUU, hUV, hVU, hVV, hlen]
  ring

/-- The covariance of the two-gap coordinate with a bridge value is its unnormalized profile. -/
theorem covariance_bridgePlateauCoordinate_bridgePath {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω)
    {b c d e : ℝ≥0} (hbc : b < c) (hcd : c ≤ d) (hde : d < e)
    (he1 : e ≤ 1) (t : I) :
    cov[bridgePlateauCoordinate W b c d e,
      (fun ω => LISPowerLaw.bridgePath W hcont ω t); P] =
      (min (t : ℝ) (c : ℝ) - min (t : ℝ) (b : ℝ)) -
        (min (t : ℝ) (e : ℝ) - min (t : ℝ) (d : ℝ)) -
        (t : ℝ) * (((c : ℝ) - (b : ℝ)) - ((e : ℝ) - (d : ℝ))) := by
  let hpre := hW.toIsPreBrownianReal
  let U : Ω → ℝ := fun ω => W c ω - W b ω
  let V : Ω → ℝ := fun ω => W e ω - W d ω
  let t' : ℝ≥0 := (t : ℝ).toNNReal
  have hmem (s : ℝ≥0) : MemLp (W s) 2 P :=
    hpre.isGaussianProcess.hasGaussianLaw_eval s |>.memLp_two
  have hsU : MemLp U 2 P := (hmem c).sub (hmem b)
  have hsV : MemLp V 2 P := (hmem e).sub (hmem d)
  have hUt : cov[U, W t'; P] = min (t : ℝ) (c : ℝ) - min (t : ℝ) (b : ℝ) := by
    change cov[W c - W b, W t'; P] = _
    rw [covariance_sub_left (hmem c) (hmem b) (hmem t'),
      hpre.covariance_eval, hpre.covariance_eval, NNReal.coe_min]
    have htcoe : (t' : ℝ) = (t : ℝ) := Real.coe_toNNReal _ t.property.1
    simp only [NNReal.coe_min, htcoe, min_comm]
  have hUone : cov[U, (fun ω => (t : ℝ) * W 1 ω); P] =
      (t : ℝ) * ((c : ℝ) - (b : ℝ)) := by
    change cov[W c - W b, (fun ω => (t : ℝ) * W 1 ω); P] = _
    have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast le_trans hcd (le_trans hde.le he1)
    have hb1 : (b : ℝ) ≤ 1 := le_trans (by exact_mod_cast hbc.le) hc1
    calc
      cov[W c - W b, (fun ω => (t : ℝ) * W 1 ω); P] =
          (t : ℝ) * cov[W c - W b, W 1; P] := covariance_const_mul_right _
      _ = (t : ℝ) * (cov[W c, W 1; P] - cov[W b, W 1; P]) := by
        rw [covariance_sub_left (hmem c) (hmem b) (hmem 1)]
      _ = (t : ℝ) * ((c : ℝ) - (b : ℝ)) := by
        rw [hpre.covariance_eval, hpre.covariance_eval]
        simp only [NNReal.coe_min, NNReal.coe_one]
        rw [min_eq_left hc1, min_eq_left hb1]
  have hVt : cov[V, W t'; P] = min (t : ℝ) (e : ℝ) - min (t : ℝ) (d : ℝ) := by
    change cov[W e - W d, W t'; P] = _
    rw [covariance_sub_left (hmem e) (hmem d) (hmem t'),
      hpre.covariance_eval, hpre.covariance_eval, NNReal.coe_min]
    have htcoe : (t' : ℝ) = (t : ℝ) := Real.coe_toNNReal _ t.property.1
    simp only [NNReal.coe_min, htcoe, min_comm]
  have hVone : cov[V, (fun ω => (t : ℝ) * W 1 ω); P] =
      (t : ℝ) * ((e : ℝ) - (d : ℝ)) := by
    change cov[W e - W d, (fun ω => (t : ℝ) * W 1 ω); P] = _
    have hd1 : (d : ℝ) ≤ 1 := by exact_mod_cast le_trans hde.le he1
    have he1R : (e : ℝ) ≤ 1 := by exact_mod_cast he1
    calc
      cov[W e - W d, (fun ω => (t : ℝ) * W 1 ω); P] =
          (t : ℝ) * cov[W e - W d, W 1; P] := covariance_const_mul_right _
      _ = (t : ℝ) * (cov[W e, W 1; P] - cov[W d, W 1; P]) := by
        rw [covariance_sub_left (hmem e) (hmem d) (hmem 1)]
      _ = (t : ℝ) * ((e : ℝ) - (d : ℝ)) := by
        rw [hpre.covariance_eval, hpre.covariance_eval]
        simp only [NNReal.coe_min, NNReal.coe_one]
        rw [min_eq_left he1R, min_eq_left hd1]
  have hcov := covariance_sub_sub hsU hsV (hmem t') ((hmem 1).const_mul (t : ℝ))
  change cov[U - V, W t' - (fun ω => (t : ℝ) * W 1 ω); P] = _
  rw [hcov]
  rw [hUt, hUone, hVt, hVone]
  ring

/-- The normalized profile is the covariance with the bridge divided by the coordinate variance. -/
theorem covariance_bridgePlateauCoordinate_bridgePath_eq_profile {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) {b c d e : ℝ≥0}
    (hbc : b < c) (hcd : c ≤ d) (hde : d < e) (he1 : e ≤ 1)
    (hlen : (c : ℝ) - (b : ℝ) = (e : ℝ) - (d : ℝ)) (t : I) :
    cov[bridgePlateauCoordinate W b c d e,
      (fun ω => LISPowerLaw.bridgePath W hcont ω t); P] =
      bridgePlateauProfile b c d e t *
        (2 * ((c : ℝ) - (b : ℝ))) := by
  rw [covariance_bridgePlateauCoordinate_bridgePath hW hcont hbc hcd hde he1 t]
  have hgap : ((c : ℝ) - (b : ℝ)) - ((e : ℝ) - (d : ℝ)) = 0 := sub_eq_zero.mpr hlen
  rw [hgap, mul_zero, sub_zero]
  simp only [bridgePlateauProfile, ContinuousMap.coe_mk]
  have hpos : 0 < (c : ℝ) - (b : ℝ) := sub_pos.mpr (by exact_mod_cast hbc)
  field_simp

/-- Every residual bridge evaluation has zero covariance with the plateau coordinate. -/
theorem covariance_bridgePlateauCoordinate_residual_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω)
    {b c d e : ℝ≥0} (hbc : b < c) (hcd : c ≤ d) (hde : d < e) (he1 : e ≤ 1)
    (hlen : (c : ℝ) - (b : ℝ) = (e : ℝ) - (d : ℝ)) (t : I) :
    cov[bridgePlateauCoordinate W b c d e,
      (fun ω => bridgePlateauResidualPath W hcont b c d e ω t); P] = 0 := by
  let hpre := hW.toIsPreBrownianReal
  let X : Ω → ℝ := bridgePlateauCoordinate W b c d e
  let B : Ω → ℝ := fun ω => LISPowerLaw.bridgePath W hcont ω t
  have hmem (s : ℝ≥0) : MemLp (W s) 2 P :=
    hpre.isGaussianProcess.hasGaussianLaw_eval s |>.memLp_two
  have hX : MemLp X 2 P :=
    ((hmem c).sub (hmem b)).sub ((hmem e).sub (hmem d))
  have hB : MemLp B 2 P := by
    change MemLp (fun ω => W ((t : ℝ).toNNReal) ω - (t : ℝ) * W 1 ω) 2 P
    exact (hmem ((t : ℝ).toNNReal)).sub ((hmem 1).const_mul (t : ℝ))
  change cov[X, B - (fun ω => bridgePlateauProfile b c d e t * X ω); P] = 0
  rw [covariance_sub_right hX hB (hX.const_mul (bridgePlateauProfile b c d e t)),
    covariance_const_mul_right,
    covariance_bridgePlateauCoordinate_bridgePath_eq_profile hW hcont hbc hcd hde he1 hlen t,
    covariance_bridgePlateauCoordinate_self hW hbc hcd hde hlen]
  ring

/-- The Gaussian plateau coordinate is independent of its whole residual bridge path. -/
theorem bridgePlateauCoordinate_indep_residualPath {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hcont : ∀ ω, Continuous fun t => W t ω)
    {b c d e : ℝ≥0} (hbc : b < c) (hcd : c ≤ d) (hde : d < e)
    (he1 : e ≤ 1) (hlen : (c : ℝ) - (b : ℝ) = (e : ℝ) - (d : ℝ)) :
    IndepFun (bridgePlateauCoordinate W b c d e)
      (bridgePlateauResidualPath W hcont b c d e) P := by
  let X : Unit → Ω → ℝ := fun _ ω => bridgePlateauCoordinate W b c d e ω
  let R : I → Ω → ℝ := fun t ω => bridgePlateauResidualPath W hcont b c d e ω t
  let H : Sum Unit I → Ω → ℝ := Sum.elim X R
  let hpre := hW.toIsPreBrownianReal
  have hjoint : IsGaussianProcess H P := by
    apply hpre.isGaussianProcess.of_isGaussianProcess
    intro i
    cases i with
    | inl u =>
        let times : Finset ℝ≥0 := {b, c, d, e}
        refine ⟨times, {
          toFun := fun z => z ⟨c, by simp [times]⟩ - z ⟨b, by simp [times]⟩ -
            z ⟨e, by simp [times]⟩ + z ⟨d, by simp [times]⟩
          map_add' := by intro z w; simp; ring
          map_smul' := by intro a z; simp [sub_eq_add_neg]; ring }, ?_⟩
        intro ω
        simp [H, X, bridgePlateauCoordinate, sub_eq_add_neg, times]
        ring
    | inr t =>
        let t' : ℝ≥0 := (t : ℝ).toNNReal
        let times : Finset ℝ≥0 := {b, c, d, e, t', 1}
        refine ⟨times, {
          toFun := fun z => z ⟨t', by simp [times]⟩ - (t : ℝ) * z ⟨1, by simp [times]⟩ -
            bridgePlateauProfile b c d e t *
              (z ⟨c, by simp [times]⟩ - z ⟨b, by simp [times]⟩ -
                z ⟨e, by simp [times]⟩ + z ⟨d, by simp [times]⟩)
          map_add' := by intro z w; simp only [Pi.add_apply]; ring
          map_smul' := by
            intro a z
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            ring }, ?_⟩
        intro ω
        simp [H, R, X, bridgePlateauResidualPath, bridgePlateauCoordinate,
          LISPowerLaw.bridgePath, t', times]
        left
        ring
  have hmX (u : Unit) : AEMeasurable (X u) P := by
    simp only [X]
    exact ((hW.aemeasurable c).sub (hW.aemeasurable b)).sub
      ((hW.aemeasurable e).sub (hW.aemeasurable d))
  have hmR (t : I) : AEMeasurable (R t) P := by
    simp only [R]
    change AEMeasurable
      (fun ω => LISPowerLaw.bridgePath W hcont ω t -
        bridgePlateauProfile b c d e t * bridgePlateauCoordinate W b c d e ω) P
    have hprof : AEMeasurable (fun _ : Ω => bridgePlateauProfile b c d e t) P :=
      aemeasurable_const
    have hbridge := (hW.aemeasurable ((t : ℝ).toNNReal)).sub
      ((show AEMeasurable (fun _ : Ω => (t : ℝ)) P from aemeasurable_const).mul
        (hW.aemeasurable 1))
    have hcoord := ((hW.aemeasurable c).sub (hW.aemeasurable b)).sub
      ((hW.aemeasurable e).sub (hW.aemeasurable d))
    convert hbridge.sub (hprof.mul hcoord) using 1
    ext ω
    simp [LISPowerLaw.bridgePath, bridgePlateauCoordinate]
  have hcov : ∀ u : Unit, ∀ t : I, cov[X u, R t; P] = 0 := by
    intro u t
    simpa [X, R] using
      covariance_bridgePlateauCoordinate_residual_eval hW hcont hbc hcd hde he1 hlen t
  have hcoord : IndepFun (fun ω u => X u ω) (fun ω t => R t ω) P :=
    IsGaussianProcess.indepFun_of_covariance_eq_zero hjoint hmX hmR hcov
  have hcoord' := hcoord.comp (measurable_pi_apply ()) measurable_id
  have hcoord'' : IndepFun (bridgePlateauCoordinate W b c d e)
      (fun ω t => bridgePlateauResidualPath W hcont b c d e ω t) P := by
    simpa [X, R, Function.comp_def] using hcoord'
  have hRmeas : Measurable[MeasurableSpace.comap
      (fun ω t => bridgePlateauResidualPath W hcont b c d e ω t) inferInstance]
      (fun ω t => bridgePlateauResidualPath W hcont b c d e ω t) :=
    Measurable.of_comap_le le_rfl
  have hpair : IndepFun (bridgePlateauCoordinate W b c d e)
      (fun ω => (bridgePlateauResidualPath W hcont b c d e ω, (0 : C(Unit, ℝ)))) P := by
    apply LISPowerLaw.Proofs.Regularity.indepFun_continuousMap_pair_of_eval hcoord''
    · intro t
      exact (measurable_pi_apply t).comp hRmeas
    · intro t
      exact measurable_const
  have hfst := hpair.comp measurable_id measurable_fst
  simpa [Function.comp_def] using hfst

/-- The normalized bridge profile vanishes up to the first gap. -/
theorem bridgePlateauProfile_eq_zero_before (b c d e : ℝ≥0) (t : I)
    (ht : (t : ℝ) ≤ (b : ℝ)) (hbc : b < c) (hcd : c ≤ d) (hde : d < e)
    : bridgePlateauProfile b c d e t = 0 := by
  simp only [bridgePlateauProfile, ContinuousMap.coe_mk]
  have hbd : (b : ℝ) ≤ (d : ℝ) := by exact_mod_cast hbc.le.trans hcd
  have hbe : (b : ℝ) ≤ (e : ℝ) := le_trans hbd (by exact_mod_cast hde.le)
  rw [min_eq_left (ht.trans (by exact_mod_cast hbc.le)), min_eq_left ht,
    min_eq_left (ht.trans hbd), min_eq_left (ht.trans hbe)]
  simp

/-- Between equal-length disjoint gaps the normalized bridge profile is one half. -/
theorem bridgePlateauProfile_eq_half_between (b c d e : ℝ≥0) (t : I)
    (hbc : b < c) (hde : d < e)
    (htc : (c : ℝ) ≤ (t : ℝ)) (htd : (t : ℝ) ≤ (d : ℝ))
    (hlen : (c : ℝ) - (b : ℝ) = (e : ℝ) - (d : ℝ)) :
    bridgePlateauProfile b c d e t = (1 / 2 : ℝ) := by
  simp only [bridgePlateauProfile, ContinuousMap.coe_mk]
  have hbt : (b : ℝ) ≤ (t : ℝ) := le_trans (by exact_mod_cast hbc.le) htc
  have hte : (t : ℝ) ≤ (e : ℝ) := le_trans htd (by exact_mod_cast hde.le)
  rw [min_eq_right htc, min_eq_right hbt, min_eq_left hte, min_eq_left htd]
  rw [show (c : ℝ) - (b : ℝ) - ((t : ℝ) - (t : ℝ)) = (c : ℝ) - (b : ℝ) by ring]
  rw [hlen]
  have hpos : 0 < (e : ℝ) - (d : ℝ) := sub_pos.mpr (by exact_mod_cast hde)
  have hneq : 2 * ((e : ℝ) - (d : ℝ)) ≠ 0 := by positivity
  field_simp

/-- The residual continuous bridge path is a.e. measurable as a path-valued random variable. -/
theorem aemeasurable_bridgePlateauResidualPath {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t => W t ω) (b c d e : ℝ≥0) :
    AEMeasurable (bridgePlateauResidualPath W hcont b c d e) P := by
  apply LISPowerLaw.Proofs.Regularity.aemeasurable_compact_continuous_path
  · intro t
    change AEMeasurable
      (fun ω => LISPowerLaw.bridgePath W hcont ω t -
        bridgePlateauProfile b c d e t * bridgePlateauCoordinate W b c d e ω) P
    have hprof : AEMeasurable (fun _ : Ω => bridgePlateauProfile b c d e t) P :=
      aemeasurable_const
    have hbridge := (hW.aemeasurable ((t : ℝ).toNNReal)).sub
      ((show AEMeasurable (fun _ : Ω => (t : ℝ)) P from aemeasurable_const).mul
        (hW.aemeasurable 1))
    have hcoord := ((hW.aemeasurable c).sub (hW.aemeasurable b)).sub
      ((hW.aemeasurable e).sub (hW.aemeasurable d))
    convert hbridge.sub (hprof.mul hcoord) using 1
    ext ω
    simp [LISPowerLaw.bridgePath, bridgePlateauCoordinate]

/-- Before the first gap, removing the plateau coordinate leaves the bridge unchanged. -/
theorem bridgePlateauResidualPath_eq_bridgePath_before {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ ω, Continuous fun t => W t ω) (b c d e : ℝ≥0) (ω : Ω) (t : I)
    (hbc : b < c) (hcd : c ≤ d) (hde : d < e) (ht : (t : ℝ) ≤ (b : ℝ)) :
    bridgePlateauResidualPath W hcont b c d e ω t = LISPowerLaw.bridgePath W hcont ω t := by
  change (LISPowerLaw.bridgePath W hcont ω -
    bridgePlateauProfile b c d e * ContinuousMap.const I
      (bridgePlateauCoordinate W b c d e ω)) t = _
  rw [sub_apply, mul_apply, ContinuousMap.const_apply,
    bridgePlateauProfile_eq_zero_before b c d e t ht hbc hcd hde]
  simp
/-- If a rationally localized strict minimum is the only minimizer on `[p,q]`, then the last
strictly-below-level time on its left lies no later than `p`. -/
theorem excursionLeftBoundary_le_of_uniqueMinOnInterval (f : C(I, ℝ)) (m : I)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hmq : (m : ℝ) ≤ q)
    (huniq : ∀ t : I, p ≤ (t : ℝ) → (t : ℝ) ≤ q → t ≠ m → f m < f t) :
    (excursionLeftBoundary f m : ℝ) ≤ p := by
  let pI : I := ⟨p, hp0, hp1⟩
  have hle : excursionLeftBoundary f m ≤ pI := by
    apply sSup_le
    intro t ht
    change (t : ℝ) ≤ p
    by_contra htp
    have hpt : p < (t : ℝ) := lt_of_not_ge htp
    have htm : t ≠ m := by
      intro h
      subst t
      exact (lt_irrefl (f m)) ht.2
    exact (not_lt_of_ge (le_of_lt (huniq t hpt.le (le_trans ht.1 hmq) htm))) ht.2
  exact_mod_cast hle

/-- If a rationally localized strict minimum is the only minimizer on `[p,q]`, then the first
strictly-below-level time on its right lies no earlier than `q`. -/
theorem le_excursionRightBoundary_of_uniqueMinOnInterval (f : C(I, ℝ)) (m : I)
    {p q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpm : p ≤ (m : ℝ))
    (huniq : ∀ t : I, p ≤ (t : ℝ) → (t : ℝ) ≤ q → t ≠ m → f m < f t) :
    q ≤ (excursionRightBoundary f m : ℝ) := by
  let qI : I := ⟨q, hq0, hq1⟩
  have hle : qI ≤ excursionRightBoundary f m := by
    apply le_sInf
    intro t ht
    change q ≤ (t : ℝ)
    by_contra hqt
    have htq : (t : ℝ) < q := lt_of_not_ge hqt
    have htm : t ≠ m := by
      intro h
      subst t
      exact (lt_irrefl (f m)) ht.2
    exact (not_lt_of_ge (le_of_lt (huniq t (le_trans hpm ht.1) htq.le htm))) ht.2
  exact_mod_cast hle

/-- The left boundary in the split definition always lies at or before the local minimum. -/
theorem excursionLeftBoundary_le (f : C(I, ℝ)) (m : I) :
    excursionLeftBoundary f m ≤ m := by
  exact sSup_le fun t ht => ht.1

/-- The right boundary in the split definition always lies at or after the local minimum. -/
theorem le_excursionRightBoundary (f : C(I, ℝ)) (m : I) :
    m ≤ excursionRightBoundary f m := by
  exact le_sInf fun t ht => ht.1

/-- Continuity places the left boundary at or below the level whose excursion interval it bounds. -/
theorem excursionLeftBoundary_value_le (f : C(I, ℝ)) (m : I)
    (hne : ({t : I | t ≤ m ∧ f t < f m}).Nonempty) :
    f (excursionLeftBoundary f m) ≤ f m := by
  let A : Set I := {t | t ≤ m ∧ f t < f m}
  have hbound : BddAbove A := ⟨m, fun t ht => ht.1⟩
  have hclosure : closure A ⊆ {t : I | f t ≤ f m} := by
    apply closure_minimal ?_ (isClosed_le f.continuous continuous_const)
    rintro t ⟨_, ht⟩
    exact le_of_lt ht
  exact hclosure (csSup_mem_closure hne hbound)

/-- Continuity places the right boundary at or below the level whose excursion interval it bounds. -/
theorem excursionRightBoundary_value_le (f : C(I, ℝ)) (m : I)
    (hne : ({t : I | m ≤ t ∧ f t < f m}).Nonempty) :
    f (excursionRightBoundary f m) ≤ f m := by
  let A : Set I := {t | m ≤ t ∧ f t < f m}
  have hbound : BddBelow A := ⟨m, fun t ht => ht.1⟩
  have hclosure : closure A ⊆ {t : I | f t ≤ f m} := by
    apply closure_minimal ?_ (isClosed_le f.continuous continuous_const)
    rintro t ⟨_, ht⟩
    exact le_of_lt ht
  exact hclosure (csInf_mem_closure hne hbound)

/-- If the left boundary is strictly before `m`, continuity prevents it from lying below the
excursion level: otherwise the sublevel set would extend to its right. -/
theorem excursionLeftBoundary_value_eq (f : C(I, ℝ)) (m : I)
    (hne : ({t : I | t ≤ m ∧ f t < f m}).Nonempty)
    (hgm : (excursionLeftBoundary f m : ℝ) < (m : ℝ)) :
    f (excursionLeftBoundary f m) = f m := by
  apply le_antisymm (excursionLeftBoundary_value_le f m hne)
  by_contra hnot
  have hbelow : f (excursionLeftBoundary f m) < f m := lt_of_not_ge hnot
  have hopen : IsOpen {t : I | f t < f m} :=
    isOpen_lt f.continuous continuous_const
  have hnhds : {t : I | f t < f m} ∈ 𝓝 (excursionLeftBoundary f m) :=
    hopen.mem_nhds hbelow
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ : ℝ := min ε ((m : ℝ) - (excursionLeftBoundary f m : ℝ))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min hε (sub_pos.mpr hgm)
  let u : I := ⟨(excursionLeftBoundary f m : ℝ) + δ / 2, ⟨by
      have hg0 : 0 ≤ (excursionLeftBoundary f m : ℝ) :=
        (excursionLeftBoundary f m).property.1
      linarith, by
      have hδm : δ ≤ (m : ℝ) - (excursionLeftBoundary f m : ℝ) :=
        min_le_right _ _
      have hu : (excursionLeftBoundary f m : ℝ) + δ / 2 < (m : ℝ) := by linarith
      exact le_trans hu.le m.property.2⟩⟩
  have hdist : dist (u : ℝ) (excursionLeftBoundary f m : ℝ) = δ / 2 := by
    dsimp [u]
    rw [Real.dist_eq]
    rw [show (excursionLeftBoundary f m : ℝ) + δ / 2 -
      (excursionLeftBoundary f m : ℝ) = δ / 2 by ring]
    rw [abs_of_nonneg (by positivity : 0 ≤ δ / 2)]
  have hclose : dist (u : ℝ) (excursionLeftBoundary f m : ℝ) < ε := by
    rw [hdist]
    dsimp [δ]
    have : min ε ((m : ℝ) - (excursionLeftBoundary f m : ℝ)) ≤ ε := min_le_left _ _
    linarith
  have huBelow : f u < f m := hball (Metric.mem_ball.mpr hclose)
  have huR : (u : ℝ) < (m : ℝ) := by
    have hδm : δ ≤ (m : ℝ) - (excursionLeftBoundary f m : ℝ) := min_le_right _ _
    dsimp [u]
    linarith
  have huMem : u ∈ {t : I | t ≤ m ∧ f t < f m} :=
    ⟨by exact_mod_cast huR.le, huBelow⟩
  have huLe : u ≤ excursionLeftBoundary f m :=
    le_csSup (⟨m, fun t ht => ht.1⟩) huMem
  have hgu : (excursionLeftBoundary f m : ℝ) < (u : ℝ) := by
    dsimp [u]
    linarith [hδ]
  have huLeR : (u : ℝ) ≤ (excursionLeftBoundary f m : ℝ) := by exact_mod_cast huLe
  exact (not_le_of_gt hgu) huLeR

/-- If the right boundary is strictly after `m`, continuity prevents it from lying below the
excursion level: otherwise the sublevel set would extend to its left. -/
theorem excursionRightBoundary_value_eq (f : C(I, ℝ)) (m : I)
    (hne : ({t : I | m ≤ t ∧ f t < f m}).Nonempty)
    (hmd : (m : ℝ) < (excursionRightBoundary f m : ℝ)) :
    f (excursionRightBoundary f m) = f m := by
  apply le_antisymm (excursionRightBoundary_value_le f m hne)
  by_contra hnot
  have hbelow : f (excursionRightBoundary f m) < f m := lt_of_not_ge hnot
  have hopen : IsOpen {t : I | f t < f m} :=
    isOpen_lt f.continuous continuous_const
  have hnhds : {t : I | f t < f m} ∈ 𝓝 (excursionRightBoundary f m) :=
    hopen.mem_nhds hbelow
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ : ℝ := min ε ((excursionRightBoundary f m : ℝ) - (m : ℝ))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min hε (sub_pos.mpr hmd)
  let u : I := ⟨(excursionRightBoundary f m : ℝ) - δ / 2, ⟨by
      have hδm : δ ≤ (excursionRightBoundary f m : ℝ) - (m : ℝ) :=
        min_le_right _ _
      have hu : (m : ℝ) < (excursionRightBoundary f m : ℝ) - δ / 2 := by linarith
      exact (m.property.1.trans hu.le), by
      have hd1 : (excursionRightBoundary f m : ℝ) ≤ 1 :=
        (excursionRightBoundary f m).property.2
      linarith [hδ]⟩⟩
  have hdist : dist (u : ℝ) (excursionRightBoundary f m : ℝ) = δ / 2 := by
    dsimp [u]
    rw [Real.dist_eq]
    rw [show (excursionRightBoundary f m : ℝ) - δ / 2 -
      (excursionRightBoundary f m : ℝ) = -(δ / 2) by ring]
    rw [abs_of_nonpos (neg_nonpos.mpr (div_nonneg hδ.le (by norm_num)))]
    ring
  have hclose : dist (u : ℝ) (excursionRightBoundary f m : ℝ) < ε := by
    rw [hdist]
    dsimp [δ]
    have : min ε ((excursionRightBoundary f m : ℝ) - (m : ℝ)) ≤ ε := min_le_left _ _
    linarith
  have huBelow : f u < f m := hball (Metric.mem_ball.mpr hclose)
  have huR : (m : ℝ) < (u : ℝ) := by
    have hδm : δ ≤ (excursionRightBoundary f m : ℝ) - (m : ℝ) := min_le_right _ _
    dsimp [u]
    linarith
  have huMem : u ∈ {t : I | m ≤ t ∧ f t < f m} :=
    ⟨by exact_mod_cast huR.le, huBelow⟩
  have hdLe : excursionRightBoundary f m ≤ u :=
    csInf_le (OrderBot.bddBelow _) huMem
  have hdLeR : (excursionRightBoundary f m : ℝ) ≤ (u : ℝ) := by exact_mod_cast hdLe
  have hdu : (u : ℝ) < (excursionRightBoundary f m : ℝ) := by
    dsimp [u]
    linarith [hδ]
  exact (not_le_of_gt hdu) hdLeR

/-- A nonempty left sublevel set cannot have its supremum at a local minimum. -/
theorem excursionLeftBoundary_lt_of_localMin (f : C(I, ℝ)) (m : I)
    (hne : ({t : I | t ≤ m ∧ f t < f m}).Nonempty)
    (hmin : IsLocalMin (fun t : I => f t) m) :
    (excursionLeftBoundary f m : ℝ) < (m : ℝ) := by
  have hle : excursionLeftBoundary f m ≤ m := excursionLeftBoundary_le f m
  have hbound : BddAbove {t : I | t ≤ m ∧ f t < f m} :=
    ⟨m, fun t ht => ht.1⟩
  have hclosure : excursionLeftBoundary f m ∈
      closure {t : I | t ≤ m ∧ f t < f m} := by
    exact csSup_mem_closure hne hbound
  by_contra hnot
  have heq : excursionLeftBoundary f m = m := le_antisymm hle (le_of_not_gt hnot)
  rw [heq] at hclosure
  change ∀ᶠ u : I in 𝓝 m, f m ≤ f u at hmin
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmin
  obtain ⟨t, ht, hdist⟩ := Metric.mem_closure_iff.mp hclosure ε hε
  have hdist' : dist t m < ε := by simpa [dist_comm] using hdist
  have hge := hball (Metric.mem_ball.mpr hdist')
  exact (not_lt_of_ge hge) ht.2

/-- A nonempty right sublevel set cannot have its infimum at a local minimum. -/
theorem m_lt_excursionRightBoundary_of_localMin (f : C(I, ℝ)) (m : I)
    (hne : ({t : I | m ≤ t ∧ f t < f m}).Nonempty)
    (hmin : IsLocalMin (fun t : I => f t) m) :
    (m : ℝ) < (excursionRightBoundary f m : ℝ) := by
  have hle : m ≤ excursionRightBoundary f m := le_excursionRightBoundary f m
  have hbound : BddBelow {t : I | m ≤ t ∧ f t < f m} :=
    ⟨m, fun t ht => ht.1⟩
  have hclosure : excursionRightBoundary f m ∈
      closure {t : I | m ≤ t ∧ f t < f m} := by
    exact csInf_mem_closure hne hbound
  by_contra hnot
  have heq : excursionRightBoundary f m = m := le_antisymm (le_of_not_gt hnot) hle
  rw [heq] at hclosure
  change ∀ᶠ u : I in 𝓝 m, f m ≤ f u at hmin
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmin
  obtain ⟨t, ht, hdist⟩ := Metric.mem_closure_iff.mp hclosure ε hε
  have hdist' : dist t m < ε := by simpa [dist_comm] using hdist
  have hge := hball (Metric.mem_ball.mpr hdist')
  exact (not_lt_of_ge hge) ht.2

/-- For a local minimum with sublevel points on both sides, the two excursion boundaries are
strictly on either side of the minimum and lie at its height. -/
theorem excursion_boundaries_touch_level (f : C(I, ℝ)) (m : I)
    (hleft : ({t : I | t ≤ m ∧ f t < f m}).Nonempty)
    (hright : ({t : I | m ≤ t ∧ f t < f m}).Nonempty)
    (hmin : IsLocalMin (fun t : I => f t) m) :
    (excursionLeftBoundary f m : ℝ) < (m : ℝ) ∧
      (m : ℝ) < (excursionRightBoundary f m : ℝ) ∧
      f (excursionLeftBoundary f m) = f m ∧
      f (excursionRightBoundary f m) = f m := by
  refine ⟨excursionLeftBoundary_lt_of_localMin f m hleft hmin,
    m_lt_excursionRightBoundary_of_localMin f m hright hmin, ?_, ?_⟩
  · exact excursionLeftBoundary_value_eq f m hleft
      (excursionLeftBoundary_lt_of_localMin f m hleft hmin)
  · exact excursionRightBoundary_value_eq f m hright
      (m_lt_excursionRightBoundary_of_localMin f m hright hmin)

/-- If the two adjacent excursion durations agree, reflecting the left boundary across the
minimum lands at the right boundary, where the path returns to the minimum height. -/
theorem equal_split_reflects_left_boundary_to_right (f : C(I, ℝ)) (m : I)
    (hleft : ({t : I | t ≤ m ∧ f t < f m}).Nonempty)
    (hright : ({t : I | m ≤ t ∧ f t < f m}).Nonempty)
    (hmin : IsLocalMin (fun t : I => f t) m)
    (heq : (m : ℝ) - (excursionLeftBoundary f m : ℝ) =
      (excursionRightBoundary f m : ℝ) - (m : ℝ)) :
    2 * (m : ℝ) - (excursionLeftBoundary f m : ℝ) =
        (excursionRightBoundary f m : ℝ) ∧
      f (excursionRightBoundary f m) = f m := by
  have htouch := excursion_boundaries_touch_level f m hleft hright hmin
  exact ⟨by linarith, htouch.2.2.2⟩

/-- If both endpoint values lie below the local-minimum height, the below-level sets on both sides
are nonempty. -/
theorem excursion_below_sets_nonempty_of_endpoints (f : C(I, ℝ)) (m : I)
    (hleft : f 0 < f m) (hright : f 1 < f m) :
    ({t : I | t ≤ m ∧ f t < f m}).Nonempty ∧
      ({t : I | m ≤ t ∧ f t < f m}).Nonempty := by
  constructor
  · exact ⟨0, ⟨bot_le, hleft⟩⟩
  · exact ⟨1, ⟨le_top, hright⟩⟩
/-- A path has no equal split at any interior local minimum, using the adjacent below-level
boundaries from the packet statement. -/
def HasNoEqualSplit (f : C(I, ℝ)) : Prop :=
  ∀ m : I, 0 < (m : ℝ) → (m : ℝ) < 1 →
    IsLocalMin (fun t : I => f t) m →
      (m : ℝ) - (excursionLeftBoundary f m : ℝ) ≠
        (excursionRightBoundary f m : ℝ) - (m : ℝ)
/-- Every strict interior local minimum is the unique minimum on some rational interval around it.
This reduces universal claims over local minima to countably many interval minima. -/
theorem exists_rational_interval_isolating_localMin (f : C(I, ℝ))
    (hprops : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    {m : I} (hm₀ : 0 < (m : ℝ)) (hm₁ : (m : ℝ) < 1)
    (hmin : IsLocalMin (fun t : I => f t) m) :
    ∃ p q : ℚ, 0 < p ∧ (p : ℝ) < (m : ℝ) ∧ (m : ℝ) < q ∧ (q : ℝ) < 1 ∧
      ∀ t : I, (p : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ (q : ℝ) → t ≠ m → f m < f t := by
  obtain ⟨ε, hε, hstrict⟩ := hprops.1 m hm₀ hm₁ hmin
  let p₀ : ℝ := max 0 ((m : ℝ) - ε / 2)
  let q₀ : ℝ := min 1 ((m : ℝ) + ε / 2)
  have hp₀m : p₀ < (m : ℝ) := by
    dsimp [p₀]
    exact max_lt hm₀ (by linarith)
  have hmq₀ : (m : ℝ) < q₀ := by
    dsimp [q₀]
    exact lt_min hm₁ (by linarith)
  obtain ⟨p, hp₀, hpm⟩ := exists_rat_btwn hp₀m
  obtain ⟨q, hmq, hq₀⟩ := exists_rat_btwn hmq₀
  refine ⟨p, q, ?_, ?_, ?_, ?_, ?_⟩
  · have hp0 : (0 : ℝ) ≤ p₀ := le_max_left _ _
    exact_mod_cast lt_of_le_of_lt hp0 hp₀
  · exact_mod_cast hpm
  · exact_mod_cast hmq
  · have hq1 : q₀ ≤ 1 := min_le_left _ _
    exact_mod_cast lt_of_lt_of_le hq₀ hq1
  · intro t hpt htq htm
    have hpLower : (m : ℝ) - ε / 2 < (p : ℝ) := by
      have : (m : ℝ) - ε / 2 ≤ p₀ := le_max_right _ _
      exact lt_of_le_of_lt this (by exact_mod_cast hp₀)
    have hqUpper : (q : ℝ) < (m : ℝ) + ε / 2 := by
      have : q₀ ≤ (m : ℝ) + ε / 2 := min_le_right _ _
      exact lt_of_lt_of_le (by exact_mod_cast hq₀) this
    have hleft : (m : ℝ) - ε / 2 < (t : ℝ) := lt_of_lt_of_le hpLower hpt
    have hright : (t : ℝ) < (m : ℝ) + ε / 2 := lt_of_le_of_lt htq hqUpper
    have hdist : dist (t : ℝ) (m : ℝ) < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact hstrict t hdist htm
/-- Almost surely, each interior local-minimum level has below-level points on both sides. -/
theorem ae_excursion_below_sets_nonempty {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P, ∀ m : I, 0 < (m : ℝ) → (m : ℝ) < 1 →
      IsLocalMin (fun t : I => e ω t) m →
      ({t : I | t ≤ m ∧ e ω t < e ω m}).Nonempty ∧
        ({t : I | m ≤ t ∧ e ω t < e ω m}).Nonempty := by
  filter_upwards [ae_pos_interior e he_meas he, ae_excursion_endpoints_zero e he]
    with ω hpos hend
  intro m hm₀ hm₁ _hmin
  have hminpos : 0 < e ω m := hpos m hm₀ hm₁
  have hleft : e ω 0 < e ω m := by rw [hend.1]; exact hminpos
  have hright : e ω 1 < e ω m := by rw [hend.2]; exact hminpos
  exact excursion_below_sets_nonempty_of_endpoints (e ω) m hleft hright
end LISPowerLaw.Proofs.ExcursionRegularity

end
