module

public import LISPowerLaw.Proofs.Lamperti.Defs

@[expose] public section

namespace LISPowerLaw.Proofs.Lamperti

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {F : ℝ → ℝ} {H : ℝ}

/-- Before extinction, the Lamperti clock has accumulated positive mass. -/
theorem clockOf_pos_of_pos (hF : IsLampertiPath F H) {h : ℝ}
    (hh : 0 ≤ h) (hH : h < H) (hpos : 0 < h) :
    0 < clockOf F ⟨h, hh⟩ := by
  let f : ℝ → ℝ≥0∞ := fun r =>
    if F r = 0 then ⊤ else ENNReal.ofReal (1 / Real.sqrt (F r))
  have hFm : Measurable F := hF.antitone.measurable
  have hsqrt : Measurable (fun r : ℝ => Real.sqrt (F r)) :=
    hFm.sqrt
  have hinv : Measurable (fun r : ℝ => 1 / Real.sqrt (F r)) :=
    measurable_const.div hsqrt
  have hf : Measurable f := by
    dsimp [f]
    exact Measurable.ite (measurableSet_eq_fun hFm measurable_const)
      measurable_const (ENNReal.measurable_ofReal.comp hinv)
  rw [clockOf, setLIntegral_pos_iff hf]
  have hsubset : Set.Ioc (0 : ℝ) h ⊆ Function.support f ∩ Set.Ioc 0 h := by
    intro r hr
    refine ⟨?_, hr⟩
    rw [Function.mem_support]
    have hrpos : 0 < F r := hF.pos_of_lt (le_of_lt hr.1) (lt_of_le_of_lt hr.2 hH)
    have hrne : F r ≠ 0 := ne_of_gt hrpos
    simp only [f, ite_eq_right hrne]
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    exact one_div_pos.mpr (Real.sqrt_pos.2 hrpos)
  apply lt_of_lt_of_le ?_ (measure_mono hsubset)
  rw [Real.volume_Ioc]
  exact ENNReal.ofReal_pos.mpr (by linarith)

/-- The clock is finite at every time strictly before extinction. -/
theorem clockOf_ne_top_of_lt (hF : IsLampertiPath F H) {h : ℝ}
    (hh : 0 ≤ h) (hH : h < H) : clockOf F ⟨h, hh⟩ ≠ ⊤ := by
  by_cases hzero : h = 0
  · subst h
    simp [clockOf]
  have hpos : 0 < h := lt_of_le_of_ne hh (Ne.symm hzero)
  have hFpos : 0 < F h := hF.pos_of_lt hh hH
  let c : ℝ≥0 := ⟨1 / Real.sqrt (F h), le_of_lt
    (one_div_pos.mpr (Real.sqrt_pos.2 hFpos))⟩
  let f : ℝ → ℝ≥0∞ := fun r =>
    if F r = 0 then ⊤ else ENNReal.ofReal (1 / Real.sqrt (F r))
  have hbdd : ∃ y : ℝ≥0, ∀ r ∈ Set.Ioc (0 : ℝ) h, f r ≤ y := by
    refine ⟨c, ?_⟩
    intro r hr
    have hrFpos : 0 < F r :=
      hF.pos_of_lt (le_of_lt hr.1) (lt_of_le_of_lt hr.2 hH)
    have hFr : F h ≤ F r := hF.antitone hr.2
    have hsqrt : Real.sqrt (F h) ≤ Real.sqrt (F r) :=
      Real.sqrt_le_sqrt hFr
    have hratio : 1 / Real.sqrt (F r) ≤ 1 / Real.sqrt (F h) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.2 hFpos) hsqrt
    have hrne : F r ≠ 0 := ne_of_gt hrFpos
    change (if F r = 0 then ⊤ else ENNReal.ofReal (1 / Real.sqrt (F r))) ≤
      (c : ℝ≥0∞)
    rw [ite_eq_right hrne]
    calc
      ENNReal.ofReal (1 / Real.sqrt (F r)) ≤
          ENNReal.ofReal (1 / Real.sqrt (F h)) :=
        ENNReal.ofReal_le_ofReal hratio
      _ = (c : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        rfl
  have hfinite : ∫⁻ r in Set.Ioc (0 : ℝ) h, f r ∂volume < ⊤ :=
    setLIntegral_lt_top_of_le_nnreal
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      hbdd
  have hclock : clockOf F ⟨h, hh⟩ = ∫⁻ r in Set.Ioc (0 : ℝ) h, f r ∂volume := by
    rfl
  rw [hclock]
  exact ne_of_lt hfinite

/-- After extinction, the vanishing path makes the Lamperti clock infinite. -/
theorem clockOf_eq_top_of_gt (hF : IsLampertiPath F H) {h : ℝ}
    (hh : 0 ≤ h) (hH : H < h) : clockOf F ⟨h, hh⟩ = ⊤ := by
  let f : ℝ → ℝ≥0∞ := fun r =>
    if F r = 0 then ⊤ else ENNReal.ofReal (1 / Real.sqrt (F r))
  have hFm : Measurable F := hF.antitone.measurable
  have hsqrt : Measurable (fun r : ℝ => Real.sqrt (F r)) := hFm.sqrt
  have hinv : Measurable (fun r : ℝ => 1 / Real.sqrt (F r)) :=
    measurable_const.div hsqrt
  have hf : Measurable f := by
    dsimp [f]
    exact Measurable.ite (measurableSet_eq_fun hFm measurable_const)
      measurable_const (ENNReal.measurable_ofReal.comp hinv)
  have hFpos : 0 < H := hF.pos_H
  have hsubset : Set.Ioc H h ⊆ {r ∈ Set.Ioc (0 : ℝ) h | f r = ⊤} := by
    intro r hr
    have hrH : H < r := hr.1
    have hrnonneg : 0 ≤ r := le_trans hFpos.le hrH.le
    have hFrzero : F r = 0 := hF.eq_zero_of_gt hrnonneg hrH
    refine ⟨⟨lt_trans hFpos hrH, hr.2⟩, ?_⟩
    simp [f, hFrzero]
  have hmeasure : volume {r ∈ Set.Ioc (0 : ℝ) h | f r = ⊤} ≠ 0 := by
    apply ne_of_gt
    apply lt_of_lt_of_le ?_ (measure_mono hsubset)
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have htop : ∫⁻ r in Set.Ioc (0 : ℝ) h, f r ∂volume = ⊤ :=
    setLIntegral_eq_top_of_measure_eq_top_ne_zero
      (hf.aemeasurable.mono_measure (Measure.restrict_le_self))
      hmeasure
  change (∫⁻ r in Set.Ioc (0 : ℝ) h,
    if F r = 0 then ⊤ else ENNReal.ofReal (1 / Real.sqrt (F r)) ∂volume) = ⊤
  simpa only [f] using htop

/-- At time zero the clock integral is over the empty interval. -/
theorem clockOf_zero (F : ℝ → ℝ) :
    clockOf F ⟨0, le_rfl⟩ = 0 := by
  simp [clockOf]

/-- The integrated clock is monotone in its endpoint. -/
theorem clockOf_mono (F : ℝ → ℝ) {h₁ h₂ : Set.Ici (0 : ℝ)}
    (hle : (h₁ : ℝ) ≤ h₂) : clockOf F h₁ ≤ clockOf F h₂ := by
  apply lintegral_mono_set
  intro r hr
  exact ⟨hr.1, hr.2.trans hle⟩

/-- The path vanishes from its extinction time onward. -/
theorem IsLampertiPath.eq_zero_of_ge (hF : IsLampertiPath F H) {h : ℝ}
    (hh : 0 ≤ h) (hH : H ≤ h) : F h = 0 := by
  have hn : ¬ 0 < F h := by
    intro hp
    exact (not_lt_of_ge hH) ((hF.pos_iff h hh).1 hp)
  exact le_antisymm (not_lt.mp hn) (hF.nonneg h)

/-- Splitting the clock integral at an intermediate endpoint. -/
theorem clockOf_add (F : ℝ → ℝ) {a b : Set.Ici (0 : ℝ)}
    (hab : (a : ℝ) ≤ b) :
    clockOf F b =
      clockOf F a + ∫⁻ r in Set.Ioc (a : ℝ) (b : ℝ),
        if F r = 0 then ⊤ else ENNReal.ofReal (1 / Real.sqrt (F r)) := by
  rw [clockOf, clockOf]
  have hsets : Set.Ioc (0 : ℝ) (b : ℝ) =
      Set.Ioc (0 : ℝ) (a : ℝ) ∪ Set.Ioc (a : ℝ) (b : ℝ) := by
    ext r
    simp only [Set.mem_Ioc, Set.mem_union]
    constructor
    · rintro ⟨hr0, hrb⟩
      by_cases hra : r ≤ a
      · exact Or.inl ⟨hr0, hra⟩
      · exact Or.inr ⟨lt_of_not_ge hra, hrb⟩
    · rintro (⟨hr0, hra⟩ | ⟨hra, hrb⟩)
      · exact ⟨hr0, le_trans hra hab⟩
      · exact ⟨lt_of_le_of_lt (show (0:ℝ) ≤ a from a.property) hra, hrb⟩
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (a : ℝ)) (Set.Ioc (a : ℝ) (b : ℝ)) := by
    refine Set.disjoint_left.mpr ?_
    intro r hr₁ hr₂
    exact (not_lt_of_ge hr₁.2) hr₂.1
  rw [hsets, lintegral_union measurableSet_Ioc hdisj]

/-- Strict increase of the clock follows from positive density on every interval
contained in the alive part of the path. -/
theorem clockOf_strict_of_lt (hF : IsLampertiPath F H) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b < H) :
    clockOf F ⟨a, ha⟩ < clockOf F ⟨b, le_trans ha hab.le⟩ := by
  let f : ℝ → ℝ≥0∞ := fun r =>
    if F r = 0 then ⊤ else ENNReal.ofReal (1 / Real.sqrt (F r))
  have hFm : Measurable F := hF.antitone.measurable
  have hf : Measurable f := by
    have hsqrt : Measurable (fun r : ℝ => Real.sqrt (F r)) := hFm.sqrt
    have hinv : Measurable (fun r : ℝ => 1 / Real.sqrt (F r)) :=
      measurable_const.div hsqrt
    dsimp [f]
    exact Measurable.ite (measurableSet_eq_fun hFm measurable_const)
      measurable_const (ENNReal.measurable_ofReal.comp hinv)
  have hpos : 0 < ∫⁻ r in Set.Ioc a b, f r ∂volume := by
    rw [setLIntegral_pos_iff hf]
    have hsubset : Set.Ioc a b ⊆ Function.support f ∩ Set.Ioc a b := by
      intro r hr
      refine ⟨?_, hr⟩
      rw [Function.mem_support]
      have hrF : 0 < F r :=
        hF.pos_of_lt (le_trans ha hr.1.le) (lt_of_le_of_lt hr.2 hb)
      have hrne : F r ≠ 0 := ne_of_gt hrF
      change f r ≠ 0
      simp only [f, ite_eq_right hrne]
      apply ne_of_gt
      apply ENNReal.ofReal_pos.mpr
      exact one_div_pos.mpr (Real.sqrt_pos.2 hrF)
    apply lt_of_lt_of_le ?_ (measure_mono hsubset)
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hsplit := clockOf_add F (a := ⟨a, ha⟩) (b := ⟨b, le_trans ha hab.le⟩) hab.le
  rw [hsplit]
  have hfinite : clockOf F ⟨a, ha⟩ ≠ ⊤ :=
    clockOf_ne_top_of_lt hF ha (lt_trans hab hb)
  exact ENNReal.lt_add_right hfinite hpos.ne' 

/-- The real-valued clock is strictly increasing on the alive interval. -/
theorem clockOf_toReal_strictMonoOn (hF : IsLampertiPath F H) :
    StrictMonoOn
      (fun h : ℝ => (clockOf F ⟨max h 0, le_max_right h 0⟩).toReal)
      (Set.Ico 0 H) := by
  intro a ha b hb hab
  simp only [Set.mem_Ico] at ha hb
  change (clockOf F ⟨max a 0, le_max_right a 0⟩).toReal <
    (clockOf F ⟨max b 0, le_max_right b 0⟩).toReal
  simp only [max_eq_left ha.1, max_eq_left hb.1]
  have hlt := clockOf_strict_of_lt hF ha.1 hab hb.2
  have hfa : clockOf F ⟨a, ha.1⟩ ≠ ⊤ :=
    clockOf_ne_top_of_lt hF ha.1 ha.2
  have hfb : clockOf F ⟨b, hb.1⟩ ≠ ⊤ :=
    clockOf_ne_top_of_lt hF hb.1 hb.2
  exact (ENNReal.toReal_lt_toReal hfa hfb).2 hlt

/-- On a compact interval before extinction, the clock density has a uniform
upper bound determined by the endpoint value of the path. -/
theorem clockOf_interval_lintegral_le (hF : IsLampertiPath F H)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c < H) :
    ∫⁻ r in Set.Ioc a b,
        (if F r = 0 then ⊤ else ENNReal.ofReal (1 / Real.sqrt (F r))) ∂volume
      ≤ ENNReal.ofReal (1 / Real.sqrt (F c)) * ENNReal.ofReal (b - a) := by
  let f : ℝ → ℝ≥0∞ := fun r =>
    if F r = 0 then ⊤ else ENNReal.ofReal (1 / Real.sqrt (F r))
  have hcpos : 0 < F c := hF.pos_of_lt (le_trans ha (le_trans hab hbc)) hc
  have hbound : ∀ r ∈ Set.Ioc a b,
      f r ≤ ENNReal.ofReal (1 / Real.sqrt (F c)) := by
    intro r hr
    have hrpos : 0 < F r :=
      hF.pos_of_lt (le_trans ha hr.1.le) (lt_of_le_of_lt (hr.2.trans hbc) hc)
    have hFr : F c ≤ F r := hF.antitone (hr.2.trans hbc)
    have hsqrt : Real.sqrt (F c) ≤ Real.sqrt (F r) := Real.sqrt_le_sqrt hFr
    have hratio : 1 / Real.sqrt (F r) ≤ 1 / Real.sqrt (F c) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr hcpos) hsqrt
    have hrne : F r ≠ 0 := ne_of_gt hrpos
    change (if F r = 0 then ⊤ else ENNReal.ofReal (1 / Real.sqrt (F r))) ≤ _
    rw [ite_eq_right hrne]
    exact ENNReal.ofReal_le_ofReal hratio
  calc
    ∫⁻ r in Set.Ioc a b, f r ∂volume
        ≤ ∫⁻ _ in Set.Ioc a b, ENNReal.ofReal (1 / Real.sqrt (F c)) ∂volume :=
      setLIntegral_mono measurable_const hbound
    _ = ENNReal.ofReal (1 / Real.sqrt (F c)) * ENNReal.ofReal (b - a) := by
      rw [setLIntegral_const, Real.volume_Ioc]

/-- A local real-valued Lipschitz estimate for the clock. -/
theorem clockOf_toReal_diff_le (hF : IsLampertiPath F H)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c < H) :
    (clockOf F ⟨b, le_trans ha hab⟩).toReal -
      (clockOf F ⟨a, ha⟩).toReal ≤
        (1 / Real.sqrt (F c)) * (b - a) := by
  let intVal : ℝ≥0∞ := ∫⁻ r in Set.Ioc a b,
    (if F r = 0 then ⊤ else ENNReal.ofReal (1 / Real.sqrt (F r))) ∂volume
  have hsplit := clockOf_add F (a := ⟨a, ha⟩)
    (b := ⟨b, le_trans ha hab⟩) hab
  have hsplit' : clockOf F ⟨b, le_trans ha hab⟩ =
      clockOf F ⟨a, ha⟩ + intVal := by
    simpa [intVal] using hsplit
  have hfb : clockOf F ⟨b, le_trans ha hab⟩ ≠ ⊤ :=
    clockOf_ne_top_of_lt hF (le_trans ha hab) (lt_of_le_of_lt hbc hc)
  have hfa : clockOf F ⟨a, ha⟩ ≠ ⊤ :=
    clockOf_ne_top_of_lt hF ha (lt_of_le_of_lt (le_trans hab hbc) hc)
  have hsum : (clockOf F ⟨a, ha⟩ + intVal) ≠ ⊤ := by
    rw [← hsplit']
    exact hfb
  have hI : intVal ≠ ⊤ := (ENNReal.add_ne_top.mp hsum).2
  have hbound := clockOf_interval_lintegral_le hF ha hab hbc hc
  have hboundne :
      ENNReal.ofReal (1 / Real.sqrt (F c)) * ENNReal.ofReal (b - a) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hboundReal := ENNReal.toReal_mono hboundne hbound
  have hrealBound :
      intVal.toReal ≤ (1 / Real.sqrt (F c)) * (b - a) := by
    have hconverted := hboundReal
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hconverted
    simpa only [intVal] using hconverted
  have hsumReal := congrArg ENNReal.toReal hsplit'
  rw [ENNReal.toReal_add hfa hI] at hsumReal
  rw [hsumReal]
  linarith

/-- The real clock is Lipschitz on every compact interval strictly before
extinction. -/
theorem clockOf_toReal_lipschitzOn (hF : IsLampertiPath F H) {c : ℝ}
    (hcH : c < H) :
    ∀ x y : Set.Icc (0 : ℝ) c,
      |(clockOf F ⟨(x : ℝ), x.property.1⟩).toReal -
        (clockOf F ⟨(y : ℝ), y.property.1⟩).toReal|
        ≤ (1 / Real.sqrt (F c)) * |(x : ℝ) - y| := by
  intro x y
  have hx' : 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ c := x.property
  have hy' : 0 ≤ (y : ℝ) ∧ (y : ℝ) ≤ c := y.property
  let gx := (clockOf F ⟨(x : ℝ), hx'.1⟩).toReal
  let gy := (clockOf F ⟨(y : ℝ), hy'.1⟩).toReal
  have hmono (hab : x ≤ y) : gx ≤ gy := by
    dsimp [gx, gy]
    apply ENNReal.toReal_mono
      (clockOf_ne_top_of_lt hF hy'.1 (lt_of_le_of_lt hy'.2 hcH))
    exact clockOf_mono F hab
  rcases le_total (x : ℝ) y with hxy | hyx
  · have hdiff := clockOf_toReal_diff_le hF hx'.1 hxy hy'.2 hcH
    have hmono' := hmono (by exact_mod_cast hxy)
    dsimp [gx, gy] at hdiff hmono' ⊢
    rw [abs_of_nonpos (sub_nonpos.mpr hmono'),
      abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith [hdiff]
  · have hdiff := clockOf_toReal_diff_le hF hy'.1 hyx hx'.2 hcH
    have hmono' : gy ≤ gx := by
      dsimp [gx, gy]
      apply ENNReal.toReal_mono
        (clockOf_ne_top_of_lt hF hx'.1 (lt_of_le_of_lt hx'.2 hcH))
      exact clockOf_mono F hyx
    dsimp [gx, gy] at hdiff hmono' ⊢
    rw [abs_of_nonneg (sub_nonneg.mpr hmono'),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    linarith [hdiff]

/-- Continuity of the real clock on a compact alive interval. -/
theorem clockOf_continuousOn_Icc (hF : IsLampertiPath F H) {c : ℝ}
    (hc0 : 0 ≤ c) (hcH : c < H) :
    ContinuousOn
      (fun h : ℝ => (clockOf F ⟨max h 0, le_max_right h 0⟩).toReal)
      (Set.Icc 0 c) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let C : ℝ≥0 := ⟨1 / Real.sqrt (F c),
    le_of_lt (one_div_pos.mpr (Real.sqrt_pos.2 (hF.pos_of_lt hc0 hcH)))⟩
  have hlip : LipschitzWith C
      (fun x : Set.Icc (0 : ℝ) c => (clockOf F ⟨(x : ℝ), x.property.1⟩).toReal) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, Subtype.dist_eq]
    change |(clockOf F ⟨(x : ℝ), x.property.1⟩).toReal -
        (clockOf F ⟨(y : ℝ), y.property.1⟩).toReal|
      ≤ (1 / Real.sqrt (F c)) * |(x : ℝ) - y|
    exact clockOf_toReal_lipschitzOn hF hcH x y
  have hcont := hlip.continuous
  convert hcont using 1
  funext x
  simp [max_eq_left x.property.1]

/-- The real-valued clock is continuous on the full half-open alive interval. -/
theorem clockOf_continuousOn_Ico (hF : IsLampertiPath F H) :
    ContinuousOn
      (fun h : ℝ => (clockOf F ⟨max h 0, le_max_right h 0⟩).toReal)
      (Set.Ico 0 H) := by
  intro u hu
  have hu' : 0 ≤ u ∧ u < H := Set.mem_Ico.mp hu
  let c : ℝ := (u + H) / 2
  have hc0 : 0 ≤ c := by dsimp [c]; linarith [hF.pos_H]
  have huc : u < c := by dsimp [c]; linarith
  have hcH : c < H := by dsimp [c]; linarith
  have hcont := clockOf_continuousOn_Icc hF hc0 hcH
  have hlocal : ContinuousWithinAt
      (fun h : ℝ => (clockOf F ⟨max h 0, le_max_right h 0⟩).toReal)
      (Set.Icc 0 c) u :=
    hcont u ⟨hu'.1, le_of_lt huc⟩
  apply hlocal.mono_of_mem_nhdsWithin
  have hmem : Set.Ico 0 H ∩ Set.Iio c ∈ 𝓝[Set.Ico 0 H] u :=
    inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (IsOpen.mem_nhds isOpen_Iio huc))
  apply Filter.mem_of_superset hmem
  intro x hx
  exact ⟨hx.1.1, le_of_lt hx.2⟩

end LISPowerLaw.Proofs.Lamperti

end
