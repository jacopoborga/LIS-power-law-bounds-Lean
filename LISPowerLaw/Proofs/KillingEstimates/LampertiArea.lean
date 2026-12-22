module

public import Mathlib
public import LISPowerLaw.Proofs.GateStatements.INT

/-! Elementary range estimates for the Lamperti area and its inverse clock. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open LISPowerLaw
open scoped unitInterval NNReal ENNReal

namespace LISPowerLaw.Proofs.KillingEstimates

/-- Any height below the accumulated Lamperti area up to `u` has inverse time at most `u`. -/
theorem lampertiTimeChange_le_of_area_gt
    (ξ : ℝ≥0 → ℝ) (h : Set.Ici (0 : ℝ)) (u : ℝ≥0)
    (hu : 0 < u)
    (harea : ENNReal.ofReal (h : ℝ) <
      ∫⁻ r in Set.Ioc (0 : ℝ) u,
        ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2))) :
    lampertiTimeChange ξ h ≤ (u : ℝ≥0∞) := by
  unfold lampertiTimeChange
  exact iInf₂_le u ⟨hu, harea⟩

/-- Increasing the target height cannot decrease the inverse Lamperti time. -/
theorem lampertiTimeChange_mono_height (ξ : ℝ≥0 → ℝ)
    {h₁ h₂ : Set.Ici (0 : ℝ)} (hh : h₁ ≤ h₂) :
    lampertiTimeChange ξ h₁ ≤ lampertiTimeChange ξ h₂ := by
  unfold lampertiTimeChange
  apply le_iInf
  intro u
  apply le_iInf
  intro hu
  apply iInf₂_le u
  refine ⟨hu.1, ?_⟩
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hh) hu.2

/-- If the inverse time at a height is infinite, the Lamperti area never exceeds that height. -/
theorem lampertiArea_le_height_of_timeChange_eq_top
    (ξ : ℝ≥0 → ℝ) (h : Set.Ici (0 : ℝ))
    (hτ : lampertiTimeChange ξ h = ⊤) :
    ∀ u : ℝ≥0,
      (∫⁻ r in Set.Ioc (0 : ℝ) u,
        ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2))) ≤ ENNReal.ofReal (h : ℝ) := by
  intro u
  by_contra hnot
  have hcross : ENNReal.ofReal (h : ℝ) <
      ∫⁻ r in Set.Ioc (0 : ℝ) u,
        ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2)) := lt_of_not_ge hnot
  have hu : 0 < u := by
    by_contra hzero
    have hu0 : u = 0 := le_antisymm (not_lt.mp hzero) (by positivity)
    subst u
    simp at hcross
  have hle := lampertiTimeChange_le_of_area_gt ξ h u hu hcross
  rw [hτ] at hle
  simp at hle

/-- If the accumulated area stays below a height through `u`, its inverse time is at least `u`. -/
theorem le_lampertiTimeChange_of_area_le
    (ξ : ℝ≥0 → ℝ) (h : Set.Ici (0 : ℝ)) (u : ℝ≥0)
    (harea : ∀ v : ℝ≥0, v ≤ u →
      ∫⁻ r in Set.Ioc (0 : ℝ) v,
        ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2)) ≤ ENNReal.ofReal (h : ℝ)) :
    (u : ℝ≥0∞) ≤ lampertiTimeChange ξ h := by
  unfold lampertiTimeChange
  apply le_iInf
  intro v
  apply le_iInf
  intro hv
  by_cases huv : u ≤ v
  · exact_mod_cast huv
  · have hvu : v ≤ u := le_of_not_ge huv
    exact False.elim (not_lt_of_ge (harea v hvu) hv.2)

/-- Accumulated Lamperti area is monotone in its time endpoint. -/
theorem lampertiArea_mono (ξ : ℝ≥0 → ℝ) {v u : ℝ≥0} (hvu : v ≤ u) :
    (∫⁻ r in Set.Ioc (0 : ℝ) v,
      ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2))) ≤
    ∫⁻ r in Set.Ioc (0 : ℝ) u,
      ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2)) := by
  apply lintegral_mono_set
  intro r hr
  exact ⟨hr.1, le_trans hr.2 (by exact_mod_cast hvu)⟩

/-- The inverse Lamperti time is no earlier than `u` once its height reaches the area at `u`. -/
theorem le_lampertiTimeChange_of_area_at_le
    (ξ : ℝ≥0 → ℝ) (h : Set.Ici (0 : ℝ)) (u : ℝ≥0)
    (harea : ∫⁻ r in Set.Ioc (0 : ℝ) u,
      ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2)) ≤ ENNReal.ofReal (h : ℝ)) :
    (u : ℝ≥0∞) ≤ lampertiTimeChange ξ h := by
  apply le_lampertiTimeChange_of_area_le ξ h u
  intro v hv
  exact (lampertiArea_mono ξ hv).trans harea

/-- Area values bracket the inverse time between the corresponding time endpoints. -/
theorem lampertiTimeChange_bracket_of_area
    (ξ : ℝ≥0 → ℝ) (h : Set.Ici (0 : ℝ)) (v w : ℝ≥0) (hw : 0 < w)
    (hleft : ∫⁻ r in Set.Ioc (0 : ℝ) v,
      ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2)) ≤ ENNReal.ofReal (h : ℝ))
    (hright : ENNReal.ofReal (h : ℝ) <
      ∫⁻ r in Set.Ioc (0 : ℝ) w,
        ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2))) :
    (v : ℝ≥0∞) ≤ lampertiTimeChange ξ h ∧
      lampertiTimeChange ξ h ≤ (w : ℝ≥0∞) := by
  exact ⟨le_lampertiTimeChange_of_area_at_le ξ h v hleft,
    lampertiTimeChange_le_of_area_gt ξ h w hw hright⟩

/-- A nonnegative monotone Lamperti path has strictly positive accumulated area at positive times. -/
theorem lampertiArea_pos_of_monotone
    (ξ : ℝ≥0 → ℝ) (u : ℝ≥0) (hu : 0 < u)
    (hξmono : Monotone ξ) (hξnonneg : ∀ t, 0 ≤ ξ t) :
    0 < ∫⁻ r in Set.Ioc (0 : ℝ) u,
      ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2)) := by
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(ξ u) / 2))
  have hc : 0 < c := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hpoint : ∀ r ∈ Set.Ioc (0 : ℝ) (u : ℝ),
      c ≤ ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2)) := by
    intro r hr
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hru : r.toNNReal ≤ u := by
      rw [Real.toNNReal_of_nonneg hr.1.le]
      exact_mod_cast hr.2
    have hξru := hξmono hru
    have hξr := hξnonneg (r.toNNReal)
    linarith
  have hmono : ∫⁻ r in Set.Ioc (0 : ℝ) (u : ℝ), c ≤
      ∫⁻ r in Set.Ioc (0 : ℝ) (u : ℝ),
        ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2)) :=
    setLIntegral_mono' measurableSet_Ioc hpoint
  have hconst : ∫⁻ r in Set.Ioc (0 : ℝ) (u : ℝ), c = c * ENNReal.ofReal (u : ℝ) := by
    rw [setLIntegral_const, Real.volume_Ioc]
    simp
  rw [hconst] at hmono
  calc
    0 < c * ENNReal.ofReal (u : ℝ) := by
      apply ENNReal.mul_pos
      · exact hc.ne'
      · exact (ENNReal.ofReal_pos.mpr (by exact_mod_cast hu)).ne'
    _ ≤ ∫⁻ r in Set.Ioc (0 : ℝ) u,
        ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2)) := by
      exact hmono

/-- Accumulated Lamperti area grows strictly when the path is monotone and nonnegative. -/
theorem lampertiArea_strictMono
    (ξ : ℝ≥0 → ℝ) (hξmono : Monotone ξ) (hξnonneg : ∀ t, 0 ≤ ξ t)
    {v u : ℝ≥0} (hvu : v < u) :
    (∫⁻ r in Set.Ioc (0 : ℝ) v,
      ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2))) <
    ∫⁻ r in Set.Ioc (0 : ℝ) u,
      ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2)) := by
  let q : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2))
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(ξ u) / 2))
  have hc : 0 < c := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hdiff : 0 < (u : ℝ) - (v : ℝ) := by
    have hvu' : (v : ℝ) < (u : ℝ) := by exact_mod_cast hvu
    linarith
  have hpoint : ∀ r ∈ Set.Ioc (v : ℝ) (u : ℝ), c ≤ q r := by
    intro r hr
    dsimp [q, c]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hru : r.toNNReal ≤ u := by
      have hr0 : 0 ≤ r := le_trans (by positivity : (0 : ℝ) ≤ (v : ℝ)) hr.1.le
      rw [Real.toNNReal_of_nonneg hr0]
      exact_mod_cast hr.2
    have hξr := hξmono hru
    linarith
  have hconst : ∫⁻ r in Set.Ioc (v : ℝ) (u : ℝ), c =
      c * ENNReal.ofReal ((u : ℝ) - (v : ℝ)) := by
    rw [setLIntegral_const, Real.volume_Ioc]
  have hsegment : ∫⁻ r in Set.Ioc (v : ℝ) (u : ℝ), q r > 0 := by
    have hmono := setLIntegral_mono' (μ := volume) measurableSet_Ioc hpoint
    rw [hconst] at hmono
    have hconstpos : 0 < c * ENNReal.ofReal ((u : ℝ) - (v : ℝ)) := by positivity
    exact lt_of_lt_of_le hconstpos hmono
  have hpointone : ∀ r ∈ Set.Ioc (0 : ℝ) (v : ℝ), q r ≤ 1 := by
    intro r hr
    dsimp [q]
    apply ENNReal.ofReal_le_one.mpr
    apply Real.exp_le_one_iff.mpr
    have hξr := hξnonneg (r.toNNReal)
    linarith
  have harea_le : (∫⁻ r in Set.Ioc (0 : ℝ) (v : ℝ), q r) ≤ ENNReal.ofReal (v : ℝ) := by
    calc
      _ ≤ ∫⁻ r in Set.Ioc (0 : ℝ) (v : ℝ), (1 : ℝ≥0∞) :=
        setLIntegral_mono' (μ := volume) measurableSet_Ioc hpointone
      _ = ENNReal.ofReal (v : ℝ) := by
        rw [setLIntegral_const, Real.volume_Ioc]
        simp
  have harea_finite : (∫⁻ r in Set.Ioc (0 : ℝ) (v : ℝ), q r) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt harea_le ENNReal.ofReal_lt_top)
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (v : ℝ)) (Set.Ioc (v : ℝ) (u : ℝ)) := by
    rw [Set.disjoint_left]
    intro r hr₁ hr₂
    exact (not_lt_of_ge hr₁.2) hr₂.1
  have hunion : Set.Ioc (0 : ℝ) (u : ℝ) =
      Set.Ioc (0 : ℝ) (v : ℝ) ∪ Set.Ioc (v : ℝ) (u : ℝ) := by
    ext r
    simp only [Set.mem_Ioc, Set.mem_union]
    constructor
    · rintro ⟨hr0, hru⟩
      by_cases hrv : r ≤ (v : ℝ)
      · exact Or.inl ⟨hr0, hrv⟩
      · exact Or.inr ⟨lt_of_not_ge hrv, hru⟩
    · rintro (⟨hr0, hrv⟩ | ⟨hrv, hru⟩)
      · exact ⟨hr0, le_trans hrv (by exact_mod_cast hvu.le)⟩
      · exact ⟨lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ (v : ℝ)) hrv, hru⟩
  have hsplit := lintegral_union (μ := volume) measurableSet_Ioc hdisj (f := q)
  rw [← hunion] at hsplit
  change (∫⁻ r in Set.Ioc (0 : ℝ) (v : ℝ), q r) <
    ∫⁻ r in Set.Ioc (0 : ℝ) (u : ℝ), q r
  rw [hsplit]
  exact ENNReal.lt_add_right harea_finite hsegment.ne'

/-- For a nonnegative path, Lamperti area through time `u` is at most `u`. -/
theorem lampertiArea_le_time
    (ξ : ℝ≥0 → ℝ) (u : ℝ≥0) (hξnonneg : ∀ t, 0 ≤ ξ t) :
    (∫⁻ r in Set.Ioc (0 : ℝ) u,
      ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2))) ≤ ENNReal.ofReal (u : ℝ) := by
  have hpoint : ∀ r ∈ Set.Ioc (0 : ℝ) (u : ℝ),
      ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2)) ≤ 1 := by
    intro r hr
    apply ENNReal.ofReal_le_one.mpr
    apply Real.exp_le_one_iff.mpr
    have hξr := hξnonneg (r.toNNReal)
    linarith
  calc
    _ ≤ ∫⁻ r in Set.Ioc (0 : ℝ) (u : ℝ), (1 : ℝ≥0∞) :=
      setLIntegral_mono' (μ := volume) measurableSet_Ioc hpoint
    _ = ENNReal.ofReal (u : ℝ) := by
      rw [setLIntegral_const, Real.volume_Ioc]
      simp

/-- Every open interval of positive Lamperti times contains an inverse height. -/
theorem exists_lamperti_height_between_times
    (ξ : ℝ≥0 → ℝ) {v u : ℝ≥0} (hv : 0 < v) (hvu : v < u)
    (hξmono : Monotone ξ) (hξnonneg : ∀ t, 0 ≤ ξ t) :
    ∃ h : Set.Ioi (0 : ℝ),
      (∫⁻ r in Set.Ioc (0 : ℝ) v,
        ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2))) < ENNReal.ofReal (h : ℝ) ∧
      ENNReal.ofReal (h : ℝ) <
        ∫⁻ r in Set.Ioc (0 : ℝ) u,
          ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2)) ∧
      (v : ℝ≥0∞) ≤ lampertiTimeChange ξ ⟨h, le_of_lt h.2⟩ ∧
      lampertiTimeChange ξ ⟨h, le_of_lt h.2⟩ ≤ (u : ℝ≥0∞) := by
  let Av : ℝ≥0∞ := ∫⁻ r in Set.Ioc (0 : ℝ) v,
    ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2))
  let Au : ℝ≥0∞ := ∫⁻ r in Set.Ioc (0 : ℝ) u,
    ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2))
  have hAvpos : 0 < Av := by
    dsimp [Av]
    exact lampertiArea_pos_of_monotone ξ v hv hξmono hξnonneg
  have hAvtop : Av ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
    (lampertiArea_le_time ξ v hξnonneg) ENNReal.ofReal_lt_top)
  have hAutop : Au ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
    (lampertiArea_le_time ξ u hξnonneg) ENNReal.ofReal_lt_top)
  have hAvAu : Av < Au := by
    dsimp [Av, Au]
    exact lampertiArea_strictMono ξ hξmono hξnonneg hvu
  have hrealAv : 0 < Av.toReal := ENNReal.toReal_pos hAvpos.ne' hAvtop
  have hrealLt : Av.toReal < Au.toReal :=
    (ENNReal.toReal_lt_toReal hAvtop hAutop).2 hAvAu
  have hAupos : 0 < Au := lt_trans hAvpos hAvAu
  have hrealAu : 0 < Au.toReal := ENNReal.toReal_pos hAupos.ne' hAutop
  let h : ℝ := (Av.toReal + Au.toReal) / 2
  have hmid : Av.toReal < h ∧ h < Au.toReal := by
    dsimp [h]
    constructor <;> linarith
  have hpos : 0 < h := lt_trans hrealAv hmid.1
  have hAvEq : ENNReal.ofReal Av.toReal = Av := ENNReal.ofReal_toReal hAvtop
  have hAuEq : ENNReal.ofReal Au.toReal = Au := ENNReal.ofReal_toReal hAutop
  have hleft : Av < ENNReal.ofReal h := by
    rw [← hAvEq]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 hmid.1
  have hright : ENNReal.ofReal h < Au := by
    rw [← hAuEq]
    exact (ENNReal.ofReal_lt_ofReal_iff hrealAu).2 hmid.2
  have hleft' : (∫⁻ r in Set.Ioc (0 : ℝ) v,
      ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2))) < ENNReal.ofReal h := by
    simpa [Av] using hleft
  have hright' : ENNReal.ofReal h <
      ∫⁻ r in Set.Ioc (0 : ℝ) u,
        ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2)) := by
    simpa [Au] using hright
  have hu : 0 < u := lt_trans hv hvu
  have hbracket := lampertiTimeChange_bracket_of_area ξ ⟨h, le_of_lt hpos⟩ v u
    hu hleft'.le hright'
  exact ⟨⟨h, hpos⟩, hleft, hright, hbracket.1, hbracket.2⟩

/-- A crossing before a later Lamperti time can be witnessed at a positive physical height.
An upper bound on the area by the endpoint keeps this height inside the path's domain. -/
theorem exists_physical_height_for_lamperti_crossing
    (ξ : ℝ≥0 → ℝ) (x H : ℝ) {v u : ℝ≥0} (hv : 0 < v) (hvu : v < u)
    (hcross : x < ξ v) (hξmono : Monotone ξ) (hξnonneg : ∀ t, 0 ≤ ξ t)
    (hareaH : (∫⁻ r in Set.Ioc (0 : ℝ) u,
      ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2))) ≤ ENNReal.ofReal H)
    (_hH : 0 ≤ H) :
    ∃ h : Set.Ioi (0 : ℝ), h < H ∧
      lampertiTimeChange ξ ⟨h, le_of_lt h.2⟩ ≤ (u : ℝ≥0∞) ∧
      x < ξ (lampertiTimeChange ξ ⟨h, le_of_lt h.2⟩).toNNReal := by
  obtain ⟨h, hleft, hright, hclockLower, hclockUpper⟩ :=
    exists_lamperti_height_between_times ξ hv hvu hξmono hξnonneg
  have hhH : h < H := by
    by_contra hnot
    have hHh : H ≤ h := le_of_not_gt hnot
    have harea : (∫⁻ r in Set.Ioc (0 : ℝ) u,
        ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2))) ≤ ENNReal.ofReal h :=
      le_trans hareaH (ENNReal.ofReal_le_ofReal hHh)
    exact (not_lt_of_ge harea) hright
  have hclockFin : lampertiTimeChange ξ ⟨h, le_of_lt h.2⟩ ≠ ⊤ := by
    exact ne_of_lt (lt_of_le_of_lt hclockUpper ENNReal.coe_lt_top)
  have hvclock : v ≤ (lampertiTimeChange ξ ⟨h, le_of_lt h.2⟩).toNNReal := by
    have hle : (v : ℝ≥0∞) ≤
        ((lampertiTimeChange ξ ⟨h, le_of_lt h.2⟩).toNNReal : ℝ≥0∞) := by
      rw [ENNReal.coe_toNNReal hclockFin]
      exact hclockLower
    exact_mod_cast hle
  exact ⟨h, hhH, hclockUpper,
    lt_of_lt_of_le hcross (hξmono hvclock)⟩

/-- The Lamperti inverse time of a positive height is positive when the path is nonnegative. -/
theorem lampertiTimeChange_pos_of_nonneg
    (ξ : ℝ≥0 → ℝ) (h : Set.Ici (0 : ℝ)) (hh : 0 < (h : ℝ))
    (hξ : ∀ u, 0 ≤ ξ u) : 0 < lampertiTimeChange ξ h := by
  have hlower : ENNReal.ofReal (h : ℝ) ≤ lampertiTimeChange ξ h := by
    unfold lampertiTimeChange
    apply le_iInf
    intro u
    apply le_iInf
    intro hu
    have hbound :
        (∫⁻ r in Set.Ioc (0 : ℝ) u,
          ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2))) ≤ ENNReal.ofReal (u : ℝ) := by
      calc
        _ ≤ ∫⁻ r in Set.Ioc (0 : ℝ) u, (1 : ℝ≥0∞) := by
          apply setLIntegral_mono measurable_const
          intro r hr
          apply ENNReal.ofReal_le_one.mpr
          apply Real.exp_le_one_iff.mpr
          nlinarith [hξ r.toNNReal]
        _ = ENNReal.ofReal (u : ℝ) := by
          rw [setLIntegral_const, Real.volume_Ioc]
          simp
    have hlt : ENNReal.ofReal (h : ℝ) < ENNReal.ofReal (u : ℝ) :=
      lt_of_lt_of_le hu.2 hbound
    have hreal : (h : ℝ) < (u : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hu.1)).mp hlt
    exact_mod_cast hreal.le
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hh) hlower

/-- The inverse Lamperti time of the accumulated area at time `u` is `u`. -/
theorem lampertiTimeChange_area_toReal_eq
    (ξ : ℝ≥0 → ℝ) (u : ℝ≥0)
    (hξmono : Monotone ξ) (hξnonneg : ∀ t, 0 ≤ ξ t) :
    lampertiTimeChange ξ
      ⟨(∫⁻ r in Set.Ioc (0 : ℝ) u,
        ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2))).toReal,
        ENNReal.toReal_nonneg⟩ = (u : ℝ≥0∞) := by
  let area : ℝ≥0∞ := ∫⁻ r in Set.Ioc (0 : ℝ) u,
    ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2))
  have hareaTop : area ≠ ⊤ := by
    dsimp [area]
    exact ne_of_lt (lt_of_le_of_lt (lampertiArea_le_time ξ u hξnonneg)
      ENNReal.ofReal_lt_top)
  have hareaEq : ENNReal.ofReal area.toReal = area := ENNReal.ofReal_toReal hareaTop
  have hlow : (u : ℝ≥0∞) ≤ lampertiTimeChange ξ ⟨area.toReal, ENNReal.toReal_nonneg⟩ := by
    apply le_lampertiTimeChange_of_area_at_le ξ ⟨area.toReal, ENNReal.toReal_nonneg⟩ u
    simp [area, hareaEq]
  have hhigh : lampertiTimeChange ξ ⟨area.toReal, ENNReal.toReal_nonneg⟩ ≤ (u : ℝ≥0∞) := by
    by_contra hnot
    have huGreater : (u : ℝ≥0∞) < lampertiTimeChange ξ ⟨area.toReal, ENNReal.toReal_nonneg⟩ :=
      lt_of_not_ge hnot
    by_cases htop : lampertiTimeChange ξ ⟨area.toReal, ENNReal.toReal_nonneg⟩ = ⊤
    · let v : ℝ≥0 := u + 1
      have huv : u < v := by dsimp [v]; linarith
      have hvpos : 0 < v := lt_of_le_of_lt (show (0 : ℝ≥0) ≤ u from bot_le) huv
      have hcross : ENNReal.ofReal area.toReal <
          ∫⁻ r in Set.Ioc (0 : ℝ) v,
            ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2)) := by
        rw [hareaEq]
        exact lampertiArea_strictMono ξ hξmono hξnonneg huv
      have hle := lampertiTimeChange_le_of_area_gt ξ
        ⟨area.toReal, ENNReal.toReal_nonneg⟩ v hvpos hcross
      rw [htop] at hle
      exact (not_le_of_gt ENNReal.coe_lt_top) hle
    · have huGreater' : u <
        (lampertiTimeChange ξ ⟨area.toReal, ENNReal.toReal_nonneg⟩).toNNReal := by
          have hcoe := ENNReal.coe_toNNReal htop
          exact ENNReal.coe_lt_coe.mp (by rw [hcoe]; exact huGreater)
      obtain ⟨q, _hq0, huv, hvGreater⟩ :=
        NNReal.lt_iff_exists_rat_btwn u
          (lampertiTimeChange ξ ⟨area.toReal, ENNReal.toReal_nonneg⟩).toNNReal |>.mp huGreater'
      let v : ℝ≥0 := Real.toNNReal q
      have hvpos : 0 < v := lt_of_le_of_lt (show (0 : ℝ≥0) ≤ u from bot_le) huv
      have hcross : ENNReal.ofReal area.toReal <
          ∫⁻ r in Set.Ioc (0 : ℝ) v,
            ENNReal.ofReal (Real.exp (-(ξ r.toNNReal) / 2)) := by
        rw [hareaEq]
        exact lampertiArea_strictMono ξ hξmono hξnonneg huv
      have hle := lampertiTimeChange_le_of_area_gt ξ
        ⟨area.toReal, ENNReal.toReal_nonneg⟩ v hvpos hcross
      have hvGreater' : (v : ℝ≥0∞) <
          lampertiTimeChange ξ ⟨area.toReal, ENNReal.toReal_nonneg⟩ := by
        have hcoe := ENNReal.coe_toNNReal htop
        rw [← hcoe]
        exact ENNReal.coe_lt_coe.mpr hvGreater
      exact (not_lt_of_ge hle) hvGreater'
  change lampertiTimeChange ξ ⟨area.toReal, ENNReal.toReal_nonneg⟩ = (u : ℝ≥0∞)
  exact le_antisymm hhigh hlow


end LISPowerLaw.Proofs.KillingEstimates

end
