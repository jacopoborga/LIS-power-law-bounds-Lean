module

public import Mathlib
public import LISPowerLaw.Frozen.D32_PhiGamma

@[expose] public section

namespace LISPowerLaw

open Filter Topology

/-- On the interval relevant to `κ*`, the Gamma recurrence removes the pole at zero
from the denominator of `PhiGamma`. -/
theorem phiGamma_eq_gamma_ratio (q : Set.Ioo (-(1 / 2 : ℝ)) 0) :
    PhiGamma ⟨(q : ℝ), q.2.1⟩ =
      2 * Real.sqrt 2 * (q : ℝ) *
        (Real.Gamma ((q : ℝ) + 1 / 2) / Real.Gamma ((q : ℝ) + 1)) := by
  have hq : (q : ℝ) ≠ 0 := ne_of_lt q.2.2
  have hden : Real.Gamma ((q : ℝ) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [q.2.1])).ne'
  simp only [PhiGamma]
  rw [Real.Gamma_add_one hq]
  field_simp

/-- The Gamma quotient in the recurrence form of `PhiGamma` is positive. -/
theorem gamma_ratio_pos (q : Set.Ioo (-(1 / 2 : ℝ)) 0) :
    0 < Real.Gamma ((q : ℝ) + 1 / 2) / Real.Gamma ((q : ℝ) + 1) := by
  apply div_pos
  · exact Real.Gamma_pos_of_pos (by linarith [q.2.1])
  · exact Real.Gamma_pos_of_pos (by linarith [q.2.1])

/-- `PhiGamma` is negative immediately to the left of zero. -/
theorem phiGamma_neg (q : Set.Ioo (-(1 / 2 : ℝ)) 0) :
    PhiGamma ⟨(q : ℝ), q.2.1⟩ < 0 := by
  rw [phiGamma_eq_gamma_ratio]
  have hc : 0 < 2 * Real.sqrt 2 := by positivity
  have hg := gamma_ratio_pos q
  calc
    2 * Real.sqrt 2 * (q : ℝ) *
        (Real.Gamma ((q : ℝ) + 1 / 2) / Real.Gamma ((q : ℝ) + 1)) =
        (2 * Real.sqrt 2 *
          (Real.Gamma ((q : ℝ) + 1 / 2) / Real.Gamma ((q : ℝ) + 1))) * (q : ℝ) := by ring
    _ < 0 := mul_neg_of_pos_of_neg (mul_pos hc hg) q.2.2

/-- For a convex function, equal-length increments are monotone as the interval moves right. -/
theorem convex_increment_mono (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {a b h : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h)
    (hba : b < a + h) : f (a + h) - f a ≤ f (b + h) - f b := by
  let t := b - a
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have hth : t ≤ h := by dsimp [t]; linarith
  have hbpos : 0 < b := lt_of_lt_of_le ha hab
  have hahpos : 0 < a + h := by linarith
  have hbhspos : 0 < b + h := by linarith
  have hu : 0 ≤ t / h := div_nonneg ht0 hh.le
  have hv : 0 ≤ 1 - t / h := by
    rw [sub_nonneg]
    exact (div_le_one hh).2 hth
  have hvpos : 0 < 1 - t / h := by
    rw [sub_pos, div_lt_one hh]
    dsimp [t]
    linarith
  have huv : 1 - t / h + t / h = 1 := by ring
  have hleft : (1 - t / h) * a + (t / h) * (a + h) = b := by
    dsimp [t]
    field_simp
    ring
  have hright : (t / h) * b + (1 - t / h) * (b + h) = a + h := by
    dsimp [t]
    field_simp
    ring
  have hconv1 := hf.2 (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hahpos) hv hu huv
  have hconv2 := hf.2 (Set.mem_Ioi.mpr hbpos) (Set.mem_Ioi.mpr hbhspos) hu hv (by linarith)
  simp only [smul_eq_mul] at hconv1 hconv2
  rw [hleft] at hconv1
  rw [hright] at hconv2
  nlinarith [hconv1, hconv2, hvpos]

/-- The Gamma ratio appearing after the recurrence is antitone on `(-1/2, 0)`. -/
theorem gamma_ratio_antitone :
    AntitoneOn (fun q : ℝ => Real.Gamma (q + 1 / 2) / Real.Gamma (q + 1))
      (Set.Ioo (-(1 / 2 : ℝ)) 0) := by
  intro x hx y hy hxy
  let f : ℝ → ℝ := fun z => Real.log (Real.Gamma z)
  have hconv := Real.convexOn_log_Gamma
  have hinc := convex_increment_mono f hconv
      (a := x + 1 / 2) (b := y + 1 / 2) (h := 1 / 2)
      (by linarith [hx.1]) (by linarith) (by norm_num)
      (by have := hx.1; have := hy.2; linarith)
  have hxpos : 0 < Real.Gamma (x + 1 / 2) := Real.Gamma_pos_of_pos (by linarith [hx.1])
  have hypos : 0 < Real.Gamma (y + 1 / 2) := Real.Gamma_pos_of_pos (by linarith [hy.1])
  have hxdpos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith [hx.1])
  have hydpos : 0 < Real.Gamma (y + 1) := Real.Gamma_pos_of_pos (by linarith [hy.1])
  have hlog : Real.log (Real.Gamma (y + 1 / 2) / Real.Gamma (y + 1)) ≤
      Real.log (Real.Gamma (x + 1 / 2) / Real.Gamma (x + 1)) := by
    rw [Real.log_div hypos.ne' hydpos.ne', Real.log_div hxpos.ne' hxdpos.ne']
    have hix : x + 1 / 2 + 1 / 2 = x + 1 := by ring
    have hiy : y + 1 / 2 + 1 / 2 = y + 1 := by ring
    rw [hix, hiy] at hinc
    change f (y + 1 / 2) - f (y + 1) ≤ f (x + 1 / 2) - f (x + 1)
    linarith [hinc]
  have hexp := (Real.exp_le_exp).2 hlog
  have hy_ratio_pos : 0 < Real.Gamma (y + 1 / 2) / Real.Gamma (y + 1) := div_pos hypos hydpos
  have hx_ratio_pos : 0 < Real.Gamma (x + 1 / 2) / Real.Gamma (x + 1) := div_pos hxpos hxdpos
  rw [Real.exp_log hy_ratio_pos, Real.exp_log hx_ratio_pos] at hexp
  exact hexp

/-- `PhiGamma` is strictly increasing from `-∞` toward zero on `(-1/2, 0)`. -/
theorem phiGamma_strictMono :
    StrictMono (fun q : Set.Ioo (-(1 / 2 : ℝ)) 0 =>
      PhiGamma ⟨(q : ℝ), q.2.1⟩) := by
  intro q₁ q₂ hq
  change PhiGamma ⟨(q₁ : ℝ), q₁.2.1⟩ < PhiGamma ⟨(q₂ : ℝ), q₂.2.1⟩
  rw [phiGamma_eq_gamma_ratio, phiGamma_eq_gamma_ratio]
  have hg₁ := gamma_ratio_pos q₁
  have hg₂ := gamma_ratio_pos q₂
  have hratio := gamma_ratio_antitone q₁.2 q₂.2 hq.le
  have hfirst : (q₁ : ℝ) *
      (Real.Gamma ((q₁ : ℝ) + 1 / 2) / Real.Gamma ((q₁ : ℝ) + 1)) ≤
      (q₁ : ℝ) *
      (Real.Gamma ((q₂ : ℝ) + 1 / 2) / Real.Gamma ((q₂ : ℝ) + 1)) :=
    mul_le_mul_of_nonpos_left hratio q₁.2.2.le
  have hsecond : (q₁ : ℝ) *
      (Real.Gamma ((q₂ : ℝ) + 1 / 2) / Real.Gamma ((q₂ : ℝ) + 1)) <
      (q₂ : ℝ) *
      (Real.Gamma ((q₂ : ℝ) + 1 / 2) / Real.Gamma ((q₂ : ℝ) + 1)) :=
    mul_lt_mul_of_pos_right hq hg₂
  have hc : 0 < 2 * Real.sqrt 2 := by positivity
  calc
    2 * Real.sqrt 2 * (q₁ : ℝ) *
        (Real.Gamma ((q₁ : ℝ) + 1 / 2) / Real.Gamma ((q₁ : ℝ) + 1)) =
        (2 * Real.sqrt 2) * ((q₁ : ℝ) *
          (Real.Gamma ((q₁ : ℝ) + 1 / 2) / Real.Gamma ((q₁ : ℝ) + 1))) := by ring
    _ ≤ (2 * Real.sqrt 2) * ((q₁ : ℝ) *
          (Real.Gamma ((q₂ : ℝ) + 1 / 2) / Real.Gamma ((q₂ : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hfirst hc.le
    _ < (2 * Real.sqrt 2) * ((q₂ : ℝ) *
          (Real.Gamma ((q₂ : ℝ) + 1 / 2) / Real.Gamma ((q₂ : ℝ) + 1))) :=
      mul_lt_mul_of_pos_left hsecond hc
    _ = 2 * Real.sqrt 2 * (q₂ : ℝ) *
        (Real.Gamma ((q₂ : ℝ) + 1 / 2) / Real.Gamma ((q₂ : ℝ) + 1)) := by ring

/-- The recurrence expression extends `PhiGamma` continuously to the origin. -/
noncomputable def phiGammaExtension (q : ℝ) : ℝ :=
  2 * Real.sqrt 2 * q * (Real.Gamma (q + 1 / 2) / Real.Gamma (q + 1))

/-- Gamma is continuous at every positive real. -/
theorem continuousAt_gamma_pos {x : ℝ} (hx : 0 < x) : ContinuousAt Real.Gamma x := by
  apply (Real.differentiableAt_Gamma (s := x) ?_).continuousAt
  intro m
  have hm : -(m : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg m)
  linarith

theorem phiGammaExtension_eq (q : Set.Ioo (-(1 / 2 : ℝ)) 0) :
    phiGammaExtension q = PhiGamma ⟨q, q.2.1⟩ := by
  rw [phiGammaExtension, phiGamma_eq_gamma_ratio]

theorem continuousAt_phiGammaExtension {q : ℝ} (hq : q ∈ Set.Ioo (-(1 / 2 : ℝ)) 0) :
    ContinuousAt phiGammaExtension q := by
  have hnumarg : 0 < q + 1 / 2 := by linarith [hq.1]
  have hdenarg : 0 < q + 1 := by linarith [hq.1]
  have hnumadd : ContinuousAt (fun z : ℝ => z + 1 / 2) q := by fun_prop
  have hdenadd : ContinuousAt (fun z : ℝ => z + 1) q := by fun_prop
  have hnum : ContinuousAt (fun z : ℝ => Real.Gamma (z + 1 / 2)) q :=
    ContinuousAt.comp' (f := fun z : ℝ => z + 1 / 2) (g := Real.Gamma) (x := q)
      (continuousAt_gamma_pos hnumarg) hnumadd
  have hden : ContinuousAt (fun z : ℝ => Real.Gamma (z + 1)) q :=
    ContinuousAt.comp' (f := fun z : ℝ => z + 1) (g := Real.Gamma) (x := q)
      (continuousAt_gamma_pos hdenarg) hdenadd
  change ContinuousAt (fun z : ℝ =>
    2 * Real.sqrt 2 * z *
      (Real.Gamma (z + 1 / 2) * (Real.Gamma (z + 1))⁻¹)) q
  exact (continuousAt_const.mul continuousAt_id).mul
    (hnum.mul (hden.inv₀ (Real.Gamma_pos_of_pos hdenarg).ne'))

theorem continuousAt_phiGammaExtension_zero :
    ContinuousAt phiGammaExtension 0 := by
  have hgamma (x : ℝ) (hx : 0 < x) : ContinuousAt Real.Gamma x := by
    apply (Real.differentiableAt_Gamma (s := x) ?_).continuousAt
    intro m
    have hm : -(m : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg m)
    linarith
  have haddnum : ContinuousAt (fun q : ℝ => q + (1 : ℝ) / 2) 0 := by fun_prop
  have haddden : ContinuousAt (fun q : ℝ => q + (1 : ℝ)) 0 := by fun_prop
  have hnum : ContinuousAt (fun q : ℝ => Real.Gamma (q + 1 / 2)) 0 := by
    exact ContinuousAt.comp' (f := fun q : ℝ => q + (1 : ℝ) / 2)
      (g := Real.Gamma) (x := (0 : ℝ))
      (hgamma ((0 : ℝ) + (1 : ℝ) / 2) (by norm_num)) haddnum
  have hden : ContinuousAt (fun q : ℝ => Real.Gamma (q + 1)) 0 := by
    exact ContinuousAt.comp' (f := fun q : ℝ => q + (1 : ℝ))
      (g := Real.Gamma) (x := (0 : ℝ))
      (hgamma ((0 : ℝ) + (1 : ℝ)) (by norm_num)) haddden
  change ContinuousAt (fun q : ℝ =>
    2 * Real.sqrt 2 * q *
      (Real.Gamma (q + 1 / 2) * (Real.Gamma (q + 1))⁻¹)) 0
  exact (continuousAt_const.mul continuousAt_id).mul
    (hnum.mul (hden.inv₀ (Real.Gamma_pos_of_pos (by norm_num)).ne'))

/-- From the left, `PhiGamma` tends to zero at the origin. -/
theorem tendsto_phiGamma_left_zero :
    Tendsto (fun q : Set.Ioi (-(1 / 2 : ℝ)) => PhiGamma q)
      (𝓝[<] (⟨0, by norm_num⟩ : Set.Ioi (-(1 / 2 : ℝ)))) (𝓝 0) := by
  let q₀ : Set.Ioi (-(1 / 2 : ℝ)) := ⟨0, by norm_num⟩
  have hval : Tendsto (fun q : Set.Ioi (-(1 / 2 : ℝ)) => (q : ℝ))
      (𝓝[<] q₀) (𝓝 0) := by
    exact continuous_subtypeVal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hext := continuousAt_phiGammaExtension_zero.tendsto.comp hval
  have heq : (fun q : Set.Ioi (-(1 / 2 : ℝ)) => PhiGamma q) =ᶠ[𝓝[<] q₀]
      (fun q => phiGammaExtension q) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hq0 : (q : ℝ) < 0 := by
      change (q : ℝ) < (q₀ : ℝ) at hq
      simpa [q₀] using hq
    have hq' : (q : ℝ) ∈ Set.Ioo (-(1 / 2 : ℝ)) 0 := ⟨q.2, hq0⟩
    exact (phiGammaExtension_eq ⟨(q : ℝ), hq'⟩).symm
  simpa [q₀, phiGammaExtension] using hext.congr' heq.symm

/-- Gamma diverges to positive infinity at zero from the right. -/
theorem tendsto_gamma_nhdsGT_zero : Tendsto Real.Gamma (𝓝[>] (0 : ℝ)) atTop := by
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := tendsto_id
  have hnumarg : Tendsto (fun x : ℝ => x + 1) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa using (hid.mono_right inf_le_left).add_const (1 : ℝ)
  have hnum : Tendsto (fun x : ℝ => Real.Gamma (x + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    convert (continuousAt_gamma_pos (x := 1) one_pos).tendsto.comp hnumarg using 1
    · rfl
    · rw [Real.Gamma_one]
  have hinv : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero
  have hprod : Tendsto (fun x : ℝ => Real.Gamma (x + 1) * x⁻¹)
      (𝓝[>] (0 : ℝ)) atTop := hnum.pos_mul_atTop one_pos hinv
  have heq : (fun x : ℝ => Real.Gamma x) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun x => Real.Gamma (x + 1) * x⁻¹) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    rw [Real.Gamma_add_one hx0]
    field_simp
  exact hprod.congr' heq.symm

/-- From the right endpoint, the recurrence extension of `PhiGamma` tends to `-∞`. -/
theorem tendsto_phiGamma_atBot_left :
    Tendsto phiGammaExtension (𝓝[>] (-(1 / 2 : ℝ))) atBot := by
  let l := 𝓝[>] (-(1 / 2 : ℝ))
  have hq : Tendsto (fun q : ℝ => q) l (𝓝 (-(1 / 2 : ℝ))) := tendsto_id.mono_right inf_le_left
  have hx : Tendsto (fun q : ℝ => q + 1 / 2) l (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using hq.add_const (1 / 2 : ℝ)
    · filter_upwards [self_mem_nhdsWithin] with q hq
      have : -(1 / 2 : ℝ) < q := hq
      change 0 < q + 1 / 2
      linarith
  have hgamma : Tendsto (fun q : ℝ => Real.Gamma (q + 1 / 2)) l atTop :=
    tendsto_gamma_nhdsGT_zero.comp hx
  have hdenarg : Tendsto (fun q : ℝ => q + 1) l (𝓝 (1 / 2 : ℝ)) := by
    simpa only [show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by norm_num] using
      hq.add_const (1 : ℝ)
  have hden : Tendsto (fun q : ℝ => Real.Gamma (q + 1)) l
      (𝓝 (Real.Gamma (1 / 2))) :=
    (continuousAt_gamma_pos (x := 1 / 2) (by norm_num)).tendsto.comp hdenarg
  have hcoefnum : Tendsto (fun q : ℝ => 2 * Real.sqrt 2 * q) l
      (𝓝 (2 * Real.sqrt 2 * (-(1 / 2 : ℝ)))) := by
    simpa using hq.const_mul (2 * Real.sqrt 2)
  have hcoef : Tendsto (fun q : ℝ => (2 * Real.sqrt 2 * q) / Real.Gamma (q + 1)) l
      (𝓝 ((2 * Real.sqrt 2 * (-(1 / 2 : ℝ))) / Real.Gamma (1 / 2))) :=
    hcoefnum.div hden (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hcoefneg : (2 * Real.sqrt 2 * (-(1 / 2 : ℝ))) / Real.Gamma (1 / 2) < 0 := by
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_pos_of_neg (by positivity) (by norm_num)
    · exact Real.Gamma_pos_of_pos (by norm_num)
  have hprod : Tendsto (fun q : ℝ =>
      ((2 * Real.sqrt 2 * q) / Real.Gamma (q + 1)) * Real.Gamma (q + 1 / 2)) l atBot :=
    hcoef.neg_mul_atTop hcoefneg hgamma
  have heq : phiGammaExtension =ᶠ[l] fun q : ℝ =>
      ((2 * Real.sqrt 2 * q) / Real.Gamma (q + 1)) * Real.Gamma (q + 1 / 2) := by
    filter_upwards with q
    dsimp [phiGammaExtension]
    ring
  exact hprod.congr' heq.symm

/-- The recurrence extension is continuous on every closed subinterval of `(-1/2, 0)`. -/
theorem continuousOn_phiGammaExtension_Icc {a b : ℝ}
    (ha : a ∈ Set.Ioo (-(1 / 2 : ℝ)) 0) (hb : b ∈ Set.Ioo (-(1 / 2 : ℝ)) 0) :
    ContinuousOn phiGammaExtension (Set.Icc a b) := by
  apply continuousOn_of_forall_continuousAt
  intro q hq
  apply continuousAt_phiGammaExtension
  constructor
  · exact lt_of_lt_of_le ha.1 hq.1
  · exact lt_of_le_of_lt hq.2 hb.2

/-- The recurrence extension is strictly increasing throughout `(-1/2, 0)`. -/
theorem strictMonoOn_phiGammaExtension :
    StrictMonoOn phiGammaExtension (Set.Ioo (-(1 / 2 : ℝ)) 0) := by
  intro x hx y hy hxy
  change phiGammaExtension x < phiGammaExtension y
  calc
    phiGammaExtension x = PhiGamma ⟨x, hx.1⟩ := phiGammaExtension_eq ⟨x, hx⟩
    _ < PhiGamma ⟨y, hy.1⟩ := by
      have hxy' : (⟨x, hx⟩ : Set.Ioo (-(1 / 2 : ℝ)) 0) < ⟨y, hy⟩ := hxy
      simpa using phiGamma_strictMono hxy'
    _ = phiGammaExtension y := (phiGammaExtension_eq ⟨y, hy⟩).symm

/-- Every negative level is attained exactly once by `PhiGamma` on `(-1/2, 0)`. -/
theorem existsUnique_phiGamma_eq (c : ℝ) (hc : c < 0) :
    ∃! q : Set.Ioo (-(1 / 2 : ℝ)) 0, PhiGamma ⟨(q : ℝ), q.2.1⟩ = c := by
  have hleft : ∀ᶠ q : ℝ in 𝓝[>] (-(1 / 2 : ℝ)), phiGammaExtension q < c :=
    tendsto_phiGamma_atBot_left.eventually (Iio_mem_atBot c)
  have hleftloc : ∀ᶠ q : ℝ in 𝓝[>] (-(1 / 2 : ℝ)),
      (-(1 / 2 : ℝ)) < q ∧ q < -(1 / 4 : ℝ) := by
    have hlow : ∀ᶠ q : ℝ in 𝓝[>] (-(1 / 2 : ℝ)), -(1 / 2 : ℝ) < q :=
      self_mem_nhdsWithin
    have hnbhd : Set.Iio (-(1 / 4 : ℝ)) ∈ 𝓝 (-(1 / 2 : ℝ)) :=
      Iio_mem_nhds (by norm_num)
    have hnbhd' : ∀ᶠ q : ℝ in 𝓝 (-(1 / 2 : ℝ)), q < -(1 / 4 : ℝ) := hnbhd
    have hhigh : ∀ᶠ q : ℝ in 𝓝[>] (-(1 / 2 : ℝ)), q < -(1 / 4 : ℝ) :=
      hnbhd'.filter_mono inf_le_left
    filter_upwards [hlow, hhigh] with q hqlow hqhigh
    exact ⟨hqlow, hqhigh⟩
  obtain ⟨qL, hqL⟩ := hleft.and hleftloc |>.exists
  let q₀ : Set.Ioi (-(1 / 2 : ℝ)) := ⟨0, by norm_num⟩
  have hright : ∀ᶠ q : Set.Ioi (-(1 / 2 : ℝ)) in 𝓝[<] q₀, c < PhiGamma q :=
    tendsto_phiGamma_left_zero.eventually (Ioi_mem_nhds hc)
  have hrightloc : ∀ᶠ q : Set.Ioi (-(1 / 2 : ℝ)) in 𝓝[<] q₀,
      (q : ℝ) < 0 ∧ -(1 / 4 : ℝ) < (q : ℝ) := by
    have hset : Set.Ioi (-(1 / 4 : ℝ)) ∈ 𝓝 (0 : ℝ) := Ioi_mem_nhds (by norm_num)
    have hval : Tendsto (fun q : Set.Ioi (-(1 / 2 : ℝ)) => (q : ℝ))
        (𝓝 q₀) (𝓝 (0 : ℝ)) := by
      simpa [q₀] using continuous_subtypeVal.continuousAt.tendsto
    have hnbhd : ∀ᶠ q : Set.Ioi (-(1 / 2 : ℝ)) in 𝓝 q₀,
        -(1 / 4 : ℝ) < (q : ℝ) := hval.eventually hset
    have hnear : ∀ᶠ q : Set.Ioi (-(1 / 2 : ℝ)) in 𝓝[<] q₀,
        -(1 / 4 : ℝ) < (q : ℝ) := hnbhd.filter_mono inf_le_left
    filter_upwards [self_mem_nhdsWithin, hnear] with q hq hqnear
    change (q : ℝ) < (q₀ : ℝ) at hq
    exact ⟨by simpa [q₀] using hq, hqnear⟩
  obtain ⟨qR, hqR⟩ := hright.and hrightloc |>.exists
  have hqLmem : qL ∈ Set.Ioo (-(1 / 2 : ℝ)) 0 :=
    ⟨hqL.2.1, lt_trans hqL.2.2 (by norm_num)⟩
  have hqRmem : (qR : ℝ) ∈ Set.Ioo (-(1 / 2 : ℝ)) 0 := ⟨qR.2, hqR.2.1⟩
  have hqRext : c < phiGammaExtension (qR : ℝ) := by
    have hqRphi : PhiGamma ⟨(qR : ℝ), hqRmem.1⟩ = PhiGamma qR := by
      exact congrArg PhiGamma (Subtype.ext rfl)
    calc
      c < PhiGamma qR := hqR.1
      _ = PhiGamma ⟨(qR : ℝ), hqRmem.1⟩ := hqRphi.symm
      _ = phiGammaExtension (qR : ℝ) :=
        (phiGammaExtension_eq ⟨(qR : ℝ), hqRmem⟩).symm
  have hqLR : qL < (qR : ℝ) := lt_trans hqL.2.2 hqR.2.2
  have hcont := continuousOn_phiGammaExtension_Icc hqLmem hqRmem
  have hmem : c ∈ Set.Icc (phiGammaExtension qL) (phiGammaExtension qR) :=
    ⟨le_of_lt hqL.1, le_of_lt hqRext⟩
  have himage := intermediate_value_Icc hqLR.le hcont hmem
  obtain ⟨q, hqIcc, hqc⟩ := himage
  have hqmem : q ∈ Set.Ioo (-(1 / 2 : ℝ)) 0 :=
    ⟨lt_of_lt_of_le hqLmem.1 hqIcc.1, lt_of_le_of_lt hqIcc.2 hqRmem.2⟩
  have hqPhi : PhiGamma ⟨q, hqmem.1⟩ = c := by
    rw [← phiGammaExtension_eq ⟨q, hqmem⟩]
    exact hqc
  refine ⟨⟨q, hqmem⟩, hqPhi, ?_⟩
  intro q' hq'Phi
  apply Subtype.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' := strictMonoOn_phiGammaExtension q'.2 hqmem hlt
    have hq'ext : phiGammaExtension q' = c := by
      rw [phiGammaExtension_eq ⟨(q' : ℝ), q'.2⟩]
      exact hq'Phi
    have hqext : phiGammaExtension q = c := by
      rw [phiGammaExtension_eq ⟨q, hqmem⟩]
      exact hqPhi
    linarith
  · have hgt' := strictMonoOn_phiGammaExtension hqmem q'.2 hgt
    have hq'ext : phiGammaExtension q' = c := by
      rw [phiGammaExtension_eq ⟨(q' : ℝ), q'.2⟩]
      exact hq'Phi
    have hqext : phiGammaExtension q = c := by
      rw [phiGammaExtension_eq ⟨q, hqmem⟩]
      exact hqPhi
    linarith

/-- The coefficient subtracted from `PhiGamma` in the defining equation is negative. -/
theorem kappaCoefficient_neg (p : Set.Ioo (0 : ℝ) 1) (γ : Set.Iio (0 : ℝ))
    (r : Set.Ioo (1 / 2 : ℝ) 1) :
    2 * (1 - (p : ℝ)) * (1 - Real.exp γ) * Real.sqrt (2 / Real.pi) *
      ((r : ℝ)⁻¹ - 2) / Real.sqrt ((r : ℝ)⁻¹ - 1) < 0 := by
  have hp : 0 < 1 - (p : ℝ) := by linarith [p.2.2]
  have hγ : 0 < 1 - Real.exp γ := by
    rw [sub_pos, Real.exp_lt_one_iff]
    exact γ.2
  have hr : 0 < (r : ℝ) := lt_trans (by norm_num) r.2.1
  have hinv1 : 1 < (r : ℝ)⁻¹ := (one_lt_inv₀ hr).2 r.2.2
  have hinv2 : (r : ℝ)⁻¹ < 2 := by
    have h := (inv_lt_inv₀ hr (by norm_num : 0 < (1 / 2 : ℝ))).2 r.2.1
    simpa using h
  have hsqrt1 : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hsqrt2 : 0 < Real.sqrt ((r : ℝ)⁻¹ - 1) :=
    Real.sqrt_pos.2 (sub_pos.mpr hinv1)
  have hpos : 0 < 2 * (1 - (p : ℝ)) * (1 - Real.exp γ) *
      Real.sqrt (2 / Real.pi) := by positivity
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg hpos (sub_neg.mpr hinv2)) hsqrt2

end LISPowerLaw

end
