module

public import LISPowerLaw.Proofs.Setup.W3Perm.Abs2

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace LISPowerLaw.Setup.W3Perm

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- the (real) distribution function of an atomless real random variable is continuous -/
theorem cdf_real_continuous {ψ : X → ℝ} (hψm : Measurable ψ) (hat : ∀ c, μ {t | ψ t = c} = 0) :
    Continuous fun u : ℝ => (μ {t | ψ t ≤ u}).toReal := by
  set ν := μ.map ψ with hν
  have hνat : ∀ c, ν {c} = 0 := by
    intro c
    rw [hν, Measure.map_apply hψm (measurableSet_singleton c)]
    exact hat c
  have hF : ∀ u, (μ {t | ψ t ≤ u}).toReal = ProbabilityTheory.cdf ν u := by
    intro u
    rw [ProbabilityTheory.cdf_eq_real, Measure.real, hν, Measure.map_apply hψm measurableSet_Iic]
    rfl
  simp only [hF]
  have hsing : ∀ a, Function.leftLim (ProbabilityTheory.cdf ν) a = ProbabilityTheory.cdf ν a := by
    intro a
    have h0 := (ProbabilityTheory.cdf ν).measure_singleton a
    rw [ProbabilityTheory.measure_cdf] at h0
    rw [hνat a] at h0
    have : ENNReal.ofReal (ProbabilityTheory.cdf ν a - Function.leftLim (ProbabilityTheory.cdf ν) a) = 0 := h0.symm
    have h1 := ENNReal.ofReal_eq_zero.1 this
    have h2 : Function.leftLim (ProbabilityTheory.cdf ν) a ≤ ProbabilityTheory.cdf ν a :=
      (ProbabilityTheory.cdf ν).mono.leftLim_le le_rfl
    linarith
  refine continuous_iff_continuousAt.2 fun a => ?_
  have hr : ContinuousWithinAt (ProbabilityTheory.cdf ν) (Ici a) a :=
    (ProbabilityTheory.cdf ν).right_continuous a
  have hl : ContinuousWithinAt (ProbabilityTheory.cdf ν) (Iic a) a := by
    have := (Monotone.continuousWithinAt_Iio_iff_leftLim_eq (ProbabilityTheory.cdf ν).mono).2
      (hsing a)
    exact continuousWithinAt_Iio_iff_Iic.1 this
  exact continuousAt_iff_continuous_left_right.2 ⟨hl, hr⟩

theorem pit {ψ : X → ℝ} (hψm : Measurable ψ) (hψ01 : ∀ t, 0 ≤ ψ t ∧ ψ t ≤ 1)
    (hat : ∀ c, μ {t | ψ t = c} = 0)
    (hfix : ∀ᵐ t ∂μ, ψ t = (μ {x | ψ x < ψ t}).toReal)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : μ {t | ψ t ≤ u} = ENNReal.ofReal u := by
  set F : ℝ → ℝ := fun u => (μ {t | ψ t ≤ u}).toReal with hFdef
  have hFc : Continuous F := cdf_real_continuous hψm hat
  have hFmono : Monotone F := by
    intro a b hab
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun t ht => le_trans ht hab)
  have hlt : ∀ c, μ {x | ψ x < c} = μ {x | ψ x ≤ c} := by
    intro c
    refine le_antisymm (measure_mono fun x (hx : ψ x < c) => (le_of_lt hx : ψ x ≤ c)) ?_
    calc μ {x | ψ x ≤ c} ≤ μ ({x | ψ x < c} ∪ {x | ψ x = c}) := by
          refine measure_mono fun x hx => ?_
          rcases lt_or_eq_of_le (show ψ x ≤ c from hx) with h | h
          · exact Or.inl h
          · exact Or.inr h
      _ ≤ μ {x | ψ x < c} + μ {x | ψ x = c} := measure_union_le _ _
      _ = μ {x | ψ x < c} := by rw [hat c, add_zero]
  have hfix' : ∀ᵐ t ∂μ, ψ t = F (ψ t) := by
    filter_upwards [hfix] with t ht
    calc ψ t = (μ {x | ψ x < ψ t}).toReal := ht
      _ = F (ψ t) := by simp only [hFdef, hlt]
  have hF0 : F 0 = 0 := by
    have : μ {t | ψ t ≤ 0} = 0 := by
      refine measure_mono_null (fun t ht => ?_) (hat 0)
      exact le_antisymm ht (hψ01 t).1
    simp [hFdef, this]
  have hF1 : F 1 = 1 := by
    have : {t | ψ t ≤ 1} = univ := by ext t; simp [(hψ01 t).2]
    simp [hFdef, this]
  -- the quantile
  set K : Set ℝ := Icc 0 1 ∩ {x | F x ≤ u} with hK
  have hKc : IsClosed K := isClosed_Icc.inter (isClosed_le hFc continuous_const)
  have hKne : K.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [hF0] using hu0⟩
  have hKb : BddAbove K := ⟨1, fun x hx => hx.1.2⟩
  set a := sSup K with ha
  have haK : a ∈ K := hKc.csSup_mem hKne hKb
  have hFa1 : F a ≤ u := haK.2
  have hFa2 : u ≤ F a := by
    by_cases ha1 : a = 1
    · rw [ha1, hF1]; exact hu1
    · by_contra hcon
      push Not at hcon
      have hev : ∀ᶠ x in 𝓝 a, F x < u := hFc.continuousAt.eventually (gt_mem_nhds hcon)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
      have ha1' : a < 1 := lt_of_le_of_ne haK.1.2 ha1
      set x := min (a + ε / 2) 1 with hx
      have hxa : a < x := lt_min (by linarith) ha1'
      have hxd : dist x a < ε := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have : x ≤ a + ε / 2 := min_le_left _ _
        linarith
      have hxK : x ∈ K := ⟨⟨by linarith [haK.1.1], min_le_right _ _⟩, (hball hxd).le⟩
      exact absurd (le_csSup hKb hxK) (not_le.2 hxa)
  have hFau : F a = u := le_antisymm hFa1 hFa2
  have hset : {t | ψ t ≤ u} =ᵐ[μ] {t | ψ t ≤ a} := by
    filter_upwards [hfix'] with t ht
    constructor
    · intro h
      have : ψ t ∈ K := ⟨⟨(hψ01 t).1, (hψ01 t).2⟩, show F (ψ t) ≤ u by rw [← ht]; exact h⟩
      exact le_csSup hKb this
    · intro h
      calc ψ t = F (ψ t) := ht
        _ ≤ F a := hFmono h
        _ ≤ u := hFa1
  rw [measure_congr hset]
  have : μ {t | ψ t ≤ a} = ENNReal.ofReal (F a) := by
    rw [hFdef]; simp only
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [this, hFau]

namespace GoodRel

variable {rel W : X → X → Prop} (h : GoodRel μ rel W)

include h

theorem psi_cdf (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    μ {t | (lv μ rel t).toReal ≤ u} = ENNReal.ofReal u := by
  have hfin : ∀ t, lv μ rel t ≠ ⊤ := fun t =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (h.lv_le_one t)
  refine pit (ψ := fun t => (lv μ rel t).toReal) (h.measurable_lv.ennreal_toReal) ?_ ?_ ?_ u hu0 hu1
  · intro t
    exact ⟨ENNReal.toReal_nonneg, by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (h.lv_le_one t)⟩
  · intro c
    refine measure_mono_null (fun t ht => ?_) (h.atomless (ENNReal.ofReal c))
    have ht' : (lv μ rel t).toReal = c := ht
    show lv μ rel t = ENNReal.ofReal c
    rw [← ht', ENNReal.ofReal_toReal (hfin t)]
  · filter_upwards [h.lv_fix] with t ht
    have hset : {x | (lv μ rel x).toReal < (lv μ rel t).toReal} = {x | lv μ rel x < lv μ rel t} := by
      ext x
      exact ENNReal.toReal_lt_toReal (hfin x) (hfin t)
    rw [hset, ← ht]
