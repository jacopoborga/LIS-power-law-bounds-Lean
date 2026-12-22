module

public import LISPowerLaw.Proofs.Regularity.Core
public import LISPowerLaw.Proofs.Regularity.BrownianGerm
public import LISPowerLaw.Proofs.Regularity.RationalLocalMinima
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Density of local minima of a Brownian excursion. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Topology
open scoped unitInterval

namespace LISPowerLaw.Proofs.ExcursionRegularity

open LISPowerLaw.Proofs.Regularity

private theorem volume_pos_open_unitInterval (U : Set I) (hU : IsOpen U)
    (hne : U.Nonempty) : 0 < volume U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  by_cases hxone : x = (1 : I)
  · let a : I := ⟨max 0 (1 - r / 2), by
      constructor
      · exact le_max_left _ _
      · exact max_le (by norm_num) (by linarith [x.2.2])⟩
    have hax : (a : ℝ) < 1 := by
      dsimp [a]
      apply max_lt
      · norm_num
      · linarith
    have hsub : Set.Ioo a (1 : I) ⊆ U := by
      intro y hy
      apply hball
      apply Metric.mem_ball.mpr
      have hdist : dist (y : I) x = dist (y : ℝ) (x : ℝ) := rfl
      rw [hxone] at hdist ⊢
      rw [hdist, Real.dist_eq, abs_lt]
      have hya : 1 - r / 2 ≤ (a : ℝ) := by
        dsimp [a]
        exact le_max_right _ _
      have hay : (a : ℝ) < (y : ℝ) := by exact_mod_cast hy.1
      have hytop : (y : ℝ) < 1 := by exact_mod_cast hy.2
      have hylower : 1 - r < (y : ℝ) := by
        calc
          1 - r ≤ 1 - r / 2 := by linarith [hr]
          _ ≤ (a : ℝ) := hya
          _ < (y : ℝ) := hay
      have hyrange : (y : ℝ) - 1 < r := by linarith [hytop, hr]
      constructor
      · calc
          -r = (1 - r) - 1 := by ring
          _ < (y : ℝ) - 1 := sub_lt_sub_right hylower 1
      · exact hyrange
    have hvol : 0 < volume (Set.Ioo a (1 : I)) := by
      rw [unitInterval.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hax)
    exact lt_of_lt_of_le hvol (measure_mono hsub)
  · have hxlt : (x : ℝ) < 1 := by
      by_contra h
      have heq : (x : ℝ) = 1 := le_antisymm x.2.2 (le_of_not_gt h)
      exact hxone (Subtype.ext heq)
    let b : I := ⟨min 1 ((x : ℝ) + r / 2), by
      constructor
      · exact le_min (by norm_num) (by linarith [x.2.1])
      · exact min_le_left _ _⟩
    have hxb : (x : ℝ) < (b : ℝ) := by
      dsimp [b]
      apply lt_min
      · exact hxlt
      · linarith
    have hsub : Set.Ioo x b ⊆ U := by
      intro y hy
      apply hball
      apply Metric.mem_ball.mpr
      have hdist : dist (y : I) x = dist (y : ℝ) (x : ℝ) := rfl
      rw [hdist, Real.dist_eq, abs_lt]
      have hyx : (x : ℝ) < (y : ℝ) := by exact_mod_cast hy.1
      constructor
      · linarith
      · have hyb : (y : ℝ) < (x : ℝ) + r / 2 := by
          dsimp [b] at hy
          exact lt_of_lt_of_le hy.2 (min_le_right 1 ((x : ℝ) + r / 2))
        linarith
    have hvol : 0 < volume (Set.Ioo x b) := by
      rw [unitInterval.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxb)
    exact lt_of_lt_of_le hvol (measure_mono hsub)

private instance : Measure.IsOpenPosMeasure (volume : Measure I) := ⟨fun U hU hne =>
  (volume_pos_open_unitInterval U hU hne).ne'⟩

private theorem dense_localMin_of_dense_regular (f : C(I, ℝ))
    (hprops : HasStrictDistinctInteriorLocalMinima f)
    (hreg : Dense {t : I | IsRegularPoint f t}) :
    Dense {m : I | IsLocalMin (fun t : I => f t) m} := by
  apply Metric.dense_iff.mpr
  intro x r hr
  obtain ⟨x₁, hx₁reg, hx₁ball⟩ := hreg.exists_mem_open
    (show IsOpen (Metric.ball (x : I) (r / 2)) from Metric.isOpen_ball)
    (show (Metric.ball x (r / 2)).Nonempty from ⟨x, by simp [Metric.mem_ball, hr]⟩)
  have hx₁near : dist (x₁ : ℝ) (x : ℝ) < r / 2 := by
    change dist (x₁ : I) x < r / 2 at hx₁ball
    have hdist : dist (x₁ : I) x = dist (x₁ : ℝ) (x : ℝ) := rfl
    rw [hdist] at hx₁ball
    exact hx₁ball
  by_cases hx₁top : x₁ = (1 : I)
  · subst x₁
    let a : I := ⟨max 0 ((x : ℝ) - r), by
      constructor
      · exact le_max_left _ _
      · exact max_le (by norm_num) (by linarith [x.2.2])⟩
    have hax : (a : ℝ) < 1 := by
      dsimp [a]
      apply max_lt
      · norm_num
      · linarith [x.2.2]
    have hIoo : (Set.Ioo a (1 : I)).Nonempty := Set.nonempty_Ioo.mpr hax
    obtain ⟨x₂, hx₂reg, hx₂⟩ := hreg.exists_mem_open isOpen_Ioo hIoo
    have hx₂a : (a : ℝ) < (x₂ : ℝ) := hx₂.1
    have hx₂top : (x₂ : ℝ) < 1 := hx₂.2
    have hx₂lower : (x : ℝ) - r < (x₂ : ℝ) := by
      have hax' : (x : ℝ) - r ≤ (a : ℝ) := by
        dsimp [a]
        exact le_max_right _ _
      linarith
    have hright : 1 < (x : ℝ) + r := by
      have hnear := abs_lt.mp (by simpa [Real.dist_eq] using hx₁near)
      linarith
    obtain ⟨m, hm₂, hm₁, _hglobal, hmstrict⟩ :=
      uniqueMin_of_isRegularPoint f hprops hx₂top hx₂reg hx₁reg
    have hloc : IsLocalMin (fun t : I => f t) m := by
      change ∀ᶠ u : I in 𝓝 m, f m ≤ f u
      obtain ⟨ε, hε, hstrict⟩ := hmstrict
      apply Filter.mem_of_superset (Metric.ball_mem_nhds m hε)
      intro u hu
      by_cases hum : u = m
      · simp [hum]
      · have huR : dist (u : ℝ) (m : ℝ) < ε := by
          change dist (u : I) m < ε at hu
          have hdist : dist (u : I) m = dist (u : ℝ) (m : ℝ) := rfl
          rw [hdist] at hu
          exact hu
        exact (hstrict u huR hum).le
    refine ⟨m, ?_, hloc⟩
    have hm₂R : (x₂ : ℝ) < (m : ℝ) := by exact_mod_cast hm₂
    have hm₁R : (m : ℝ) < 1 := by exact_mod_cast hm₁
    apply Metric.mem_ball.mpr
    have hdist : dist (m : I) x = dist (m : ℝ) (x : ℝ) := rfl
    rw [hdist]
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx₂lower, hright]
  · have hx₁top' : (x₁ : ℝ) < 1 := by
      by_contra h
      have heq : (x₁ : ℝ) = 1 := le_antisymm x₁.2.2 (le_of_not_gt h)
      exact hx₁top (Subtype.ext heq)
    let b : I := ⟨min 1 ((x : ℝ) + r), by
      constructor
      · exact le_min (by norm_num) (by linarith [x.2.1])
      · exact min_le_left _ _⟩
    have hx₁b : (x₁ : ℝ) < (b : ℝ) := by
      dsimp [b]
      apply lt_min
      · exact hx₁top'
      · have hnear : (x₁ : ℝ) < (x : ℝ) + r := by
          have := abs_lt.mp (by simpa [Real.dist_eq] using hx₁near)
          linarith
        exact hnear
    have hIoo : (Set.Ioo x₁ b).Nonempty := Set.nonempty_Ioo.mpr (by exact_mod_cast hx₁b)
    obtain ⟨x₂, hx₂reg, hx₂⟩ := hreg.exists_mem_open isOpen_Ioo hIoo
    have hx₁x₂ : x₁ < x₂ := hx₂.1
    have hx₂b : (x₂ : ℝ) < (b : ℝ) := hx₂.2
    have hx₁lower : (x : ℝ) - r < (x₁ : ℝ) := by
      have hnear := abs_lt.mp (by simpa [Real.dist_eq] using hx₁near)
      linarith
    have hx₂upper : (x₂ : ℝ) < (x : ℝ) + r := by
      dsimp [b] at hx₂b
      exact lt_of_lt_of_le hx₂b (min_le_right 1 ((x : ℝ) + r))
    obtain ⟨m, hm₁, hm₂, _hglobal, hmstrict⟩ :=
      uniqueMin_of_isRegularPoint f hprops hx₁x₂ hx₁reg hx₂reg
    have hloc : IsLocalMin (fun t : I => f t) m := by
      change ∀ᶠ u : I in 𝓝 m, f m ≤ f u
      obtain ⟨ε, hε, hstrict⟩ := hmstrict
      apply Filter.mem_of_superset (Metric.ball_mem_nhds m hε)
      intro u hu
      by_cases hum : u = m
      · simp [hum]
      · have huR : dist (u : ℝ) (m : ℝ) < ε := by
          change dist (u : I) m < ε at hu
          have hdist : dist (u : I) m = dist (u : ℝ) (m : ℝ) := rfl
          rw [hdist] at hu
          exact hu
        exact (hstrict u huR hum).le
    refine ⟨m, ?_, hloc⟩
    have hm₁R : (x₁ : ℝ) < (m : ℝ) := by exact_mod_cast hm₁
    have hm₂R : (m : ℝ) < (x₂ : ℝ) := by exact_mod_cast hm₂
    apply Metric.mem_ball.mpr
    have hdist : dist (m : I) x = dist (m : ℝ) (x : ℝ) := rfl
    rw [hdist]
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx₁lower, hx₂upper]

/-- Almost surely the local minima of a Brownian excursion are dense in the unit interval. -/
theorem ae_dense_localMin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : LISPowerLaw.IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P, Dense {m : I | IsLocalMin (fun t : I => e ω t) m} := by
  filter_upwards [ae_volume_not_isRegularPoint he_meas he,
    ae_localMin_strict_distinct he_meas he] with ω hbad hprops
  apply dense_localMin_of_dense_regular
  · exact hprops
  · have _hvolumePos : Measure.IsOpenPosMeasure (volume : Measure I) := inferInstance
    have hae : ∀ᵐ t : I ∂(volume : Measure I), IsRegularPoint (e ω) t := by
      rw [ae_iff]
      exact hbad
    exact MeasureTheory.Measure.dense_of_ae (μ := (volume : Measure I)) hae

end LISPowerLaw.Proofs.ExcursionRegularity

end
