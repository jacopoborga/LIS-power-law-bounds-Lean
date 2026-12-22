module

public import LISPowerLaw.Proofs.LowerBoundCells.Regularity
public import LISPowerLaw.Proofs.LowerBoundCells.T162

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Lemma21

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

theorem lem2_1_b_unequal_durations
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P, ∀ m : I, ∀ hm : m ∈ Set.Ioo (0 : I) 1 ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → e ω m ≤ e ω x,
      volume (splitCell (e ω) m hm ∩ Set.Iio m) ≠
        volume (splitCell (e ω) m hm ∩ Set.Ioi m) := by
  filter_upwards [LISPowerLaw.Proofs.LowerBoundCells.ae_regularPathBundle e he_meas he]
    with ω hpath
  intro m hm
  rcases hpath with ⟨hstrict, hno, _hdense, hpos, hzero, htail⟩
  rcases htail with ⟨hone, _hlevel⟩
  have h0 : e ω 0 < e ω m := by rw [hzero]; exact hpos m hm.1.1 hm.1.2
  have h1 : e ω 1 < e ω m := by rw [hone]; exact hpos m hm.1.1 hm.1.2
  have hmin : IsLocalMin (fun t : I => e ω t) m := by
    change ∀ᶠ t : I in 𝓝 m, e ω m ≤ e ω t
    obtain ⟨ε, hε, hlocal⟩ := hm.2
    filter_upwards [Metric.ball_mem_nhds m hε] with t ht
    have ht' : dist (t : I) m < ε := Metric.mem_ball.mp ht
    have hdist : dist (t : I) m = dist (t : ℝ) (m : ℝ) := rfl
    rw [hdist, Real.dist_eq] at ht'
    exact hlocal t ht'
  have hcell := LISPowerLaw.Proofs.LowerBoundCells.splitCell_eq_Ioo_excursionBoundaries
    (e ω) hm h0 h1
  have hleft := LISPowerLaw.Proofs.ExcursionRegularity.excursionLeftBoundary_lt_of_localMin
    (e ω) m ⟨0, le_of_lt hm.1.1, by simpa using h0⟩ hmin
  have hright := LISPowerLaw.Proofs.ExcursionRegularity.m_lt_excursionRightBoundary_of_localMin
    (e ω) m ⟨1, le_of_lt hm.1.2, by simpa using h1⟩ hmin
  have hno' := LISPowerLaw.Proofs.LowerBoundCells.noEqualSplit_asymmetricDurations
    (e ω) hno hm.1.1 hm.1.2 hmin
  intro heq
  have hleftCell : splitCell (e ω) m hm ∩ Set.Iio m =
      Set.Ioo (LISPowerLaw.Proofs.ExcursionRegularity.excursionLeftBoundary (e ω) m) m := by
    rw [hcell]
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
    constructor
    · rintro ⟨⟨hlt, htm⟩, htm'⟩
      exact ⟨hlt, htm'⟩
    · rintro ⟨hlt, htm⟩
      exact ⟨⟨hlt, htm.trans hright⟩, htm⟩
  have hrightCell : splitCell (e ω) m hm ∩ Set.Ioi m =
      Set.Ioo m (LISPowerLaw.Proofs.ExcursionRegularity.excursionRightBoundary (e ω) m) := by
    rw [hcell]
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨⟨htl, htr⟩, hmt⟩
      exact ⟨hmt, htr⟩
    · rintro ⟨hmt, htr⟩
      exact ⟨⟨hleft.trans hmt, htr⟩, hmt⟩
  rw [hleftCell, hrightCell, unitInterval.volume_Ioo, unitInterval.volume_Ioo] at heq
  have hdiffENN : ENNReal.ofReal ((m : ℝ) - (LISPowerLaw.Proofs.ExcursionRegularity.excursionLeftBoundary
      (e ω) m : ℝ)) = ENNReal.ofReal ((LISPowerLaw.Proofs.ExcursionRegularity.excursionRightBoundary
      (e ω) m : ℝ) - (m : ℝ)) := heq
  have hdiff : (m : ℝ) - (LISPowerLaw.Proofs.ExcursionRegularity.excursionLeftBoundary
      (e ω) m : ℝ) =
    (LISPowerLaw.Proofs.ExcursionRegularity.excursionRightBoundary (e ω) m : ℝ) - (m : ℝ) := by
    apply congrArg ENNReal.toReal at hdiffENN
    rw [ENNReal.toReal_ofReal (le_of_lt (sub_pos.mpr hleft)),
      ENNReal.toReal_ofReal (le_of_lt (sub_pos.mpr hright))] at hdiffENN
    exact hdiffENN
  rcases hno' with hlt | hgt <;> linarith

end LISPowerLaw.Proofs.Paper.Lemma21

end
