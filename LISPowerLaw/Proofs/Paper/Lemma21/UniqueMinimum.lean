module

public import LISPowerLaw.Proofs.Regularity.RationalLocalMinima
public import LISPowerLaw.Proofs.Regularity.Core

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Lemma21

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

theorem lem2_1_c_unique_minimum
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ))
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P) :
    ∀ᵐ ω ∂P, ∀ x y : I, IsRegularPoint (e ω) x → IsRegularPoint (e ω) y → x < y →
      ∃ m : I, IsUniqueMinOn (e ω) x y m ∧ ∀ᶠ u in 𝓝[≠] m, e ω m < e ω u := by
  filter_upwards [LISPowerLaw.Proofs.Regularity.ae_volume_not_isRegularPoint
      he_meas he,
    LISPowerLaw.Proofs.Regularity.ae_localMin_strict_distinct he_meas he] with ω hreg hprops
  intro x y hx hy hxy
  obtain ⟨m, hxm, hmy, hmin, hstrict⟩ :=
    LISPowerLaw.Proofs.Regularity.uniqueMin_of_isRegularPoint (e ω) hprops hxy hx hy
  refine ⟨m, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact_mod_cast hxm
  · exact_mod_cast hmy
  · intro u hxu huy
    exact hmin u (by exact_mod_cast hxu) (by exact_mod_cast huy)
  · obtain ⟨ε, hε, hlocal⟩ := hstrict
    have hball : ∀ᶠ u : I in 𝓝 m, dist (u : ℝ) (m : ℝ) < ε := by
      filter_upwards [Metric.ball_mem_nhds m hε] with u hu
      have hdist : dist (u : I) m = dist (u : ℝ) (m : ℝ) := rfl
      simpa only [Metric.mem_ball, hdist] using hu
    filter_upwards [hball.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu hne
    exact hlocal u hu hne

end LISPowerLaw.Proofs.Paper.Lemma21

end
