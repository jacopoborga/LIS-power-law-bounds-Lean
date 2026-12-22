module

public import LISPowerLaw.Proofs.Lamperti.PathBasics
public import LISPowerLaw.Proofs.Lamperti.XiOfLamperti
public import LISPowerLaw.Proofs.Lamperti.XiOfIntegral
public import LISPowerLaw.Proofs.Lamperti.XiOfConcat

@[expose] public section

namespace LISPowerLaw.Proofs.Lamperti

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {F G : ℝ → ℝ} {H H' : ℝ}

theorem xiOf_concat (hF : IsLampertiPath F H) (hG : IsLampertiPath G H') (u : ℝ≥0)
    (hu : xiOf F u ≠ ⊤)
    (hscale : ∀ r, 0 ≤ r →
      F (sInf {h : ℝ | ∃ hh : 0 ≤ h, (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩} + r) =
        F (sInf {h : ℝ | ∃ hh : 0 ≤ h, (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩}) *
          G (r / Real.sqrt (F (sInf {h : ℝ | ∃ hh : 0 ≤ h, (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩})))) :
    ∀ v : ℝ≥0, xiOf F (u + v) = xiOf F u + xiOf G v := by
  intro v
  by_cases hv : xiOf G v = ⊤
  · rw [hv, EReal.add_top_of_ne_bot
      (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (xiOf_nonneg hF u)))]
    exact xiOf_concat_top hF hG u v hu hv hscale
  · exact xiOf_concat_finite hF hG u v hu hv hscale

end LISPowerLaw.Proofs.Lamperti

end
