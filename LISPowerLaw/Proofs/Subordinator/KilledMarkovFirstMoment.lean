module

public import LISPowerLaw.Proofs.Subordinator.KilledMarkovPathMeasurable

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

theorem lintegral_path_integral_of_moments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℝ≥0 → Ω → ℝ≥0∞) (hYm : ∀ t, Measurable (Y t))
    (hYanti : ∀ᵐ ω ∂P, Antitone fun t => Y t ω)
    (m : ℝ≥0∞) (hmom : ∀ t, ∫⁻ ω, Y t ω ∂P = m ^ (t : ℝ))
    (hmle : m ≤ 1) (hmpos : 0 < m) (hmtop : m ≠ ⊤) :
    ∫⁻ ω, (∫⁻ s, Y s ω ∂lebesgueNNRealM) ∂P =
      1 / ENNReal.ofReal (-Real.log m.toReal) := by
  let Ypath : Ω → ℝ≥0 → ℝ≥0∞ := fun ω t => Y t ω
  let Z : Ω × ℝ≥0 → ℝ≥0∞ := fun p =>
    rationalRightSup (fun t => Y t p.1) p.2
  have hYpath : Measurable Ypath := measurable_pi_iff.2 hYm
  have hZmeas : Measurable Z := by
    exact measurable_rationalRightSup.comp <| Measurable.prodMk
      measurable_snd (hYpath.comp measurable_fst)
  have hZpath : Measurable (fun ω : Ω =>
      ∫⁻ s, rationalRightSup (fun t => Y t ω) s ∂lebesgueNNRealM) := by
    have hfun := measurable_rationalRightSup_integral
      (f := id) measurable_id
    exact hfun.comp hYpath
  have hpathEq : (fun ω : Ω => ∫⁻ s,
      rationalRightSup (fun t => Y t ω) s ∂lebesgueNNRealM) =ᵐ[P]
      fun ω => ∫⁻ s, Y s ω ∂lebesgueNNRealM := by
    filter_upwards [hYanti] with ω hω
    rw [lintegral_congr_ae (rationalRightSup_ae_eq hω)]
  have hswap : ∫⁻ ω, ∫⁻ s, Z (ω, s) ∂lebesgueNNRealM ∂P =
      ∫⁻ s, ∫⁻ ω, Z (ω, s) ∂P ∂lebesgueNNRealM := by
    calc
      ∫⁻ ω, ∫⁻ s, Z (ω, s) ∂lebesgueNNRealM ∂P =
          ∫⁻ p, Z p ∂P.prod lebesgueNNRealM :=
            (lintegral_prod _ hZmeas.aemeasurable).symm
      _ = ∫⁻ p : ℝ≥0 × Ω, Z p.swap ∂lebesgueNNRealM.prod P := by
            rw [← Measure.prod_swap]
            exact lintegral_map hZmeas measurable_swap
      _ = ∫⁻ s, ∫⁻ ω, Z (ω, s) ∂P ∂lebesgueNNRealM :=
            lintegral_prod _ (hZmeas.comp measurable_swap).aemeasurable
  have hfixed (s : ℝ≥0) : ∫⁻ ω, Z (ω, s) ∂P = m ^ (s : ℝ) := by
    exact lintegral_rationalRightSup_moment_ae Y hYm hYanti m hmom hmle hmpos hmtop s
  calc
    ∫⁻ ω, (∫⁻ s, Y s ω ∂lebesgueNNRealM) ∂P =
        ∫⁻ ω, ∫⁻ s, Z (ω, s) ∂lebesgueNNRealM ∂P :=
          lintegral_congr_ae hpathEq.symm
    _ = ∫⁻ s, ∫⁻ ω, Z (ω, s) ∂P ∂lebesgueNNRealM := hswap
    _ = ∫⁻ s, m ^ (s : ℝ) ∂lebesgueNNRealM := by
          apply lintegral_congr
          intro s
          exact hfixed s
    _ = 1 / ENNReal.ofReal (-Real.log m.toReal) :=
          lintegral_ennreal_rpow_lebesgueNNReal_of_le_one hmpos hmtop hmle

end LISPowerLaw.Proofs.Subordinator

end
