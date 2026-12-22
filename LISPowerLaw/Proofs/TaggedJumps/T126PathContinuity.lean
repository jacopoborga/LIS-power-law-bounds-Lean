module

public import LISPowerLaw.Proofs.PoissonTime.Slab

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedJumps

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- A monotone real path agrees with its left limit outside a Lebesgue-null set. -/
theorem monotone_leftLim_eq_ae_lebesgueNNRealM (x : ℝ≥0 → ℝ) (hx : Monotone x) :
    Function.leftLim x =ᵐ[lebesgueNNRealM] x := by
  have hbad : {t : ℝ≥0 | Function.leftLim x t ≠ x t}.Countable := by
    apply (hx.countable_not_continuousAt).mono
    intro t ht hcont
    apply ht
    have hfilter : 𝓝[Set.Iic t] t ≤ 𝓝[Set.univ] t :=
      nhdsWithin_mono t (show Set.Iic t ⊆ Set.univ from Set.subset_univ _)
    exact ContinuousWithinAt.leftLim_eq (hcont.continuousWithinAt.mono_left hfilter)
  apply MeasureTheory.ae_iff.mpr
  rw [show lebesgueNNRealM = (volume : Measure ℝ).comap NNReal.toReal by rfl]
  rw [MeasureTheory.Measure.comap_apply NNReal.toReal
    LISPowerLaw.Proofs.PoissonTime.nnreal_toReal_measurableEmbedding_time.injective
    LISPowerLaw.Proofs.PoissonTime.nnreal_toReal_measurableEmbedding_time.measurableSet_image'
    _ hbad.measurableSet]
  exact hbad.image NNReal.toReal |>.measure_zero (volume : Measure ℝ)

end LISPowerLaw.Proofs.TaggedJumps

end
