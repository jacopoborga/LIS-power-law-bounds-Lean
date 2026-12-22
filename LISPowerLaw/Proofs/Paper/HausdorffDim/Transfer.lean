module

public import Mathlib

/-! Almost-sure transfer by compact approximation on continuous path space. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.HausdorffDim

open LISPowerLaw MeasureTheory ProbabilityTheory Filter Topology Set
open scoped unitInterval ENNReal NNReal

noncomputable section

/-- An almost-sure implication may be pushed through a Borel map on path
space even if the target property has not been proved measurable. Approximate
the graph above a conull Borel set from inside by compact sets. -/
theorem ae_map_path {μ : Measure C(I, ℝ)} [IsFiniteMeasure μ]
    {F : C(I, ℝ) → C(I, ℝ)} (hF : Measurable F) {p : C(I, ℝ) → Prop}
    (hp : ∀ᵐ f ∂μ, p (F f)) : ∀ᵐ g ∂μ.map F, p g := by
  let G := fun f => (f, F f)
  have hG : Measurable G := measurable_id.prodMk hF
  let ν := μ.map G
  let B := {g | ¬ p g}
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  let S : Set (C(I, ℝ) × C(I, ℝ)) := {z | z.1 ∉ N ∧ F z.1 = z.2}
  have hS : MeasurableSet S :=
    (hNm.compl.preimage measurable_fst).inter (measurableSet_eq_fun (hF.comp measurable_fst)
      measurable_snd)
  have hfull : ∀ᵐ z ∂ν, z ∈ S := by
    refine (ae_map_iff hG.aemeasurable hS).mpr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN0] with f hf
    exact ⟨hf, rfl⟩
  rw [ae_iff]
  change μ.map F B = 0
  by_contra h
  obtain ⟨K,hKS,hK,hsmall⟩ := hS.exists_isCompact_sdiff_lt (measure_ne_top ν S) h
  have hm := (hK.image continuous_snd).isClosed.measurableSet
  have hs : B ⊆ (Prod.snd '' K)ᶜ := by
    rintro g hg ⟨z,hz,rfl⟩
    exact (hKS hz).1 (hN (show ¬p (F z.1) by rw [(hKS hz).2]; exact hg))
  have he : μ.map F = ν.map Prod.snd := (Measure.map_map measurable_snd hG).symm
  apply hsmall.not_ge
  refine (measure_mono hs).trans ?_
  rw [he, Measure.map_apply measurable_snd hm.compl]
  apply measure_mono_ae
  filter_upwards [hfull] with z hz hnot
  exact ⟨hz, fun hzk => hnot ⟨z,hzk,rfl⟩⟩

end

end LISPowerLaw.Proofs.Paper.HausdorffDim

end
