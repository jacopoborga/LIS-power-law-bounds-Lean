module

public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace LISPowerLaw.Setup

lemma indepFun_comp_fst_prod {α β X Y : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν]
    {f : α → X} {g : α → Y} (h : f ⟂ᵢ[μ] g) :
    (fun z : α × β => f z.1) ⟂ᵢ[μ.prod ν] (fun z => g z.1) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  have hst := h s t hs ht
  have hfs : (fun z : α × β => f z.1) ⁻¹' s = (f ⁻¹' s) ×ˢ (Set.univ : Set β) := by
    ext z
    simp
  have hgt : (fun z : α × β => g z.1) ⁻¹' t = (g ⁻¹' t) ×ˢ (Set.univ : Set β) := by
    ext z
    simp
  have hinter : (fun z : α × β => f z.1) ⁻¹' s ∩
      (fun z : α × β => g z.1) ⁻¹' t = (f ⁻¹' s ∩ g ⁻¹' t) ×ˢ (Set.univ : Set β) := by
    ext z
    simp
  rw [hinter, hfs, hgt, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  simp only [measure_univ, mul_one]
  exact hst

end LISPowerLaw.Setup

end
