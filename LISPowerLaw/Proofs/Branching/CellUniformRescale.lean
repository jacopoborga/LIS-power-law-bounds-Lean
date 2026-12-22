module

public import Mathlib

/-! Change of variables for a uniform point restricted to one deterministic interval. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Branching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- Rescaling Lebesgue measure on an interval to the unit interval contributes the interval
length. This is the deterministic one-tag ingredient for uniform rescaled positions in a cell. -/
theorem map_volume_restrict_Icc_affine_rescale {a b : ℝ} (hab : a < b) :
    ((volume : Measure ℝ).restrict (Set.Icc a b)).map (fun x => (x - a) / (b - a)) =
      ENNReal.ofReal (b - a) • (volume : Measure ℝ).restrict (Set.Icc 0 1) := by
  let L : ℝ := b - a
  let c : ℝ := L⁻¹
  let d : ℝ := -a / L
  let f : ℝ → ℝ := fun x => c * x + d
  have hL : 0 < L := by dsimp [L]; linarith
  have hc : c ≠ 0 := ne_of_gt (by dsimp [c]; positivity)
  have hfeq (x : ℝ) : f x = (x - a) / (b - a) := by
    dsimp [f, c, d, L]
    field_simp [ne_of_gt hab]
    ring
  have hf : MeasurableEmbedding f := by
    have hmul : MeasurableEmbedding (fun x : ℝ => c * x) :=
      (Homeomorph.mulLeft₀ c hc).isClosedEmbedding.measurableEmbedding
    have hadd : MeasurableEmbedding (fun x : ℝ => x + d) :=
      (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
    convert hadd.comp hmul using 1
    funext x
    rfl
  have hpre : f ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc a b := by
    ext x
    rw [Set.mem_preimage, Set.mem_Icc, Set.mem_Icc, hfeq]
    constructor
    · rintro ⟨hx0, hx1⟩
      constructor
      · have hnum : 0 ≤ x - a := by
          rcases (div_nonneg_iff).mp hx0 with hpos | hneg
          · exact hpos.1
          · exact False.elim (not_le_of_gt hL hneg.2)
        linarith
      · have := (div_le_iff₀ hL).mp hx1
        dsimp [L] at this
        linarith
    · rintro ⟨hax, hxb⟩
      constructor
      · apply (div_nonneg_iff).mpr
        left
        constructor
        · linarith
        · exact le_of_lt hL
      · apply (div_le_iff₀ hL).mpr
        dsimp [L]
        linarith
  have hmap : (volume : Measure ℝ).map f = ENNReal.ofReal L • volume := by
    have hm : Measurable (fun x : ℝ => c * x) := by fun_prop
    have hd : Measurable (fun x : ℝ => x + d) := by fun_prop
    calc
      volume.map f = volume.map ((fun x : ℝ => x + d) ∘ (fun x => c * x)) := by
        congr 1
      _ = (volume.map (fun x : ℝ => c * x)).map (fun x => x + d) := by
        rw [← Measure.map_map hd hm]
      _ = (ENNReal.ofReal |c⁻¹| • volume).map (fun x => x + d) := by
        rw [Real.map_volume_mul_left hc]
      _ = ENNReal.ofReal |c⁻¹| • ((volume : Measure ℝ).map fun x => x + d) := by
        rw [Measure.map_smul (ENNReal.ofReal |c⁻¹|) hd.aemeasurable]
      _ = ENNReal.ofReal L • volume := by
        rw [MeasureTheory.map_add_right_eq_self volume d]
        have hcInv : c⁻¹ = L := by simp [c]
        rw [hcInv, abs_of_pos hL]
  have hfun : (fun x : ℝ => (x - a) / (b - a)) = f := by
    funext x
    exact (hfeq x).symm
  calc
    ((volume : Measure ℝ).restrict (Set.Icc a b)).map
        (fun x : ℝ => (x - a) / (b - a)) =
        ((volume : Measure ℝ).restrict (Set.Icc a b)).map f := by rw [hfun]
    _ =
        ((volume : Measure ℝ).map f).restrict (Set.Icc 0 1) := by
          rw [hf.restrict_map, hpre]
    _ = ENNReal.ofReal L • ((volume : Measure ℝ).restrict (Set.Icc 0 1)) := by
          rw [hmap, Measure.restrict_smul]
    _ = ENNReal.ofReal (b - a) • ((volume : Measure ℝ).restrict (Set.Icc 0 1)) := by
          rfl
end LISPowerLaw.Proofs.Branching

end
