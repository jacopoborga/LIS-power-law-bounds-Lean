module

public import Mathlib

@[expose] public section

namespace LISPowerLaw.Proofs.Assembly

open MeasureTheory Filter Topology

theorem tendsto_ennreal_eventually_lt_one_third {f : ℕ → ENNReal}
    (hf : Tendsto f atTop (𝓝 0)) : ∀ᶠ n in atTop, f n < (1 / 3 : ENNReal) := by
  exact hf.eventually (Iio_mem_nhds (by norm_num : (0 : ENNReal) < 1 / 3))

theorem measure_inter_pos_of_compl_small {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A B : Set Ω)
    (hA : P Aᶜ < (1 / 3 : ENNReal)) (hB : P Bᶜ < (1 / 3 : ENNReal)) :
    0 < P (A ∩ B) := by
  have hcover : Set.univ ⊆ (A ∩ B) ∪ Aᶜ ∪ Bᶜ := by
    intro x _
    by_cases hAx : x ∈ A <;> by_cases hBx : x ∈ B <;> simp [hAx, hBx]
  have hmeasure := calc
      P Set.univ ≤ P ((A ∩ B) ∪ Aᶜ ∪ Bᶜ) := measure_mono hcover
      _ ≤ P ((A ∩ B) ∪ Aᶜ) + P Bᶜ := measure_union_le _ _
      _ ≤ (P (A ∩ B) + P Aᶜ) + P Bᶜ := by
        exact add_le_add (measure_union_le (μ := P) (A ∩ B) Aᶜ) le_rfl
  have hthird : (1 / 3 : ENNReal) < 1 / 2 := by norm_num [div_eq_mul_inv]
  have hsum : P Aᶜ + P Bᶜ < 1 := calc
    P Aᶜ + P Bᶜ < (1 / 3 : ENNReal) + (1 / 3 : ENNReal) :=
      ENNReal.add_lt_add_of_le_of_lt (measure_ne_top P Aᶜ) hA.le hB
    _ < (1 / 2 : ENNReal) + (1 / 2 : ENNReal) :=
      ENNReal.add_lt_add_of_le_of_lt (by norm_num) hthird.le hthird
    _ = 1 := calc
      (1 / 2 : ENNReal) + (1 / 2 : ENNReal) = (1 + 1) / 2 :=
        ENNReal.div_add_div_same
      _ = 2 / 2 := by norm_num
      _ = 1 := ENNReal.div_self (by norm_num) (by norm_num)
  by_contra hpos
  have hzero : P (A ∩ B) = 0 := le_antisymm (not_lt.mp hpos) bot_le
  have hle : 1 ≤ P Aᶜ + P Bᶜ := by
    simpa [measure_univ, hzero] using hmeasure
  exact (not_lt_of_ge hle) hsum

theorem tendsto_measure_union_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : ℕ → Set Ω)
    (hA : Tendsto (fun n => P (A n)) atTop (𝓝 0))
    (hB : Tendsto (fun n => P (B n)) atTop (𝓝 0)) :
    Tendsto (fun n => P (A n ∪ B n)) atTop (𝓝 0) := by
  have hadd : Tendsto (fun n => P (A n) + P (B n)) atTop (𝓝 0) := by
    simpa using hA.add hB
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
    (fun _ => bot_le) (fun n => measure_union_le _ _)

theorem tendsto_measure_compl_inter_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : ℕ → Set Ω)
    (hA : Tendsto (fun n => P (A n)ᶜ) atTop (𝓝 0))
    (hB : Tendsto (fun n => P (B n)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun n => P (A n ∩ B n)ᶜ) atTop (𝓝 0) := by
  simpa only [Set.compl_inter] using
    tendsto_measure_union_zero P (fun n => (A n)ᶜ) (fun n => (B n)ᶜ) hA hB

end LISPowerLaw.Proofs.Assembly

end
