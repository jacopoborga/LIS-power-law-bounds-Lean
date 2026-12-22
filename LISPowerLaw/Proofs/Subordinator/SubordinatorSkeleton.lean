module

public import LISPowerLaw.Proofs.Subordinator.SubordinatorFiniteSet

import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- The rational-time skeleton is an almost-everywhere measurable random element of a product. -/
theorem IsSubordinatorLM.aemeasurable_ratSkeleton
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    (hX : IsSubordinatorLM X P ν) :
    AEMeasurable (fun (ω : Ω) (q : ℚ≥0) => X q ω) P :=
  aemeasurable_pi_iff.mpr fun q => IsSubordinatorLM.aemeasurable_eval hX q

/-- A right-continuous path is determined pointwise by its values at nonnegative rationals. -/
theorem eq_of_eq_nnrat_skeleton {x y : ℝ≥0 → ℝ}
    (hx : ∀ t, ContinuousWithinAt x (Set.Ici t) t)
    (hy : ∀ t, ContinuousWithinAt y (Set.Ici t) t)
    (hxy : ∀ q : ℚ≥0, x q = y q) : x = y := by
  funext t
  obtain ⟨q, _, hqt, hlim⟩ := Real.exists_seq_rat_strictAnti_tendsto (t : ℝ)
  have hqnonneg (n) : 0 ≤ q n := by
    exact_mod_cast (lt_of_le_of_lt t.val_nonneg (hqt n)).le
  let qpos : ℕ → ℚ≥0 := fun n => (q n).toNNRat
  let qnn : ℕ → ℝ≥0 := fun n => qpos n
  have hcoe (n) : (qnn n : ℝ) = (q n : ℝ) := by
    change NNRat.cast ((q n).toNNRat) = (q n : ℝ)
    exact_mod_cast Rat.coe_toNNRat (q n) (hqnonneg n)
  have hqreal : Tendsto (fun n => (qnn n : ℝ)) atTop (𝓝 (t : ℝ)) := by
    simpa only [hcoe] using hlim
  have hqnn : Tendsto qnn atTop (𝓝 t) := NNReal.tendsto_coe.mp hqreal
  have hqorder (n) : t ≤ qnn n := by
    apply NNReal.coe_le_coe.mp
    rw [hcoe n]
    exact (hqt n).le
  have hqwithin : Tendsto qnn atTop (𝓝[Set.Ici t] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hqnn, Filter.Eventually.of_forall hqorder⟩
  have hxlim : Tendsto x (𝓝[Set.Ici t] t) (𝓝 (x t)) := hx t
  have hylim : Tendsto y (𝓝[Set.Ici t] t) (𝓝 (y t)) := hy t
  have hxq : Tendsto (fun n => x (qnn n)) atTop (𝓝 (x t)) := by
    change Tendsto (x ∘ qnn) atTop (𝓝 (x t))
    exact hxlim.comp hqwithin
  have hyq : Tendsto (fun n => y (qnn n)) atTop (𝓝 (y t)) := by
    change Tendsto (y ∘ qnn) atTop (𝓝 (y t))
    exact hylim.comp hqwithin
  have hseq : (fun n => x (qnn n)) = fun n => y (qnn n) := by
    funext n
    exact hxy (qpos n)
  rw [hseq] at hxq
  exact tendsto_nhds_unique hxq hyq

/-- The rational-time skeleton determines a monotone right-continuous sample path. -/
theorem path_eq_of_eq_rat_skeleton {x y : ℝ≥0 → ℝ}
    (hx : ∀ t, ContinuousWithinAt x (Set.Ici t) t)
    (hy : ∀ t, ContinuousWithinAt y (Set.Ici t) t)
    (hxy : ∀ q : ℚ≥0, x q = y q) : x = y :=
  eq_of_eq_nnrat_skeleton hx hy hxy
/-- Almost-sure equality of rational skeletons gives equality of regular subordinator paths. -/
theorem IsSubordinatorLM.ae_eq_path_of_eq_rat_skeleton
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℝ≥0 → Ω → ℝ} {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    (hX : IsSubordinatorLM X P ν) (hY : IsSubordinatorLM Y P ν)
    (hXY : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, X q ω = Y q ω) :
    ∀ᵐ ω ∂P, (fun t => X t ω) = fun t => Y t ω := by
  have hXright : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => X s ω) (Set.Ici t) t := by
    filter_upwards [hX.2.1] with ω hω
    exact hω.2.2
  have hYright : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => Y s ω) (Set.Ici t) t := by
    filter_upwards [hY.2.1] with ω hω
    exact hω.2.2
  filter_upwards [hXright, hYright, hXY] with ω hXω hYω hω
  exact path_eq_of_eq_rat_skeleton hXω hYω hω
end LISPowerLaw.Proofs.Subordinator

end
