module

public import LISPowerLaw.Proofs.Subordinator.JumpMeasurePoissonPath

/-!
For a locally summable collection of marks, take the left limit by continuity from
below of the weighted measure. Its time slices then identify the jump sizes.
Reindex by the positive jump times when the atom times are distinct.
-/

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- The jump of a cumulative integral is the integral over the corresponding time slice. -/
theorem jumpSize_eq_timeSlice (μ : Measure (ℝ≥0 × Set.Ioi (0 : ℝ)))
    (x : ℝ≥0 → ℝ) (hx : Monotone x)
    (hfin : ∀ t : ℝ≥0, ∫⁻ z in {z | z.1 ≤ t}, ENNReal.ofReal (z.2 : ℝ) ∂μ ≠ ∞)
    (hval : ∀ t : ℝ≥0, x t =
      (∫⁻ z in {z | z.1 ≤ t}, ENNReal.ofReal (z.2 : ℝ) ∂μ).toReal)
    {t : ℝ≥0} (ht : 0 < t) :
    x t - Function.leftLim x t =
      (∫⁻ z in {z | z.1 = t}, ENNReal.ofReal (z.2 : ℝ) ∂μ).toReal := by
  let m := μ.withDensity (fun z => ENNReal.ofReal (z.2 : ℝ))
  let S (u : ℝ≥0) := {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 ≤ u}
  let L := {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 < t}
  let D := {z : ℝ≥0 × Set.Ioi (0 : ℝ) | z.1 = t}
  have hS (u) : MeasurableSet (S u) := measurableSet_le measurable_fst measurable_const
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_const
  have hm (u) : x u = (m (S u)).toReal := by
    rw [withDensity_apply _ (hS u)]
    exact hval u
  have hf : m (S t) ≠ ∞ := by
    rw [withDensity_apply _ (hS t)]
    exact hfin t
  have hLfin : m L ≠ ∞ := ne_top_of_le_ne_top hf (measure_mono fun _ h => LT.lt.le h)
  have hDfin : m D ≠ ∞ := ne_top_of_le_ne_top hf (measure_mono fun z h => (show z.1 = t from h).le)
  obtain ⟨q, hmono, hqt, hq⟩ := exists_seq_strictMono_tendsto' (α := ℝ≥0) ht
  have hleft : Tendsto (fun n => x (q n)) atTop (𝓝 (Function.leftLim x t)) :=
    (hx.tendsto_leftLim t).comp (tendsto_nhdsWithin_iff.mpr
      ⟨hq, Eventually.of_forall fun n => (hqt n).2⟩)
  have hunion : (⋃ n, S (q n)) = L := by
    ext z
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact lt_of_le_of_lt hn (hqt n).2
    · intro hz
      obtain ⟨n, hn⟩ := (hq.eventually (Ioi_mem_nhds (show z.1 < t from hz))).exists
      exact ⟨n, hn.le⟩
  have hlim : Tendsto (fun n => m (S (q n))) atTop (𝓝 (m L)) := by
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop (fun i j hij _ hz => le_trans hz (hmono.monotone hij))
  have heq : Function.leftLim x t = (m L).toReal := by
    simp_rw [hm] at hleft
    exact tendsto_nhds_unique hleft ((ENNReal.continuousAt_toReal hLfin).tendsto.comp hlim)
  have hsplit : S t = L ∪ D := by
    ext z
    exact le_iff_lt_or_eq (a := z.1) (b := t)
  have hd : Disjoint L D := Set.disjoint_left.mpr fun z h e => (ne_of_lt (show z.1 < t from h)) e
  rw [hm, heq, hsplit, measure_union hd hD, ENNReal.toReal_add hLfin hDfin,
    add_sub_cancel_left, withDensity_apply _ hD]

/-- With distinct positive times, even a countable collection of marks is recovered
from its locally finite cumulative size integral. -/
theorem pathJumpMeasure_eq_sum_dirac {ι : Type*} [Countable ι]
    (a : ι → ℝ≥0 × Set.Ioi (0 : ℝ)) (hpos : ∀ i, 0 < (a i).1)
    (hinj : Function.Injective fun i => (a i).1)
    (μ : Measure (ℝ≥0 × Set.Ioi (0 : ℝ))) (hμ : μ = Measure.sum fun i => Measure.dirac (a i))
    (x : ℝ≥0 → ℝ) (hx : Monotone x)
    (hfin : ∀ t : ℝ≥0, ∫⁻ z in {z | z.1 ≤ t}, ENNReal.ofReal (z.2 : ℝ) ∂μ ≠ ∞)
    (hval : ∀ t : ℝ≥0, x t =
      (∫⁻ z in {z | z.1 ≤ t}, ENNReal.ofReal (z.2 : ℝ) ∂μ).toReal) :
    pathJumpMeasure x = μ := by
  have hslice (t : ℝ≥0) (ht : 0 < t) :
      x t - Function.leftLim x t =
        (∑' i, if (a i).1 = t then ENNReal.ofReal ((a i).2 : ℝ) else 0).toReal := by
    rw [jumpSize_eq_timeSlice μ x hx hfin hval ht, hμ,
      ← lintegral_indicator (measurableSet_eq_fun measurable_fst measurable_const),
      lintegral_sum_measure]
    congr 1
    apply tsum_congr
    intro i
    rw [lintegral_dirac]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have hsize (i : ι) : x (a i).1 - Function.leftLim x (a i).1 = ((a i).2 : ℝ) := by
    rw [hslice _ (hpos i), tsum_eq_single i]
    · simp [ENNReal.toReal_ofReal (a i).2.property.le]
    · intro j hji
      exact ite_eq_right (fun h => hji (hinj h))
  let J := {t : ℝ≥0 // 0 < t ∧ Function.leftLim x t < x t}
  let e : ι → J := fun i =>
    ⟨(a i).1, hpos i, sub_pos.mp ((a i).2.property.trans_eq (hsize i).symm)⟩
  have he : Function.Bijective e := by
    refine ⟨fun i j hij => hinj (congrArg Subtype.val hij), ?_⟩
    intro s
    by_contra h
    have hzero : (∑' i, if (a i).1 = s.1 then ENNReal.ofReal ((a i).2 : ℝ) else 0) = 0 := by
      rw [tsum_eq_zero_iff]
      intro i
      exact ite_eq_right (fun hi => h ⟨i, Subtype.ext hi⟩)
    have hbad := hslice s.1 s.2.1
    rw [hzero, ENNReal.toReal_zero] at hbad
    exact (sub_pos.mpr s.2.2).ne' hbad
  rw [hμ, pathJumpMeasure, ← Measure.sum_comp_equiv (Equiv.ofBijective e he)]
  apply congrArg Measure.sum
  funext i
  exact congrArg Measure.dirac (Prod.ext rfl (Subtype.ext (hsize i)))

end LISPowerLaw.Proofs.Subordinator

end
