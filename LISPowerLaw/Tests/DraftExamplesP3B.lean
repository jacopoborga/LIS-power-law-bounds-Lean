module

public import Mathlib
public import LISPowerLaw.Frozen.D113_positiveSplitSiblingPiece
public import LISPowerLaw.Frozen.D193_IsSubordinatorWithDriftAndLevyMeasure
public import LISPowerLaw.Frozen.D194_IsNonArithmeticLevyPair
public import LISPowerLaw.Frozen.D195_NotDiscardedAbove

/-! The draft's `example`s (dropped from the frozen split), each in its original context. -/

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

example {Ω : Type*} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (ν : Measure (Set.Ioi (0 : ℝ))) :
    IsSubordinatorWithDriftAndLevyMeasure X P 0 ν ↔ IsSubordinatorWithLevyMeasure X P ν := by
  simp only [IsSubordinatorWithDriftAndLevyMeasure, HasStatIndepIncrements,
    IsSubordinatorWithLevyMeasure, NNReal.coe_zero, zero_mul, zero_add, and_assoc]

-- SANITY: the deterministic path d·t with no jumps has exactly drift d.

end LISPowerLaw

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

example (d d' : ℝ≥0) :
    IsSubordinatorWithDriftAndLevyMeasure (fun t _ => (d : ℝ) * t)
      (Measure.dirac ()) d' 0 ↔ d' = d := by
  constructor
  · intro h
    have h1 := (h.2.2.2 1 1 zero_le_one).2.2
    simpa using h1.symm
  rintro rfl
  refine ⟨inferInstance, ae_of_all _ fun _ => ⟨by simp, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact fun _ _ h => mul_le_mul_of_nonneg_left h d'.val_nonneg
  · intro t
    exact (continuous_const.mul NNReal.continuous_coe).continuousWithinAt
  · intro s t
    refine ⟨aemeasurable_const, ?_⟩
    simp [mul_add]
  · intro n s t _ _
    classical
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    simp [Set.indicator, Finset.prod_boole]
  · intro t q _
    refine ⟨integrable_const _, integrable_zero_measure, ?_⟩
    rw [integral_dirac, integral_zero_measure]
    congr 1
    ring

end LISPowerLaw

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

example (d : ℝ≥0) :
    IsNonArithmeticLevyPair d (Measure.dirac (⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ))) ↔ 0 < d := by
  refine ⟨?_, Or.inl⟩
  rintro (hd | hinf | hlat)
  · exact hd
  · simp at hinf
  · exfalso
    apply hlat 1 zero_lt_one
    rw [Measure.dirac_apply, Set.indicator_of_notMem]
    exact fun hmem => hmem 1 (by simp)

-- SANITY: infinite mass at 1 is lattice-carried but fails the finite-activity test.

end LISPowerLaw

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

example :
    IsNonArithmeticLevyPair 0
      ((⊤ : ℝ≥0∞) • Measure.dirac (⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ))) := by
  exact Or.inr (Or.inl (by simp))

end LISPowerLaw

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

example (e : C(I, ℝ)) (η : I → Set I) (t : I) (ε : Set.Ioo (0 : ℝ) 1) :
    NotDiscardedAbove e (fun _ => Sign.plus) η t ε := by
  rintro m _ ⟨j, _, _, hj⟩
  cases hj

-- SANITY: discard the left half at the negative minimum of |x − 1/2|.

end LISPowerLaw

namespace LISPowerLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal

example :
    let m : I := ⟨1 / 2, by constructor <;> norm_num⟩
    let t : I := ⟨1 / 4, by constructor <;> norm_num⟩
    let e : C(I, ℝ) := ⟨fun x => |(x : ℝ) - m|, by fun_prop⟩
    ∃ η, IsDiscardingRule e (fun _ => Sign.minus) η ∧
      ¬ NotDiscardedAbove e (fun _ => Sign.minus) η t
        ⟨1 / 2, by constructor <;> norm_num⟩ := by
  classical
  intro m t e
  refine ⟨fun u => interior (⋂ l ∈ Set.Iio (e u), taggedCell e u l) ∩ Set.Iio u,
    fun _ _ _ => Or.inl rfl, ?_⟩
  intro h
  have hm : m ∈ Set.Ioo (0 : I) 1 := by
    change (0 : ℝ) < 1 / 2 ∧ (1 : ℝ) / 2 < 1
    norm_num
  have ht : t ∈ Set.Ioo (0 : I) m := by
    change (0 : ℝ) < 1 / 4 ∧ (1 : ℝ) / 4 < 1 / 2
    norm_num
  have hmin : ∀ u : I, u ≠ m → e m < e u := by
    intro u hu
    change |(m : ℝ) - m| < |(u : ℝ) - m|
    rw [sub_self, abs_zero]
    exact abs_pos.mpr (sub_ne_zero.mpr (fun h => hu (Subtype.ext h)))
  have hex : ∃ j, IsUniqueMinOn e (ratInterval j).1 (ratInterval j).2 m := by
    obtain ⟨j, hj⟩ : ∃ j, ratInterval j = (0, 1) :=
      ⟨_, Denumerable.ofNat_encode (α := ℚ × ℚ) (0, 1)⟩
    refine ⟨j, ?_⟩
    rw [hj]
    simpa using (show IsUniqueMinOn e 0 1 m from ⟨hm.1, hm.2, fun u _ _ => hmin u⟩)
  have hsg : MinSign e (fun _ => Sign.minus) m Sign.minus :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ hi => Nat.find_min hex hi, rfl⟩
  have hparent : t ∈ splitCell e m (minSign_splitCellWitness e _ m _ hm hsg) := by
    apply mem_interior_iff_mem_nhds.mpr
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨ht.1, ht.2.trans hm.2⟩) ?_
    intro u hu
    refine Set.mem_iInter₂.mpr fun l hl =>
      isPreconnected_Ioo.subset_connectedComponentIn hm ?_ hu
    intro v hv
    refine ⟨hv, lt_of_lt_of_le hl ?_⟩
    change |(m : ℝ) - m| ≤ |(v : ℝ) - m|
    rw [sub_self, abs_zero]
    exact abs_nonneg _
  have hsub : Set.Ioo (0 : I) m ⊆ taggedCell e t (e m) := by
    apply isPreconnected_Ioo.subset_connectedComponentIn ht
    intro v hv
    exact ⟨⟨hv.1, hv.2.trans hm.2⟩, hmin v hv.2.ne⟩
  have hvol := ENNReal.toReal_mono (measure_ne_top volume _) (measure_mono hsub)
  rw [unitInterval.volume_Ioo, show ((0 : I) : ℝ) = 0 from rfl, sub_zero,
    ENNReal.toReal_ofReal m.property.1] at hvol
  exact h m hm hsg hparent hvol ⟨hparent, ht.2⟩

end LISPowerLaw

