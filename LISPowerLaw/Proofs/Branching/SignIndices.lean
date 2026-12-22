module

public import LISPowerLaw.Frozen.D14_MinSign
public import LISPowerLaw.Frozen.D98_cellSignRelation
public import LISPowerLaw.Proofs.CellMeasurability.Minima

/-! Deterministic indexing facts for the signs attached to rational-interval minima. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Branching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open Classical
open scoped unitInterval ENNReal NNReal

/-- The least rational-interval index that certifies the sign of a specified minimum. -/
noncomputable def minSignIndex {f : I → ℝ} {s : ℕ → Sign} {m : I} {sg : Sign}
    (hm : MinSign f s m sg) : ℕ := Classical.choose hm

theorem minSignIndex_spec {f : I → ℝ} {s : ℕ → Sign} {m : I} {sg : Sign}
    (hm : MinSign f s m sg) :
    IsUniqueMinOn f (ratInterval (minSignIndex hm)).1 (ratInterval (minSignIndex hm)).2 m ∧
      (∀ i < minSignIndex hm,
        ¬ IsUniqueMinOn f (ratInterval i).1 (ratInterval i).2 m) ∧
      s (minSignIndex hm) = sg :=
  Classical.choose_spec hm

/-- A `MinSign` index is the least index of a unique-minimum interval, independently of the
sign sequence used to witness it. -/
theorem minSignIndex_eq_natFind {f : I → ℝ} {s : ℕ → Sign} {m : I} {sg : Sign}
    (hm : MinSign f s m sg)
    (hex : ∃ j, IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m) :
    minSignIndex hm = Nat.find hex := by
  have hs := minSignIndex_spec hm
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Nat.find_min hex hlt hs.1
  · exact hs.2.1 (Nat.find hex) hgt (Nat.find_spec hex)

/-- Every unique interval minimum receives a `MinSign` witness for any given sign sequence. -/
theorem exists_minSign_of_unique_interval {f : I → ℝ} {s : ℕ → Sign} {m : I}
    (hex : ∃ j, IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 m) :
    ∃ sg, MinSign f s m sg := by
  refine ⟨s (Nat.find hex), ⟨Nat.find hex, Nat.find_spec hex, ?_, rfl⟩⟩
  intro i hi hmin
  exact Nat.find_min hex hi hmin
/-- The least index witnessing a `MinSign` relation does not depend on the chosen proof. -/
theorem minSignIndex_eq_of_same_min {f : I → ℝ} {s : ℕ → Sign} {m : I} {sg tg : Sign}
    (hm : MinSign f s m sg) (hn : MinSign f s m tg) :
    minSignIndex hm = minSignIndex hn := by
  have hms := minSignIndex_spec hm
  have hns := minSignIndex_spec hn
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hns.2.1 (minSignIndex hm) hlt hms.1
  · exact hms.2.1 (minSignIndex hn) hgt hns.1
/-- A local minimum cannot carry two different signs through the `MinSign` relation. -/
theorem minSign_unique_sign {f : I → ℝ} {s : ℕ → Sign} {m : I} {sg tg : Sign}
    (hm : MinSign f s m sg) (hn : MinSign f s m tg) : sg = tg := by
  have hidx := minSignIndex_eq_of_same_min hm hn
  have hms := (minSignIndex_spec hm).2.2
  have hns := (minSignIndex_spec hn).2.2
  rw [← hidx] at hns
  exact hms.symm.trans hns

/-- Two distinct sign-decorated minima cannot have the same rational-interval index. -/
theorem minSignIndex_injective {f : I → ℝ} {s : ℕ → Sign}
    {m n : I} {sg tg : Sign}
    (hm : MinSign f s m sg) (hn : MinSign f s n tg)
    (hidx : minSignIndex hm = minSignIndex hn) : m = n := by
  have hmu := (minSignIndex_spec hm).1
  have hnu := (minSignIndex_spec hn).1
  rw [← hidx] at hnu
  rcases hmu with ⟨hma, hmb, hms⟩
  rcases hnu with ⟨hna, hnb, hns⟩
  by_contra hmn
  have hlt : f m < f n := hms n (le_of_lt hna) (le_of_lt hnb) (Ne.symm hmn)
  have hgt : f n < f m := hns m (le_of_lt hma) (le_of_lt hmb) hmn
  exact (not_lt_of_gt hgt) hlt
end LISPowerLaw.Proofs.Branching

end
