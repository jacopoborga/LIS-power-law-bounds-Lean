module

public import LISPowerLaw.Proofs.TaggedJumps.LampertiJump
public import LISPowerLaw.Proofs.Subordinator.JumpMeasure
public import LISPowerLaw.Proofs.Regularity.Core
public import LISPowerLaw.Proofs.TaggedJumps.IndexUniqueness

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.TaggedJumps

open LISPowerLaw.Proofs.Lamperti

/-- A strict drop in tagged fragment length gives the corresponding jump atom of the
Lamperti path at the tagged clock time. -/
theorem taggedLampertiXi_pathJumpAtom
    (e : C(I, ℝ)) (t : I) (h : ℝ)
    (hF : Lamperti.IsLampertiPath (fun r => taggedFragmentLength e t r) (e t))
    (hh : 0 < h) (hH : h < e t)
    (hjump : taggedFragmentLength e t h <
      ⨅ l : Set.Iio h, taggedFragmentLength e t l) :
    let T := (taggedLampertiClock e t ⟨h, hh.le⟩).toNNReal
    ∃ j : {u : ℝ≥0 // 0 < u ∧
        Function.leftLim (fun v => (taggedLampertiXi e t v).toReal) u <
          (taggedLampertiXi e t u).toReal},
      j.1 = T ∧
        Subordinator.pathJumpAtom (fun v => (taggedLampertiXi e t v).toReal) j =
          (T, (⟨Real.log (⨅ l : Set.Iio h, taggedFragmentLength e t l) -
            Real.log (taggedFragmentLength e t h),
            sub_pos.mpr (Real.log_lt_log
              (hF.pos_of_lt hh.le hH) hjump)⟩ : Set.Ioi (0 : ℝ))) := by
  dsimp
  let T := (taggedLampertiClock e t ⟨h, hh.le⟩).toNNReal
  have hclockpos : 0 < taggedLampertiClock e t ⟨h, hh.le⟩ := by
    rw [taggedLampertiClock_eq_clockOf]
    exact Lamperti.clockOf_pos_of_pos hF hh.le hH hh
  have hclocktop : taggedLampertiClock e t ⟨h, hh.le⟩ ≠ ⊤ := by
    rw [taggedLampertiClock_eq_clockOf]
    exact Lamperti.clockOf_ne_top_of_lt hF hh.le hH
  have hTpos : 0 < T := ENNReal.toNNReal_pos (ne_of_gt hclockpos) hclocktop
  have hjumpSize := taggedLampertiXi_jumpSize_at_clock e t h hF hh hH hjump
  have hsize :
      (taggedLampertiXi e t T).toReal -
          Function.leftLim (fun v => (taggedLampertiXi e t v).toReal) T =
        Real.log (⨅ l : Set.Iio h, taggedFragmentLength e t l) -
          Real.log (taggedFragmentLength e t h) := by
    simpa [T] using hjumpSize.1
  have hstrict :
      Function.leftLim (fun v => (taggedLampertiXi e t v).toReal) T <
        (taggedLampertiXi e t T).toReal := by
    apply sub_pos.mp
    rw [hsize]
    exact hjumpSize.2
  let j : {u : ℝ≥0 // 0 < u ∧
      Function.leftLim (fun v => (taggedLampertiXi e t v).toReal) u <
        (taggedLampertiXi e t u).toReal} := ⟨T, hTpos, hstrict⟩
  refine ⟨j, rfl, ?_⟩
  unfold Subordinator.pathJumpAtom
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact hsize

/-- Each admissible tagged source atom is a path jump atom whenever the tagged fragment length is
an `IsLampertiPath`. -/
theorem taggedSource_atom_is_pathJumpAtom
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (hF : Lamperti.IsLampertiPath (fun r => taggedFragmentLength e t r) (e t))
    (x : {x : ℝ × Sign // 0 < x.1 ∧
      x.1 ∈ branchingHeights e s x.2 ∧
      0 < taggedFragmentLength e t x.1 ∧
      taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1}) :
    ∃ j : {u : ℝ≥0 // 0 < u ∧
        Function.leftLim (fun v => (taggedLampertiXi e t v).toReal) u <
          (taggedLampertiXi e t u).toReal},
      ((taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩).toNNReal,
        (⟨Real.log (taggedFragmentLengthLeft e t x.1.1) -
            Real.log (taggedFragmentLength e t x.1.1),
          sub_pos.mpr (Real.log_lt_log x.2.2.2.1 x.2.2.2.2)⟩ : Set.Ioi (0 : ℝ))) =
        Subordinator.pathJumpAtom (fun v => (taggedLampertiXi e t v).toReal) j := by
  have hH : x.1.1 < e t :=
    (hF.pos_iff x.1.1 (le_of_lt x.2.1)).1 x.2.2.2.1
  have hjump : taggedFragmentLength e t x.1.1 <
      ⨅ l : Set.Iio x.1.1, taggedFragmentLength e t l := by
    simpa [taggedFragmentLengthLeft] using x.2.2.2.2
  obtain ⟨j, _, hAtom⟩ := taggedLampertiXi_pathJumpAtom
    e t x.1.1 hF x.2.1 hH hjump
  refine ⟨j, ?_⟩
  simpa [taggedFragmentLengthLeft] using hAtom.symm

/-- Select the path jump corresponding to an admissible tagged source atom. -/
noncomputable def taggedSourceToPathJump
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (hF : Lamperti.IsLampertiPath (fun r => taggedFragmentLength e t r) (e t))
    (x : {x : ℝ × Sign // 0 < x.1 ∧
      x.1 ∈ branchingHeights e s x.2 ∧
      0 < taggedFragmentLength e t x.1 ∧
      taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1}) :
    {u : ℝ≥0 // 0 < u ∧
      Function.leftLim (fun v => (taggedLampertiXi e t v).toReal) u <
        (taggedLampertiXi e t u).toReal} :=
  Classical.choose (taggedSource_atom_is_pathJumpAtom e s t hF x)

/-- The selected jump preserves the tagged source atom. -/
theorem taggedSourceToPathJump_spec
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (hF : Lamperti.IsLampertiPath (fun r => taggedFragmentLength e t r) (e t))
    (x : {x : ℝ × Sign // 0 < x.1 ∧
      x.1 ∈ branchingHeights e s x.2 ∧
      0 < taggedFragmentLength e t x.1 ∧
      taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1}) :
    ((taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩).toNNReal,
      (⟨Real.log (taggedFragmentLengthLeft e t x.1.1) -
          Real.log (taggedFragmentLength e t x.1.1),
        sub_pos.mpr (Real.log_lt_log x.2.2.2.1 x.2.2.2.2)⟩ : Set.Ioi (0 : ℝ))) =
      Subordinator.pathJumpAtom (fun v => (taggedLampertiXi e t v).toReal)
        (taggedSourceToPathJump e s t hF x) :=
  Classical.choose_spec (taggedSource_atom_is_pathJumpAtom e s t hF x)

/-- The atom-preserving selection is injective when interior minimum heights are distinct. -/
theorem taggedSourceToPathJump_injective
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (hreg : Regularity.HasStrictDistinctInteriorLocalMinima e)
    (hF : Lamperti.IsLampertiPath (fun r => taggedFragmentLength e t r) (e t)) :
    Function.Injective (taggedSourceToPathJump e s t hF) := by
  intro x y hxy
  have htime₁ :
      (taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩).toNNReal =
        (taggedSourceToPathJump e s t hF x).1 := by
    have h := congrArg Prod.fst (taggedSourceToPathJump_spec e s t hF x)
    simpa [Subordinator.pathJumpAtom] using h
  have htime₂ :
      (taggedLampertiClock e t ⟨y.1.1, le_of_lt y.2.1⟩).toNNReal =
        (taggedSourceToPathJump e s t hF y).1 := by
    have h := congrArg Prod.fst (taggedSourceToPathJump_spec e s t hF y)
    simpa [Subordinator.pathJumpAtom] using h
  have hselectedtime := congrArg Subtype.val hxy
  have htimes :
      (taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩).toNNReal =
        (taggedLampertiClock e t ⟨y.1.1, le_of_lt y.2.1⟩).toNNReal :=
    htime₁.trans (hselectedtime.trans htime₂.symm)
  have hheight₁ : x.1.1 < e t :=
    (hF.pos_iff x.1.1 (le_of_lt x.2.1)).1 x.2.2.2.1
  have hheight₂ : y.1.1 < e t :=
    (hF.pos_iff y.1.1 (le_of_lt y.2.1)).1 y.2.2.2.1
  have hclock₁ :
      taggedLampertiClock e t ⟨x.1.1, le_of_lt x.2.1⟩ ≠ ⊤ := by
    rw [taggedLampertiClock_eq_clockOf]
    exact Lamperti.clockOf_ne_top_of_lt hF (le_of_lt x.2.1) hheight₁
  have hclock₂ :
      taggedLampertiClock e t ⟨y.1.1, le_of_lt y.2.1⟩ ≠ ⊤ := by
    rw [taggedLampertiClock_eq_clockOf]
    exact Lamperti.clockOf_ne_top_of_lt hF (le_of_lt y.2.1) hheight₂
  have hclockEq := (ENNReal.toNNReal_eq_toNNReal_iff' hclock₁ hclock₂).mp htimes
  have hclockEq' : Lamperti.clockOf (fun r => taggedFragmentLength e t r)
      ⟨x.1.1, le_of_lt x.2.1⟩ =
        Lamperti.clockOf (fun r => taggedFragmentLength e t r)
          ⟨y.1.1, le_of_lt y.2.1⟩ := by
    simpa only [taggedLampertiClock_eq_clockOf] using hclockEq
  have hheight : x.1.1 = y.1.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hstrict := Lamperti.clockOf_strict_of_lt hF
        (le_of_lt x.2.1) hlt hheight₂
      rw [hclockEq'] at hstrict
      exact (lt_irrefl _) hstrict
    · have hstrict := Lamperti.clockOf_strict_of_lt hF
        (le_of_lt y.2.1) hgt hheight₁
      rw [hclockEq'.symm] at hstrict
      exact (lt_irrefl _) hstrict
  obtain ⟨m, hmI, hmSign, hmvalue⟩ := x.2.2.1
  obtain ⟨n, hnI, hnSign, hnvalue⟩ := y.2.2.1
  have hvalue : e m = e n := by
    calc
      e m = x.1.1 := hmvalue
      _ = y.1.1 := hheight
      _ = e n := hnvalue.symm
  have hmn : m = n := minSign_eq_of_same_value e s hreg hmI hnI
    hmSign hnSign hvalue
  subst n
  have hsign : x.1.2 = y.1.2 := minSign_sign_unique hmSign hnSign
  apply Subtype.ext
  apply Prod.ext
  · exact hheight
  · exact hsign

end LISPowerLaw.Proofs.TaggedJumps

end
