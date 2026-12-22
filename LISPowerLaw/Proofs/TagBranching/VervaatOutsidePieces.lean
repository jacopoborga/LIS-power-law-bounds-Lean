module

public import LISPowerLaw.Proofs.TagBranching.BridgePieces

/-! Reconstruct the flattened Vervaat path outside the tagged cell from the middle bridge piece. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

/-- The middle-piece coordinate corresponding to a time on the left exterior arc. -/
noncomputable def vervaatMidLeftCoord (f : C(I, ℝ)) (y : ℝ) (v : I) : I :=
  Set.projIcc 0 1 zero_le_one
    (((firstArgmin f : ℝ) + (v : ℝ) - (fwdHit f y : ℝ)) /
      ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)))

/-- The middle-piece coordinate corresponding to a time on the right exterior arc. -/
noncomputable def vervaatMidRightCoord (f : C(I, ℝ)) (y : ℝ) (v : I) : I :=
  Set.projIcc 0 1 zero_le_one
    (((firstArgmin f : ℝ) + (v : ℝ) - 1 - (fwdHit f y : ℝ)) /
      ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)))

/-- On the left exterior arc of an active Vervaat cell, the outside path is the appropriately
rescaled middle bridge piece. -/
theorem vervaatOutside_beforeCell_eq_scaledMidPiece {f : C(I, ℝ)}
    (hend : f 0 = f 1) {y h : ℝ}
    (hlevel : h + f (firstArgmin f) = -y)
    (hmin : f (firstArgmin f) < -y)
    (hstart : -y < f 0) (hendLevel : -y < f 1)
    (hs0 : 0 < (fwdHit f y : ℝ))
    (hsτ : (fwdHit f y : ℝ) < firstArgmin f)
    (hτt : (firstArgmin f : ℝ) < bwdHit f y)
    (ht1 : (bwdHit f y : ℝ) < 1)
    (v q : I)
    (hv : (v : ℝ) ≤ (bwdHit f y : ℝ) - firstArgmin f)
    (hq : (q : ℝ) * ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) =
      (firstArgmin f : ℝ) + (v : ℝ) - (fwdHit f y : ℝ)) :
    (outside
      (⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩ : C(I, ℝ))
      (unitInterval.symm (firstArgmin f)) h).2.2 v =
      h + Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) * midPiece f y q := by
  let τ : I := firstArgmin f
  let s : I := fwdHit f y
  let t : I := bwdHit f y
  let V : C(I, ℝ) := ⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩
  let T : I := unitInterval.symm (firstArgmin f)
  obtain ⟨a, b, hcell, ha, hb⟩ :=
    vervaatCell_eq_Ioo_fwdBwdHits hend hlevel hmin hstart hendLevel hs0 hsτ hτt ht1
  have hvle : (v : ℝ) ≤ (a : ℝ) := by
    rw [ha]
    exact hv
  have hvnot : v ∉ cellOf V T h := by
    rw [hcell]
    intro hvIn
    rw [Set.mem_Ioo] at hvIn
    have hlt : (a : ℝ) < (v : ℝ) := by exact_mod_cast hvIn.1
    linarith
  have hout : (outside V T h).2.2 v = V v := by
    simp [outside, V, T, hvnot]
  have htimeLe : (firstArgmin f : ℝ) + (v : ℝ) ≤ (bwdHit f y : ℝ) := by
    linarith [hv]
  have htimeLt : (firstArgmin f : ℝ) + (v : ℝ) < 1 := lt_of_le_of_lt htimeLe ht1
  have hcyc := bridgeCyclicPoint_eq_add htimeLt
  have hxmem : (firstArgmin f : ℝ) + (v : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · nlinarith [firstArgmin f |>.property.1, v.property.1]
    · exact le_of_lt htimeLt
  have hproj : Set.projIcc 0 1 zero_le_one
      ((firstArgmin f : ℝ) + (v : ℝ)) =
        ⟨(firstArgmin f : ℝ) + (v : ℝ), hxmem⟩ :=
    Set.projIcc_of_mem zero_le_one hxmem
  have hcycV : V v = f ⟨(firstArgmin f : ℝ) + (v : ℝ), hxmem⟩ -
      f (firstArgmin f) := by
    change vervaat f v = _
    rw [vervaat_eval_eq_cyclicPoint_sub hend v, hcyc]
  have hgap : 0 < (bwdHit f y : ℝ) - fwdHit f y := by
    have hτt' : (firstArgmin f : ℝ) < (bwdHit f y : ℝ) := by exact_mod_cast hτt
    have hsτ' : (fwdHit f y : ℝ) < (firstArgmin f : ℝ) := by exact_mod_cast hsτ
    linarith
  have hinterp :
      (1 - (q : ℝ)) * (fwdHit f y : ℝ) + (q : ℝ) * (bwdHit f y : ℝ) =
        (firstArgmin f : ℝ) + (v : ℝ) := by
    have hq' := hq
    nlinarith
  have hprojMid : Set.projIcc 0 1 zero_le_one
      ((1 - (q : ℝ)) * (fwdHit f y : ℝ) + (q : ℝ) * (bwdHit f y : ℝ)) =
        ⟨(firstArgmin f : ℝ) + (v : ℝ), hxmem⟩ := by
    rw [hinterp]
    exact Set.projIcc_of_mem zero_le_one hxmem
  have hmid : Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) * midPiece f y q =
      f ⟨(firstArgmin f : ℝ) + (v : ℝ), hxmem⟩ + y := by
    rw [LISPowerLaw.Proofs.BridgeDecomp.midPiece, hprojMid]
    have hsqrt : Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 hgap)
    field_simp
  rw [hout, hcycV]
  linarith [hmid]

/-- On the right exterior arc of an active Vervaat cell, the outside path is the remaining
portion of the same rescaled middle bridge piece. -/
theorem vervaatOutside_afterCell_eq_scaledMidPiece {f : C(I, ℝ)}
    (hend : f 0 = f 1) {y h : ℝ}
    (hlevel : h + f (firstArgmin f) = -y)
    (hmin : f (firstArgmin f) < -y)
    (hstart : -y < f 0) (hendLevel : -y < f 1)
    (hs0 : 0 < (fwdHit f y : ℝ))
    (hsτ : (fwdHit f y : ℝ) < firstArgmin f)
    (hτt : (firstArgmin f : ℝ) < bwdHit f y)
    (ht1 : (bwdHit f y : ℝ) < 1)
    (v q : I)
    (hv : 1 + (fwdHit f y : ℝ) - firstArgmin f ≤ (v : ℝ))
    (hq : (q : ℝ) * ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) =
      (firstArgmin f : ℝ) + (v : ℝ) - 1 - (fwdHit f y : ℝ)) :
    (outside
      (⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩ : C(I, ℝ))
      (unitInterval.symm (firstArgmin f)) h).2.2 v =
      h + Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) * midPiece f y q := by
  let τ : I := firstArgmin f
  let s : I := fwdHit f y
  let t : I := bwdHit f y
  let V : C(I, ℝ) := ⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩
  let T : I := unitInterval.symm (firstArgmin f)
  obtain ⟨a, b, hcell, ha, hb⟩ :=
    vervaatCell_eq_Ioo_fwdBwdHits hend hlevel hmin hstart hendLevel hs0 hsτ hτt ht1
  have hvge : (b : ℝ) ≤ (v : ℝ) := by
    rw [hb]
    exact hv
  have hvnot : v ∉ cellOf V T h := by
    rw [hcell]
    intro hvIn
    rw [Set.mem_Ioo] at hvIn
    have hlt : (v : ℝ) < (b : ℝ) := by exact_mod_cast hvIn.2
    linarith
  have hout : (outside V T h).2.2 v = V v := by
    simp [outside, V, T, hvnot]
  have htimeGe : 1 ≤ (firstArgmin f : ℝ) + (v : ℝ) := by
    rw [show (b : ℝ) = 1 + (fwdHit f y : ℝ) - firstArgmin f by exact hb]
      at hvge
    linarith
  have htimeLe : (firstArgmin f : ℝ) + (v : ℝ) - 1 ≤ firstArgmin f := by
    have hv1 : (v : ℝ) ≤ 1 := v.property.2
    linarith
  have htimeLt : (firstArgmin f : ℝ) + (v : ℝ) - 1 < 1 := by
    have hτlt : (firstArgmin f : ℝ) < 1 := lt_trans hτt ht1
    linarith
  have hcyc := bridgeCyclicPoint_eq_sub_one htimeGe
  have hxmem : (firstArgmin f : ℝ) + (v : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact sub_nonneg.mpr htimeGe
    · exact le_of_lt htimeLt
  have hproj : Set.projIcc 0 1 zero_le_one
      ((firstArgmin f : ℝ) + (v : ℝ) - 1) =
        ⟨(firstArgmin f : ℝ) + (v : ℝ) - 1, hxmem⟩ :=
    Set.projIcc_of_mem zero_le_one hxmem
  have hcycV : V v = f ⟨(firstArgmin f : ℝ) + (v : ℝ) - 1, hxmem⟩ -
      f (firstArgmin f) := by
    change vervaat f v = _
    rw [vervaat_eval_eq_cyclicPoint_sub hend v, hcyc]
  have hgap : 0 < (bwdHit f y : ℝ) - (fwdHit f y : ℝ) := by
    have hτt' : (firstArgmin f : ℝ) < (bwdHit f y : ℝ) := by exact_mod_cast hτt
    have hsτ' : (fwdHit f y : ℝ) < (firstArgmin f : ℝ) := by exact_mod_cast hsτ
    linarith
  have hinterp :
      (1 - (q : ℝ)) * (fwdHit f y : ℝ) + (q : ℝ) * (bwdHit f y : ℝ) =
        (firstArgmin f : ℝ) + (v : ℝ) - 1 := by
    nlinarith [hq]
  have hprojMid : Set.projIcc 0 1 zero_le_one
      ((1 - (q : ℝ)) * (fwdHit f y : ℝ) + (q : ℝ) * (bwdHit f y : ℝ)) =
        ⟨(firstArgmin f : ℝ) + (v : ℝ) - 1, hxmem⟩ := by
    rw [hinterp]
    exact Set.projIcc_of_mem zero_le_one hxmem
  have hmid : Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) * midPiece f y q =
      f ⟨(firstArgmin f : ℝ) + (v : ℝ) - 1, hxmem⟩ + y := by
    rw [LISPowerLaw.Proofs.BridgeDecomp.midPiece, hprojMid]
    have hsqrt : Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 hgap)
    field_simp
  rw [hout, hcycV]
  linarith [hmid]

/-- The entire outside path is assembled from the middle bridge piece on the two exterior arcs
and the constant barrier on the tagged cell. -/
theorem vervaatOutside_eq_piecewise_scaledMidPiece {f : C(I, ℝ)}
    (hend : f 0 = f 1) {y h : ℝ}
    (hlevel : h + f (firstArgmin f) = -y)
    (hmin : f (firstArgmin f) < -y)
    (hstart : -y < f 0) (hendLevel : -y < f 1)
    (hs0 : 0 < (fwdHit f y : ℝ))
    (hsτ : (fwdHit f y : ℝ) < firstArgmin f)
    (hτt : (firstArgmin f : ℝ) < bwdHit f y)
    (ht1 : (bwdHit f y : ℝ) < 1) :
    ∃ a b : I,
      cellOf (⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩ : C(I, ℝ))
          (unitInterval.symm (firstArgmin f)) h = Set.Ioo a b ∧
      (a : ℝ) = (bwdHit f y : ℝ) - firstArgmin f ∧
      (b : ℝ) = 1 + (fwdHit f y : ℝ) - firstArgmin f ∧
      ∀ v : I,
        (outside
          (⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩ : C(I, ℝ))
          (unitInterval.symm (firstArgmin f)) h).2.2 v =
          if v ≤ a then h + Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) *
            midPiece f y (vervaatMidLeftCoord f y v)
          else if b ≤ v then h + Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) *
            midPiece f y (vervaatMidRightCoord f y v)
          else h := by
  classical
  let τ : I := firstArgmin f
  let s : I := fwdHit f y
  let t : I := bwdHit f y
  let V : C(I, ℝ) := ⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩
  let T : I := unitInterval.symm (firstArgmin f)
  obtain ⟨a, b, hcell, ha, hb⟩ :=
    vervaatCell_eq_Ioo_fwdBwdHits hend hlevel hmin hstart hendLevel hs0 hsτ hτt ht1
  have hgap : 0 < (bwdHit f y : ℝ) - (fwdHit f y : ℝ) := by
    have hτt' : (firstArgmin f : ℝ) < (bwdHit f y : ℝ) := by exact_mod_cast hτt
    have hsτ' : (fwdHit f y : ℝ) < (firstArgmin f : ℝ) := by exact_mod_cast hsτ
    linarith
  refine ⟨a, b, hcell, ha, hb, ?_⟩
  intro v
  by_cases hvL : v ≤ a
  · have hvL' : (v : ℝ) ≤ (a : ℝ) := by exact_mod_cast hvL
    have hvL'' : (v : ℝ) ≤ (bwdHit f y : ℝ) - firstArgmin f := by
      rw [ha] at hvL'
      exact hvL'
    have hxlo : 0 ≤ (firstArgmin f : ℝ) + (v : ℝ) - (fwdHit f y : ℝ) := by
      have hsτ' : (fwdHit f y : ℝ) < (firstArgmin f : ℝ) := by exact_mod_cast hsτ
      nlinarith [v.property.1]
    have hxhi : (firstArgmin f : ℝ) + (v : ℝ) - (fwdHit f y : ℝ) ≤
        (bwdHit f y : ℝ) - (fwdHit f y : ℝ) := by
      linarith [hvL'']
    have hratio_mem :
        (((firstArgmin f : ℝ) + (v : ℝ) - (fwdHit f y : ℝ)) /
          ((bwdHit f y : ℝ) - (fwdHit f y : ℝ))) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hxlo hgap.le, (div_le_one hgap).2 hxhi⟩
    have hcoord : (vervaatMidLeftCoord f y v : ℝ) =
        ((firstArgmin f : ℝ) + (v : ℝ) - (fwdHit f y : ℝ)) /
          ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) := by
      unfold vervaatMidLeftCoord
      exact congrArg (fun x : I => (x : ℝ))
        (Set.projIcc_of_mem zero_le_one hratio_mem)
    have hcoordmul : (vervaatMidLeftCoord f y v : ℝ) *
        ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) =
          (firstArgmin f : ℝ) + (v : ℝ) - (fwdHit f y : ℝ) := by
      rw [hcoord]
      field_simp [ne_of_gt hgap]
    have hout := vervaatOutside_beforeCell_eq_scaledMidPiece
      hend hlevel hmin hstart hendLevel hs0 hsτ hτt ht1 v
      (vervaatMidLeftCoord f y v) hvL'' hcoordmul
    simpa [V, T, hvL] using hout
  · by_cases hvR : b ≤ v
    · have hvR' : (b : ℝ) ≤ (v : ℝ) := by exact_mod_cast hvR
      have hvR'' : 1 + (fwdHit f y : ℝ) - firstArgmin f ≤ (v : ℝ) := by
        rw [hb] at hvR'
        exact hvR'
      have hxlo : 0 ≤ (firstArgmin f : ℝ) + (v : ℝ) - 1 -
          (fwdHit f y : ℝ) := by
        have := hvR''
        linarith
      have hxhi : (firstArgmin f : ℝ) + (v : ℝ) - 1 -
          (fwdHit f y : ℝ) ≤
            (bwdHit f y : ℝ) - (fwdHit f y : ℝ) := by
        have hv1 : (v : ℝ) ≤ 1 := v.property.2
        linarith
      have hratio_mem :
          (((firstArgmin f : ℝ) + (v : ℝ) - 1 - (fwdHit f y : ℝ)) /
            ((bwdHit f y : ℝ) - (fwdHit f y : ℝ))) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hxlo hgap.le, (div_le_one hgap).2 hxhi⟩
      have hcoord : (vervaatMidRightCoord f y v : ℝ) =
          ((firstArgmin f : ℝ) + (v : ℝ) - 1 - (fwdHit f y : ℝ)) /
            ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) := by
        unfold vervaatMidRightCoord
        exact congrArg (fun x : I => (x : ℝ))
          (Set.projIcc_of_mem zero_le_one hratio_mem)
      have hcoordmul : (vervaatMidRightCoord f y v : ℝ) *
          ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) =
            (firstArgmin f : ℝ) + (v : ℝ) - 1 - (fwdHit f y : ℝ) := by
        rw [hcoord]
        field_simp [ne_of_gt hgap]
      have hout := vervaatOutside_afterCell_eq_scaledMidPiece
        hend hlevel hmin hstart hendLevel hs0 hsτ hτt ht1 v
        (vervaatMidRightCoord f y v) hvR'' hcoordmul
      simpa [V, T, hvL, hvR] using hout
    · have hvL' : (a : ℝ) < (v : ℝ) := by
        exact_mod_cast (lt_of_not_ge hvL)
      have hvR' : (v : ℝ) < (b : ℝ) := by
        exact_mod_cast (lt_of_not_ge hvR)
      have hvCell : v ∈ cellOf V T h := by
        rw [hcell, Set.mem_Ioo]
        exact ⟨hvL', hvR'⟩
      change (if v ∈ cellOf V T h then h else V v) =
        if v ≤ a then _ else if b ≤ v then _ else h
      simp [hvCell, hvL, hvR]

end LISPowerLaw.Proofs.TagBranching

end
