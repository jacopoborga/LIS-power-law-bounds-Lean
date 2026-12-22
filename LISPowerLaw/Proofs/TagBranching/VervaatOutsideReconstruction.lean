module

public import LISPowerLaw.Proofs.TagBranching.VervaatOutsideCenteredMiddle
public import LISPowerLaw.Proofs.TagBranching.BridgeLevelCellEndpointsFromMiddle
public import LISPowerLaw.Proofs.Brownian.FirstArgminMeasurable

/-! A deterministic reconstruction map for Vervaat outside data. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

/-- Reconstruct outside data from the retained-interval length and its normalized continuous
middle path. The minimum location gives the cell endpoints; the centered path gives its values. -/
noncomputable def centeredMiddleOutsideData (d : ℝ) (M : C(I, ℝ)) :
    ℝ × ℝ × (I → ℝ) :=
  let q : I := firstArgmin M
  let left : ℝ := (1 - (q : ℝ)) * d
  let right : ℝ := 1 - (q : ℝ) * d
  (left, right, fun v =>
    if (v : ℝ) ≤ left then
      Real.sqrt d * (M (Set.projIcc 0 1 zero_le_one
        ((q : ℝ) + (v : ℝ) / d)) - M q)
    else if right ≤ (v : ℝ) then
      Real.sqrt d * (M (Set.projIcc 0 1 zero_le_one
        ((q : ℝ) + ((v : ℝ) - 1) / d)) - M q)
    else -Real.sqrt d * M q)

/-- At a live Vervaat level, the outside data are exactly the deterministic reconstruction from
the retained interval length and normalized middle path. -/
theorem vervaatOutside_eq_centeredMiddleOutsideData {f : C(I, ℝ)}
    (hend : f 0 = f 1) {y h : ℝ}
    (hlevel : h + f (firstArgmin f) = -y)
    (hmin : f (firstArgmin f) < -y)
    (hstart : -y < f 0) (hendLevel : -y < f 1)
    (hs0 : 0 < (fwdHit f y : ℝ))
    (hsτ : (fwdHit f y : ℝ) < firstArgmin f)
    (hτt : (firstArgmin f : ℝ) < bwdHit f y)
    (ht1 : (bwdHit f y : ℝ) < 1)
    (hgap : fwdHit f y < bwdHit f y)
    (hunique : ∀ s : I, (∀ u : I, f s ≤ f u) → s = firstArgmin f) :
    outside
      (⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩ : C(I, ℝ))
      (unitInterval.symm (firstArgmin f)) h =
    centeredMiddleOutsideData
      ((bwdHit f y : ℝ) - (fwdHit f y : ℝ))
      ⟨midPiece f y, continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩ := by
  let V : C(I, ℝ) := ⟨vervaat f, LISPowerLaw.Brownian.continuous_vervaat f hend⟩
  let T : I := unitInterval.symm (firstArgmin f)
  let M : C(I, ℝ) := ⟨midPiece f y, continuous_midPiece_of_fwdHit_lt_bwdHit hgap⟩
  let d : ℝ := (bwdHit f y : ℝ) - (fwdHit f y : ℝ)
  let q : I := firstArgmin M
  let leftR : ℝ := (1 - (q : ℝ)) * d
  let rightR : ℝ := 1 - (q : ℝ) * d
  obtain ⟨a, b, hcell, ha, hb, hpath⟩ := vervaatOutside_eq_centered_middlePiece
    hend hlevel hmin hstart hendLevel hs0 hsτ hτt ht1 hgap hunique
  have hends := vervaatCell_endpoints_eq_middle_minimum_coordinates
    hend hlevel hmin hstart hendLevel hs0 hsτ hτt ht1 hgap hunique
  have hleftCoord := vervaatMidLeftCoord_eq_minimum_shift
    hgap hunique hsτ hτt
  have hrightCoord := vervaatMidRightCoord_eq_minimum_shift
    hgap hunique hsτ hτt
  have habReal : (a : ℝ) < (b : ℝ) := by
    rw [ha, hb]
    nlinarith [hs0, ht1]
  have hab : a < b := by exact_mod_cast habReal
  have hcellEnds := cellEndpoints_eq_of_eq_Ioo hab hcell
  have haReal : (a : ℝ) = leftR := by
    calc
      (a : ℝ) = cellLo V T h := hcellEnds.1.symm
      _ = (1 - (q : ℝ)) * d := hends.1
      _ = leftR := rfl
  have hbReal : (b : ℝ) = rightR := by
    calc
      (b : ℝ) = cellHi V T h := hcellEnds.2.symm
      _ = 1 - (q : ℝ) * d := hends.2
      _ = rightR := rfl
  have habR : leftR < rightR := by
    rw [← haReal, ← hbReal]
    exact_mod_cast hab
  apply Prod.ext
  · change cellLo V T h = leftR
    exact hends.1.trans rfl
  · apply Prod.ext
    · change cellHi V T h = rightR
      exact hends.2.trans rfl
    · funext v
      change (outside V T h).2.2 v =
        (centeredMiddleOutsideData d M).2.2 v
      calc
        (outside V T h).2.2 v =
            if v ≤ a then
              Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) *
                (midPiece f y (vervaatMidLeftCoord f y v) - midPiece f y q)
            else if b ≤ v then
              Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) *
                (midPiece f y (vervaatMidRightCoord f y v) - midPiece f y q)
            else -Real.sqrt ((bwdHit f y : ℝ) - (fwdHit f y : ℝ)) * midPiece f y q := by
              have hpath' := hpath v
              rw [← hleftCoord v, ← hrightCoord v] at hpath'
              simpa [q] using hpath'
        _ = (centeredMiddleOutsideData d M).2.2 v := by
              dsimp [centeredMiddleOutsideData, M, d, q, leftR, rightR]
              have hleft : (v ≤ a) ↔ (v : ℝ) ≤ (1 - (q : ℝ)) * d := by
                exact_mod_cast (show (v : ℝ) ≤ (a : ℝ) ↔
                  (v : ℝ) ≤ (1 - (q : ℝ)) * d from by rw [haReal])
              have hright : (b ≤ v) ↔ 1 - (q : ℝ) * d ≤ (v : ℝ) := by
                exact_mod_cast (show (b : ℝ) ≤ (v : ℝ) ↔
                  1 - (q : ℝ) * d ≤ (v : ℝ) from by rw [hbReal])
              rw [hleftCoord v, hrightCoord v]
              by_cases hvL : v ≤ a
              · have hvLR : (v : ℝ) ≤ leftR := hleft.mp hvL
                rw [ite_eq_left hvL, ite_eq_left hvLR]
              · by_cases hvR : b ≤ v
                · have hvLR : ¬ (v : ℝ) ≤ leftR := by
                    intro hvl
                    exact hvL (hleft.mpr hvl)
                  have hvRR : rightR ≤ (v : ℝ) := hright.mp hvR
                  rw [ite_eq_right hvL, ite_eq_left hvR,
                    ite_eq_right hvLR, ite_eq_left hvRR]
                · have hvLR : ¬ (v : ℝ) ≤ leftR := by
                    intro hvl
                    exact hvL (hleft.mpr hvl)
                  have hvRR : ¬ rightR ≤ (v : ℝ) := by
                    intro hrv
                    exact hvR (hright.mpr hrv)
                  rw [ite_eq_right hvL, ite_eq_right hvR,
                    ite_eq_right hvLR, ite_eq_right hvRR]

/-- The deterministic outside reconstruction is measurable in the retained length and
continuous middle path. -/
theorem measurable_centeredMiddleOutsideData :
    Measurable (fun z : ℝ × C(I, ℝ) => centeredMiddleOutsideData z.1 z.2) := by
  let Q : ℝ × C(I, ℝ) → I := fun z => firstArgmin z.2
  let d : ℝ × C(I, ℝ) → ℝ := fun z => z.1
  let left : ℝ × C(I, ℝ) → ℝ := fun z => (1 - (Q z : ℝ)) * d z
  let right : ℝ × C(I, ℝ) → ℝ := fun z => 1 - (Q z : ℝ) * d z
  have hQ : Measurable Q :=
    LISPowerLaw.Brownian.measurable_firstArgmin.comp measurable_snd
  have hQreal : Measurable (fun z => (Q z : ℝ)) :=
    continuous_subtypeVal.measurable.comp hQ
  have hd : Measurable d := measurable_fst
  have hleft : Measurable left := by
    dsimp [left, d]
    exact (measurable_const.sub hQreal).mul measurable_fst
  have hright : Measurable right := by
    dsimp [right, d]
    exact measurable_const.sub (hQreal.mul measurable_fst)
  have hroot : Measurable (fun z => Real.sqrt (d z)) :=
    Real.continuous_sqrt.measurable.comp hd
  have hMQ : Measurable (fun z : ℝ × C(I, ℝ) => z.2 (Q z)) :=
    continuous_eval.measurable.comp (measurable_snd.prodMk hQ)
  have hpath : Measurable
      (fun z : ℝ × C(I, ℝ) => (centeredMiddleOutsideData z.1 z.2).2.2) := by
    apply measurable_pi_iff.mpr
    intro v
    let xL : ℝ × C(I, ℝ) → I := fun z => Set.projIcc 0 1 zero_le_one
      ((Q z : ℝ) + (v : ℝ) / d z)
    let xR : ℝ × C(I, ℝ) → I := fun z => Set.projIcc 0 1 zero_le_one
      ((Q z : ℝ) + ((v : ℝ) - 1) / d z)
    have hxL : Measurable xL := by
      dsimp [xL, d]
      exact continuous_projIcc.measurable.comp
        (hQreal.add (measurable_const.div measurable_fst))
    have hxR : Measurable xR := by
      dsimp [xR, d]
      exact continuous_projIcc.measurable.comp
        (hQreal.add (measurable_const.div measurable_fst))
    have hevL : Measurable (fun z : ℝ × C(I, ℝ) => z.2 (xL z)) :=
      continuous_eval.measurable.comp (measurable_snd.prodMk hxL)
    have hevR : Measurable (fun z : ℝ × C(I, ℝ) => z.2 (xR z)) :=
      continuous_eval.measurable.comp (measurable_snd.prodMk hxR)
    have hvalL : Measurable (fun z => Real.sqrt (d z) *
        (z.2 (xL z) - z.2 (Q z))) := hroot.mul (hevL.sub hMQ)
    have hvalR : Measurable (fun z => Real.sqrt (d z) *
        (z.2 (xR z) - z.2 (Q z))) := hroot.mul (hevR.sub hMQ)
    have hvalC : Measurable (fun z => -Real.sqrt (d z) * z.2 (Q z)) :=
      hroot.neg.mul hMQ
    have hsetL : MeasurableSet {z : ℝ × C(I, ℝ) | (v : ℝ) ≤ left z} :=
      measurableSet_le measurable_const hleft
    have hsetR : MeasurableSet {z : ℝ × C(I, ℝ) | right z ≤ (v : ℝ)} :=
      measurableSet_le hright measurable_const
    change Measurable (fun z =>
      if (v : ℝ) ≤ left z then
        Real.sqrt (d z) * (z.2 (xL z) - z.2 (Q z))
      else if right z ≤ (v : ℝ) then
        Real.sqrt (d z) * (z.2 (xR z) - z.2 (Q z))
      else -Real.sqrt (d z) * z.2 (Q z))
    exact Measurable.ite hsetL hvalL (Measurable.ite hsetR hvalR hvalC)
  have hfirst : Measurable (fun z : ℝ × C(I, ℝ) =>
      (centeredMiddleOutsideData z.1 z.2).1) := hleft
  have hsecond : Measurable (fun z : ℝ × C(I, ℝ) =>
      (centeredMiddleOutsideData z.1 z.2).2.1) := hright
  exact hfirst.prodMk (hsecond.prodMk hpath)

end LISPowerLaw.Proofs.TagBranching

end
