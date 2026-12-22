module

public import Mathlib
public import LISPowerLaw.Proofs.P2Mirror.Defs

@[expose] public section

/-! # Deterministic Lamperti transform infrastructure

Proof plan: (1) use antitonicity and right continuity to establish local
integrability and strict growth of the clock on `[0,H)`, and prove its tail is
infinite; (2) identify `sInf {h | u < clockOf F h}` as the right inverse, then
use continuity of `F` from the right for the path properties; (3) use the
inverse substitution `r = clockOf F h` for the Lamperti identity and its
integral; (4) apply the multiplicative concatenation identity to the inverse
and compare left limits for the jump formula.  The elementary sign and range
facts used in these steps are proved below.  Steps (1)--(4) remain to be
completed.
-/

namespace LISPowerLaw.Proofs.Lamperti

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- Generalization of package-2 `taggedLampertiClock` to an arbitrary `F`.
(`taggedLampertiClock e t = clockOf (taggedFragmentLength e t)` by `rfl`). -/
noncomputable def clockOf (F : ℝ → ℝ) (h : Set.Ici (0 : ℝ)) : ℝ≥0∞ :=
  ∫⁻ r in Set.Ioc (0 : ℝ) h,
    if F r = 0 then ⊤ else ENNReal.ofReal (1 / Real.sqrt (F r))

/-- Generalization of package-2 `taggedLampertiXi` (`rfl` bridge). -/
noncomputable def xiOf (F : ℝ → ℝ) (u : ℝ≥0) : EReal :=
  let hstar : ℝ := sInf {h : ℝ | ∃ hh : 0 ≤ h, (u : ℝ≥0∞) < clockOf F ⟨h, hh⟩}
  if F hstar = 0 then ⊤ else ((-Real.log (F hstar) : ℝ) : EReal)

/-- The standing hypotheses on `F` (tagged fragment: `H = e t`). -/
structure IsLampertiPath (F : ℝ → ℝ) (H : ℝ) : Prop where
  pos_H : 0 < H
  antitone : Antitone F
  rightCont : ∀ h, ContinuousWithinAt F (Set.Ici h) h
  zero : F 0 = 1
  nonneg : ∀ h, 0 ≤ F h
  pos_iff : ∀ h, 0 ≤ h → (0 < F h ↔ h < H)

variable {F G : ℝ → ℝ} {H H' : ℝ}

lemma IsLampertiPath.pos_of_lt (hF : IsLampertiPath F H) {h : ℝ}
    (hh : 0 ≤ h) (hH : h < H) : 0 < F h :=
  (hF.pos_iff h hh).2 hH

lemma IsLampertiPath.eq_zero_of_gt (hF : IsLampertiPath F H) {h : ℝ}
    (hh : 0 ≤ h) (hH : H < h) : F h = 0 := by
  have hn : ¬ 0 < F h := by
    intro hp
    exact (not_lt_of_ge (le_of_lt hH)) ((hF.pos_iff h hh).1 hp)
  exact le_antisymm (not_lt.mp hn) (hF.nonneg h)
end LISPowerLaw.Proofs.Lamperti

end
