module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D02_instMeasurableSpaceSign
public import LISPowerLaw.Frozen.D03_instDiscreteMeasurableSpaceSign
public import LISPowerLaw.Frozen.D04_permLIS
public import LISPowerLaw.Frozen.D05_inducedPerm
public import LISPowerLaw.Frozen.D06_IsPermuton
public import LISPowerLaw.Frozen.D07_IsCondIIDSample
public import LISPowerLaw.Frozen.D08_bridgePath
public import LISPowerLaw.Frozen.D09_firstArgmin
public import LISPowerLaw.Frozen.D10_vervaat
public import LISPowerLaw.Frozen.D11_IsBrownianExcursion
public import LISPowerLaw.Frozen.D12_ratInterval
public import LISPowerLaw.Frozen.D13_IsUniqueMinOn
public import LISPowerLaw.Frozen.D14_MinSign
public import LISPowerLaw.Frozen.D15_MinBetween
public import LISPowerLaw.Frozen.D16_ExcPrec
public import LISPowerLaw.Frozen.S17_ordConnected_minBetween_left
public import LISPowerLaw.Frozen.D18_excPsi
public import LISPowerLaw.Frozen.S19_measurable_excPsi_aux
public import LISPowerLaw.Frozen.D20_sepPermuton
public import LISPowerLaw.Frozen.D21_IsRegularPoint
public import LISPowerLaw.Frozen.S22_measurableSet_isRegularPoint
public import LISPowerLaw.Frozen.D23_Graphon01
public import LISPowerLaw.Frozen.D24_cographonRel
public import LISPowerLaw.Frozen.D25_cographon
public import LISPowerLaw.Frozen.D26_sampledGraph
public import LISPowerLaw.Frozen.D27_homDensity
public import LISPowerLaw.Frozen.D28_instMeasurableSpaceGraphon01
public import LISPowerLaw.Frozen.D29_homogeneousNum
public import LISPowerLaw.Frozen.D30_PhiS
public import LISPowerLaw.Proofs.LambdaLower.Unbounded

/-! Provider of `LISPowerLaw.existsUnique_lambdaLower` (frozen in `LISPowerLaw/Frozen/T31_existsUnique_lambdaLower.lean`). Proof work goes here; this module must
never import the frozen anchor. -/

/-!
Proof plan:
1. Establish integrability of the defining integrand on `Ioi 0`, using its `x^{-1/2}`
   behavior at zero and exponential decay at infinity. This prevents the Bochner integral
   from collapsing to zero by the convention for non-integrable functions.
2. Prove strict monotonicity and continuity of `PhiS` on `Ioi (-1/2)` and `Iic 0`.
3. Show `PhiS 0 = 0`, and show `PhiS q` tends below every real bound as `q` decreases
   to `-1/2` by restricting the negative integral to a growing finite interval.
4. Apply the intermediate value theorem and strict monotonicity, then translate
   `q ∈ (-1/2, 0)` to `l = -q ∈ (0, 1/2)`.
-/

@[expose] public section

namespace LISPowerLaw.Impl

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval
/-- For every `p ∈ (0,1)`, the equation defining the lower exponent has a unique
solution in `(0,1/2)`. -/
theorem existsUnique_lambdaLower (p : Set.Ioo (0 : ℝ) 1) :
    ∃! l : Set.Ioo (0 : ℝ) (1 / 2),
      PhiS p ⟨-(l : ℝ), neg_lt_neg l.2.2⟩ = -(2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)) := by
  let target : ℝ := -(2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi))
  have htarget : target < 0 := by
    dsimp [target]
    have hp : 0 < (p : ℝ) := p.2.1
    have hp1 : (p : ℝ) < 1 := p.2.2
    have hs : 0 < Real.sqrt (2 / Real.pi) := by positivity
    have hfactor : 0 < 2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi) := by positivity
    linarith
  obtain ⟨qK, hqK0, hqKval⟩ :=
    LISPowerLaw.Proofs.LambdaLower.phiS_unbounded_below p (-target + 1)
  have hqKtarget : PhiS p qK < target := by linarith
  have hqKleft : -(1 / 2 : ℝ) < (qK : ℝ) := qK.2
  let X := Set.Icc (qK : ℝ) 0
  let qa : X := ⟨(qK : ℝ), ⟨le_rfl, hqK0.le⟩⟩
  let qb : X := ⟨0, ⟨by linarith [hqK0], le_rfl⟩⟩
  let F : X → ℝ := fun q =>
    PhiS p ⟨(q : ℝ), lt_of_lt_of_le hqKleft q.2.1⟩
  have hFcont : Continuous F :=
    LISPowerLaw.Proofs.LambdaLower.phiS_continuousOn_Icc p hqKleft hqK0.le
  have hFa : F qa < target := by
    simpa [F, qa] using hqKtarget
  have hFb : target < F qb := by
    have hzero : PhiS p ⟨0, by norm_num⟩ = 0 :=
      LISPowerLaw.Proofs.LambdaLower.phiS_zero p
    have hFzero : F qb = 0 := by
      simpa [F, qb] using hzero
    rw [hFzero]
    exact htarget
  have hIVT : target ∈ Set.Icc (F qa) (F qb) := ⟨le_of_lt hFa, le_of_lt hFb⟩
  obtain ⟨r, hFr⟩ := @intermediate_value_univ₂ X ℝ _ _ _ _
    (Subtype.preconnectedSpace isPreconnected_Icc) (a := qa) (b := qb) (f := F)
    (g := fun _ => target) hFcont continuous_const (le_of_lt hFa) (le_of_lt hFb)
  have hr0 : (r : ℝ) ≤ 0 := r.2.2
  have hrq : (qK : ℝ) ≤ (r : ℝ) := r.2.1
  have hrlt0 : (r : ℝ) < 0 := by
    by_contra hn
    have hz : (r : ℝ) = 0 := le_antisymm hr0 (le_of_not_gt hn)
    have hrqb : r = qb := by
      apply Subtype.ext
      exact hz
    subst r
    linarith [hFr, hFb]
  have hrgtleft : -(1 / 2 : ℝ) < (r : ℝ) := lt_of_lt_of_le hqKleft hrq
  let l : Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨-(r : ℝ), neg_pos.mpr hrlt0, by nlinarith⟩
  have hsol : PhiS p ⟨-(l : ℝ), neg_lt_neg l.2.2⟩ = target := by
    simpa [l, F] using hFr
  refine ⟨l, ?_, ?_⟩
  · simpa [target] using hsol
  · intro l' hl'
    have hqeq : -(l : ℝ) = -(l' : ℝ) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstrict := LISPowerLaw.Proofs.LambdaLower.phiS_strictMono p
          (q := ⟨-(l : ℝ), neg_lt_neg l.2.2⟩)
          (q' := ⟨-(l' : ℝ), neg_lt_neg l'.2.2⟩) hlt
        have hEq' : PhiS p ⟨-(l' : ℝ), neg_lt_neg l'.2.2⟩ = target := by
          simpa [target] using hl'
        linarith
      · have hstrict := LISPowerLaw.Proofs.LambdaLower.phiS_strictMono p
          (q := ⟨-(l' : ℝ), neg_lt_neg l'.2.2⟩)
          (q' := ⟨-(l : ℝ), neg_lt_neg l.2.2⟩) hgt
        have hEq' : PhiS p ⟨-(l' : ℝ), neg_lt_neg l'.2.2⟩ = target := by
          simpa [target] using hl'
        linarith
    apply Subtype.ext
    linarith

end LISPowerLaw.Impl

end
