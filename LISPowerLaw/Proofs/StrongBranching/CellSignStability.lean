module

public import Mathlib
public import LISPowerLaw.Proofs.StrongBranching.ChildConvergenceCore

/-! Eventual stability of finite child-sign relations under convergence of the child cells. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.StrongBranching

/-- A fixed parent minimum with a fixed MinSign witness persists in every sufficiently close
cell as the minimum for the same rational child interval. -/
theorem eventually_cellSignRelation_of_endpoint_tendsto
    (f : C(I, ℝ)) (s : ℕ → Sign) (a c : I) (hac : a < c)
    (aSeq cSeq : ℕ → I)
    (ha : Tendsto aSeq atTop (𝓝 a)) (hc : Tendsto cSeq atTop (𝓝 c))
    (hacSeq : ∀ n, aSeq n < cSeq n)
    (h : ℝ) (hSeq : ℕ → ℝ) (j : ℕ) (sg : Sign)
    (hrel : cellSignRelation f s a c hac h j sg) :
    ∀ᶠ n : ℕ in atTop,
      cellSignRelation f s (aSeq n) (cSeq n) (hacSeq n) (hSeq n) j sg := by
  rcases hrel with ⟨u, m, hu, hmin, hm, hparent⟩
  let l : ℝ := (ratInterval j).1
  let r : ℝ := (ratInterval j).2
  have hl : l < 1 := lt_trans (by simpa [l] using hmin.1) hu.2
  have hr : 0 < r := lt_trans hu.1 (by simpa [r] using hmin.2.1)
  have hmPoint : m = affineCellPoint a c u := by
    apply Subtype.ext
    rw [affineCellPoint_coe]
    simpa [l, r] using hm
  have hparentSign : MinSign f s (affineCellPoint a c u) sg := by
    rw [← hmPoint]
    exact hparent
  let left : I := affineCellPoint a c (clampUnit l)
  let right : I := affineCellPoint a c (clampUnit r)
  let leftSeq : ℕ → I := fun n => affineCellPoint (aSeq n) (cSeq n) (clampUnit l)
  let rightSeq : ℕ → I := fun n => affineCellPoint (aSeq n) (cSeq n) (clampUnit r)
  have hleftLim : Tendsto leftSeq atTop (𝓝 left) := by
    apply tendsto_subtype_rng.mpr
    simpa [leftSeq, left, affineCellPoint_coe] using
      tendsto_cellAffinePoint aSeq cSeq (fun _ => clampUnit l) a c (clampUnit l)
        ha hc tendsto_const_nhds
  have hrightLim : Tendsto rightSeq atTop (𝓝 right) := by
    apply tendsto_subtype_rng.mpr
    simpa [rightSeq, right, affineCellPoint_coe] using
      tendsto_cellAffinePoint aSeq cSeq (fun _ => clampUnit r) a c (clampUnit r)
        ha hc tendsto_const_nhds
  have hparentMin : IsUniqueMinOn f left right (affineCellPoint a c u) := by
    simpa [left, right, l, r] using
      (isUniqueMinOn_subExcursion_iff_parentClippedInterval f a c hac h l r u hu hl hr).mp hmin
  have hmove := eventually_isUniqueMinOn_movingInterval f left right
    (affineCellPoint a c u) leftSeq rightSeq hleftLim hrightLim hparentMin
  have haBelow : ∀ᶠ n : ℕ in atTop, aSeq n < affineCellPoint a c u :=
    ha.eventually (Iio_mem_nhds (by
      have hstrict := strictMono_affineCellPoint a c hac hu.1
      simpa only [affineCellPoint_zero] using hstrict))
  have hcAbove : ∀ᶠ n : ℕ in atTop, affineCellPoint a c u < cSeq n :=
    hc.eventually (Ioi_mem_nhds (by
      have hstrict := strictMono_affineCellPoint a c hac hu.2
      simpa only [affineCellPoint_one] using hstrict))
  filter_upwards [hmove, haBelow, hcAbove] with n hmoveN han hcn
  obtain ⟨uN, huNMap⟩ := affineCellPoint_surjectiveOn_Icc
    (hacSeq n) (le_of_lt han) (le_of_lt hcn)
  have huN0 : (0 : I) < uN := by
    by_contra hnot
    have hEq : uN = 0 := le_antisymm (le_of_not_gt hnot) uN.property.1
    have hEqA : aSeq n = affineCellPoint a c u := by
      simpa [hEq, affineCellPoint_zero] using huNMap
    exact (ne_of_lt han) hEqA
  have huN1 : uN < 1 := by
    by_contra hnot
    have hEq : uN = 1 := le_antisymm uN.property.2 (le_of_not_gt hnot)
    have hEqC : affineCellPoint a c u = cSeq n := by
      simpa [hEq, affineCellPoint_one] using huNMap.symm
    exact (ne_of_lt hcn) hEqC
  have hmoveN' : IsUniqueMinOn f
      (affineCellPoint (aSeq n) (cSeq n) (clampUnit l))
      (affineCellPoint (aSeq n) (cSeq n) (clampUnit r))
      (affineCellPoint (aSeq n) (cSeq n) uN) := by
    rw [huNMap]
    simpa [leftSeq, rightSeq] using hmoveN
  have hchildMin : IsUniqueMinOn
      (LISPowerLaw.subExcursion f (aSeq n) (cSeq n) (hacSeq n) (hSeq n)) l r uN :=
    (isUniqueMinOn_subExcursion_iff_parentClippedInterval
      f (aSeq n) (cSeq n) (hacSeq n) (hSeq n) l r uN
      ⟨huN0, huN1⟩ hl hr).mpr hmoveN'
  have hmN : (affineCellPoint a c u : ℝ) =
      (1 - (uN : ℝ)) * (aSeq n : ℝ) + (uN : ℝ) * (cSeq n : ℝ) :=
    (congrArg Subtype.val huNMap.symm).trans
      (affineCellPoint_coe (aSeq n) (cSeq n) uN)
  exact ⟨uN, affineCellPoint a c u, ⟨huN0, huN1⟩, hchildMin, hmN, hparentSign⟩

/-- A MinSign witness determines its sign uniquely at a fixed minimum. -/
theorem minSign_sign_unique
    (f : I → ℝ) (s : ℕ → Sign) (m : I) (sg sg' : Sign)
    (hsg : MinSign f s m sg) (hsg' : MinSign f s m sg') : sg = sg' := by
  rcases hsg with ⟨i, hi, hleastI, hsI⟩
  rcases hsg' with ⟨j, hj, hleastJ, hsJ⟩
  by_cases hij : i ≤ j
  · by_cases heq : i = j
    · subst j
      rw [hsI] at hsJ
      exact hsJ
    · exact (hleastJ i (lt_of_le_of_ne hij heq) hi).elim
  · exact (hleastI j (lt_of_not_ge hij) hj).elim

/-- A child rational interval can carry at most one sign in cellSignRelation. -/
theorem cellSignRelation_sign_unique
    (f : C(I, ℝ)) (s : ℕ → Sign) (a c : I) (hac : a < c) (h : ℝ)
    (j : ℕ) (sg sg' : Sign)
    (hsg : cellSignRelation f s a c hac h j sg)
    (hsg' : cellSignRelation f s a c hac h j sg') : sg = sg' := by
  rcases hsg with ⟨u, m, hu, hmin, hm, hparent⟩
  rcases hsg' with ⟨u', m', hu', hmin', hm', hparent'⟩
  have huu' : u = u' := by
    by_contra hne
    have hlt := hmin.2.2 u' hmin'.1.le hmin'.2.1.le (Ne.symm hne)
    have hgt := hmin'.2.2 u hmin.1.le hmin.2.1.le hne
    linarith
  have hmm' : m = m' := by
    apply Subtype.ext
    rw [hm, hm', huu']
  exact minSign_sign_unique f s m sg sg' hparent (hmm' ▸ hparent')
end LISPowerLaw.Proofs.StrongBranching

end
