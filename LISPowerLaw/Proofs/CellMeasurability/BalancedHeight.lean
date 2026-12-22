module

public import Mathlib
public import LISPowerLaw.Frozen.D104_balancedNegHeights
public import LISPowerLaw.Frozen.D105_nthBalancedNegHeight
public import LISPowerLaw.Proofs.CellMeasurability.MinSign
public import LISPowerLaw.Proofs.CellMeasurability.SplitCell

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.CellMeasurability

noncomputable def ratMinSelector (j : ℕ) : C(I, ℝ) → I :=
  Classical.choose (exists_measurable_ratIntervalMin j)

theorem measurable_ratMinSelector (j : ℕ) : Measurable (ratMinSelector j) :=
  (Classical.choose_spec (exists_measurable_ratIntervalMin j)).1

private def balancedCandidate (r : Set.Ioo (1 / 2 : ℝ) 1) (j : ℕ)
    (z : C(I, ℝ) × (ℕ → Sign) × I) : Prop :=
  let m := ratMinSelector j z.1
  IsUniqueMinOn z.1 (ratInterval j).1 (ratInterval j).2 m ∧
    (∀ i < j, ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 m) ∧
    m ∈ Set.Ioo (0 : I) 1 ∧ z.2.1 j = Sign.minus ∧
    z.2.2 ∈ splitCellCore z.1 m ∧
      max (volume (splitCellCore z.1 m ∩ Set.Iio m)).toReal
          (volume (splitCellCore z.1 m ∩ Set.Ioi m)).toReal ≤
        (r : ℝ) * ((volume (splitCellCore z.1 m ∩ Set.Iio m)).toReal +
          (volume (splitCellCore z.1 m ∩ Set.Ioi m)).toReal)

private theorem measurableSet_balancedCandidate (r : Set.Ioo (1 / 2 : ℝ) 1) (j : ℕ) :
    MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I | balancedCandidate r j z} := by
  let m : C(I, ℝ) × (ℕ → Sign) × I → I := fun z => ratMinSelector j z.1
  have hm : Measurable m := (measurable_ratMinSelector j).comp measurable_fst
  let onSplit : C(I, ℝ) × (ℕ → Sign) × I → Prop := fun z =>
    z.2.2 ∈ splitCellCore z.1 (m z)
  have hsplit : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I | onSplit z} := by
    exact measurableSet_mem_splitCellCore.preimage (measurable_fst.prodMk (hm.prodMk
      (measurable_snd.comp measurable_snd)))
  have hmInt : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I | m z ∈ Set.Ioo (0 : I) 1} :=
    measurableSet_Ioo.preimage hm
  have hs : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I |
      z.2.1 j = Sign.minus} :=
    (measurableSet_singleton Sign.minus).preimage
      ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
  have hu : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I |
      IsUniqueMinOn z.1 (ratInterval j).1 (ratInterval j).2 (m z)} := by
    exact measurableSet_uniqueMinOn_joint _ _ |>.preimage (measurable_fst.prodMk hm)
  have hleast : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I |
      ∀ i < j, ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (m z)} := by
    have hterm (i : ℕ) : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I |
        ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (m z)} :=
      (measurableSet_uniqueMinOn_joint _ _ |>.preimage (measurable_fst.prodMk hm)).compl
    rw [show {z : C(I, ℝ) × (ℕ → Sign) × I | ∀ i < j,
        ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (m z)} =
        ⋂ i : ℕ, if i < j then {z | ¬ IsUniqueMinOn z.1
          (ratInterval i).1 (ratInterval i).2 (m z)} else Set.univ by
          ext z
          simp [Set.mem_iInter]]
    exact MeasurableSet.iInter fun i => by split_ifs <;> simp [hterm]
  let Y : (C(I, ℝ) × (ℕ → Sign) × I) × I → C(I, ℝ) × I × I :=
    fun w => (w.1.1, m w.1, w.2)
  have hY : Measurable Y := by fun_prop
  have hCore : MeasurableSet {w : (C(I, ℝ) × (ℕ → Sign) × I) × I |
      w.2 ∈ splitCellCore w.1.1 (m w.1)} :=
    measurableSet_mem_splitCellCore.preimage hY
  have hleft : MeasurableSet {w : (C(I, ℝ) × (ℕ → Sign) × I) × I |
      w.2 ∈ splitCellCore w.1.1 (m w.1) ∧ w.2 < m w.1} := by
    exact hCore.inter (measurableSet_lt (measurable_subtypeVal.comp measurable_snd)
      ((hm.comp measurable_fst).subtypeVal))
  have hright : MeasurableSet {w : (C(I, ℝ) × (ℕ → Sign) × I) × I |
      w.2 ∈ splitCellCore w.1.1 (m w.1) ∧ m w.1 < w.2} := by
    exact hCore.inter (measurableSet_lt ((hm.comp measurable_fst).subtypeVal)
      (measurable_subtypeVal.comp measurable_snd))
  have hvolL : Measurable fun z : C(I, ℝ) × (ℕ → Sign) × I =>
      volume {x : I | x ∈ splitCellCore z.1 (m z) ∩ Set.Iio (m z)} := by
    have h := measurable_measure_prodMk_left (ν := volume) hleft
    have heq : (fun z : C(I, ℝ) × (ℕ → Sign) × I =>
        volume {x : I | x ∈ splitCellCore z.1 (m z) ∩ Set.Iio (m z)}) =
      fun z => volume ((fun x : I => (z, x)) ⁻¹' {w :
        (C(I, ℝ) × (ℕ → Sign) × I) × I |
          w.2 ∈ splitCellCore w.1.1 (m w.1) ∧ w.2 < m w.1}) := by
      funext z
      congr 1
    rw [heq]
    exact h
  have hvolR : Measurable fun z : C(I, ℝ) × (ℕ → Sign) × I =>
      volume {x : I | x ∈ splitCellCore z.1 (m z) ∩ Set.Ioi (m z)} := by
    have h := measurable_measure_prodMk_left (ν := volume) hright
    have heq : (fun z : C(I, ℝ) × (ℕ → Sign) × I =>
        volume {x : I | x ∈ splitCellCore z.1 (m z) ∩ Set.Ioi (m z)}) =
      fun z => volume ((fun x : I => (z, x)) ⁻¹' {w :
        (C(I, ℝ) × (ℕ → Sign) × I) × I |
          w.2 ∈ splitCellCore w.1.1 (m w.1) ∧ m w.1 < w.2}) := by
      funext z
      congr 1
    rw [heq]
    exact h
  let VL : C(I, ℝ) × (ℕ → Sign) × I → ℝ := fun z =>
    (volume {x : I | x ∈ splitCellCore z.1 (m z) ∩ Set.Iio (m z)}).toReal
  let VR : C(I, ℝ) × (ℕ → Sign) × I → ℝ := fun z =>
    (volume {x : I | x ∈ splitCellCore z.1 (m z) ∩ Set.Ioi (m z)}).toReal
  have hVL : Measurable VL := ENNReal.measurable_toReal.comp hvolL
  have hVR : Measurable VR := ENNReal.measurable_toReal.comp hvolR
  have hratio : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I |
      max (VL z) (VR z) ≤ (r : ℝ) * (VL z + VR z)} :=
    measurableSet_le (Measurable.max hVL hVR) (measurable_const.mul (hVL.add hVR))
  change MeasurableSet ({z | IsUniqueMinOn z.1 (ratInterval j).1 (ratInterval j).2 (m z)} ∩
    ({z | ∀ i < j, ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2 (m z)} ∩
    ({z | m z ∈ Set.Ioo (0 : I) 1} ∩
    ({z | z.2.1 j = Sign.minus} ∩
      ({z | onSplit z} ∩ {z | max (VL z) (VR z) ≤ (r : ℝ) * (VL z + VR z)})))))
  exact hu.inter (hleast.inter (hmInt.inter (hs.inter (hsplit.inter hratio))))

private theorem mem_balancedNegHeights_iff (r : Set.Ioo (1 / 2 : ℝ) 1)
    (z : C(I, ℝ) × (ℕ → Sign) × I) (b : ℝ) :
    b ∈ balancedNegHeights z.1 z.2.1 r z.2.2 ↔
      ∃ j : ℕ, balancedCandidate r j z ∧ z.1 (ratMinSelector j z.1) = b := by
  classical
  constructor
  · rintro ⟨m, hm, hsg, rfl, hsplit, hratio⟩
    rcases hsg with ⟨j, hu, hleast, hminus⟩
    have hMj : ratMinSelector j z.1 = m :=
      (Classical.choose_spec (exists_measurable_ratIntervalMin j)).2.2 z.1 m hu
    have hlocal := minSign_splitCellWitness z.1 z.2.1 m Sign.minus hm
      ⟨j, hu, hleast, hminus⟩
    have hsplitCore : z.2.2 ∈ splitCellCore z.1 m := by
      rw [← splitCell_eq_core hlocal]
      exact hsplit
    have hratioCore : max (volume (splitCellCore z.1 m ∩ Set.Iio m)).toReal
        (volume (splitCellCore z.1 m ∩ Set.Ioi m)).toReal ≤
          (r : ℝ) * ((volume (splitCellCore z.1 m ∩ Set.Iio m)).toReal +
            (volume (splitCellCore z.1 m ∩ Set.Ioi m)).toReal) := by
      simpa only [splitCell_eq_core hlocal] using hratio
    refine ⟨j, ?_, ?_⟩
    · simpa [balancedCandidate, hMj] using
        (show IsUniqueMinOn z.1 (ratInterval j).1 (ratInterval j).2 (ratMinSelector j z.1) ∧
          (∀ i < j, ¬ IsUniqueMinOn z.1 (ratInterval i).1 (ratInterval i).2
            (ratMinSelector j z.1)) ∧ ratMinSelector j z.1 ∈ Set.Ioo (0 : I) 1 ∧
          z.2.1 j = Sign.minus ∧ z.2.2 ∈ splitCellCore z.1 (ratMinSelector j z.1) ∧
          max (volume (splitCellCore z.1 (ratMinSelector j z.1) ∩ Set.Iio (ratMinSelector j z.1))).toReal
            (volume (splitCellCore z.1 (ratMinSelector j z.1) ∩ Set.Ioi (ratMinSelector j z.1))).toReal ≤
              (r : ℝ) * ((volume (splitCellCore z.1 (ratMinSelector j z.1) ∩ Set.Iio (ratMinSelector j z.1))).toReal +
                (volume (splitCellCore z.1 (ratMinSelector j z.1) ∩ Set.Ioi (ratMinSelector j z.1))).toReal) from
          ⟨by simpa [hMj] using hu, by simpa [hMj] using hleast,
            by simpa [hMj] using hm, hminus, by simpa [hMj] using hsplitCore,
            by simpa [hMj] using hratioCore⟩)
    · simp [hMj]
  · rintro ⟨j, hc, rfl⟩
    let m := ratMinSelector j z.1
    have hu := hc.1
    have hleast := hc.2.1
    have hm := hc.2.2.1
    have hminus := hc.2.2.2.1
    have hsplitCore := hc.2.2.2.2.1
    have hratio := hc.2.2.2.2.2
    have hsg : MinSign z.1 z.2.1 m Sign.minus := ⟨j, hu, hleast, hminus⟩
    refine ⟨m, hm, hsg, rfl, ?_, ?_⟩
    · have hlocal := minSign_splitCellWitness z.1 z.2.1 m Sign.minus hm hsg
      have heq := splitCell_eq_core hlocal
      simpa [m, heq] using hsplitCore
    · have hlocal := minSign_splitCellWitness z.1 z.2.1 m Sign.minus hm hsg
      have heq := splitCell_eq_core hlocal
      rw [heq]
      exact hratio

private def balancedThreshold (r : Set.Ioo (1 / 2 : ℝ) 1) (k : ℕ) (q : ℚ)
    (z : C(I, ℝ) × (ℕ → Sign) × I) : Prop :=
  (k : ℕ∞) ≤ (balancedNegHeights z.1 z.2.1 r z.2.2 ∩ Set.Iic (q : ℝ)).encard

private theorem balancedThreshold_iff_indices (r : Set.Ioo (1 / 2 : ℝ) 1)
    (k : ℕ) (q : ℚ) (z : C(I, ℝ) × (ℕ → Sign) × I) :
    balancedThreshold r k q z ↔
      ∃ g : Fin k → ℕ,
        (∀ i, balancedCandidate r (g i) z ∧ z.1 (ratMinSelector (g i) z.1) ≤ q) ∧
          Function.Injective (fun i => z.1 (ratMinSelector (g i) z.1)) := by
  classical
  let S : Set ℝ := balancedNegHeights z.1 z.2.1 r z.2.2 ∩ Set.Iic (q : ℝ)
  rw [balancedThreshold, Set.le_encard_iff_exists_fin_injective]
  constructor
  · rintro ⟨f, hfS, hfij⟩
    have hindex : ∀ i : Fin k, ∃ j : ℕ,
        balancedCandidate r j z ∧ z.1 (ratMinSelector j z.1) = f i := by
      intro i
      exact (mem_balancedNegHeights_iff r z (f i)).mp (hfS i).1
    let g : Fin k → ℕ := fun i => Classical.choose (hindex i)
    have hgspec (i : Fin k) : balancedCandidate r (g i) z ∧
        z.1 (ratMinSelector (g i) z.1) = f i := Classical.choose_spec (hindex i)
    refine ⟨g, ?_, ?_⟩
    · intro i
      refine ⟨hgspec i |>.1, ?_⟩
      rw [hgspec i |>.2]
      exact (hfS i).2
    · intro i j hij
      apply hfij
      rw [← hgspec i |>.2, ← hgspec j |>.2]
      exact hij
  · rintro ⟨g, hg, hgij⟩
    refine ⟨fun i => z.1 (ratMinSelector (g i) z.1), ?_, hgij⟩
    intro i
    refine ⟨?_, ?_⟩
    · exact (mem_balancedNegHeights_iff r z _).mpr ⟨g i, (hg i).1, rfl⟩
    · exact (hg i).2

private theorem measurableSet_balancedThreshold (r : Set.Ioo (1 / 2 : ℝ) 1)
    (k : ℕ) (q : ℚ) :
    MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I | balancedThreshold r k q z} := by
  classical
  rw [show {z : C(I, ℝ) × (ℕ → Sign) × I | balancedThreshold r k q z} =
      ⋃ g : Fin k → ℕ, {z : C(I, ℝ) × (ℕ → Sign) × I |
        (∀ i, balancedCandidate r (g i) z ∧ z.1 (ratMinSelector (g i) z.1) ≤ q) ∧
          Function.Injective (fun i => z.1 (ratMinSelector (g i) z.1))} by
        ext z
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        exact balancedThreshold_iff_indices r k q z]
  refine MeasurableSet.iUnion fun g => ?_
  have hval (i : Fin k) : Measurable fun z : C(I, ℝ) × (ℕ → Sign) × I =>
      z.1 (ratMinSelector (g i) z.1) := by
    exact continuous_eval.measurable.comp
      (measurable_fst.prodMk ((measurable_ratMinSelector _).comp measurable_fst))
  have hgood (i : Fin k) : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I |
      balancedCandidate r (g i) z ∧ z.1 (ratMinSelector (g i) z.1) ≤ q} := by
    exact (measurableSet_balancedCandidate r (g i)).inter
      (measurableSet_le (hval i) measurable_const)
  have hall : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I |
      ∀ i, balancedCandidate r (g i) z ∧ z.1 (ratMinSelector (g i) z.1) ≤ q} := by
    rw [show {z : C(I, ℝ) × (ℕ → Sign) × I |
        ∀ i, balancedCandidate r (g i) z ∧ z.1 (ratMinSelector (g i) z.1) ≤ q} =
        ⋂ i : Fin k, {z | balancedCandidate r (g i) z ∧
          z.1 (ratMinSelector (g i) z.1) ≤ q} by ext z; simp [Set.mem_iInter]]
    exact MeasurableSet.iInter hgood
  have hinj : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I |
      Function.Injective (fun i => z.1 (ratMinSelector (g i) z.1))} := by
    rw [show {z : C(I, ℝ) × (ℕ → Sign) × I |
        Function.Injective (fun i => z.1 (ratMinSelector (g i) z.1))} =
        ⋂ i : Fin k, ⋂ j : Fin k, if i = j then Set.univ else
          {z | z.1 (ratMinSelector (g i) z.1) ≠ z.1 (ratMinSelector (g j) z.1)} by
          ext z
          simp only [Set.mem_iInter]
          constructor
          · intro hinj i j
            by_cases hij : i = j
            · simp [hij]
            · simp [hij]
              intro heq
              exact hij (hinj heq)
          · intro hpair i j heq
            by_contra hne
            have h := hpair i j
            simp [hne] at h
            exact h heq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => by
      split_ifs with hij
      · exact MeasurableSet.univ
      · exact (measurableSet_eq_fun (hval i) (hval j)).compl
  exact hall.inter hinj

theorem measurable_nthBalancedNegHeight (r : Set.Ioo (1 / 2 : ℝ) 1) (k : ℕ) :
    Measurable fun z : C(I, ℝ) × (ℕ → Sign) × I =>
      nthBalancedNegHeight z.1 z.2.1 r z.2.2 k := by
  let H : C(I, ℝ) × (ℕ → Sign) × I → EReal := fun z =>
    ⨅ q : ℚ, if (k : ℕ∞) ≤
      (balancedNegHeights z.1 z.2.1 r z.2.2 ∩ Set.Iic (q : ℝ)).encard then
        ((q : ℝ) : EReal) else ⊤
  have hH : Measurable H := by
    apply Measurable.iInf
    intro q
    have hcond : MeasurableSet {z : C(I, ℝ) × (ℕ → Sign) × I |
        (k : ℕ∞) ≤
          (balancedNegHeights z.1 z.2.1 r z.2.2 ∩ Set.Iic (q : ℝ)).encard} := by
      simpa [balancedThreshold] using measurableSet_balancedThreshold r k q
    exact Measurable.ite hcond
      (measurable_const : Measurable fun _ : C(I, ℝ) × (ℕ → Sign) × I => ((q : ℝ) : EReal))
      measurable_const
  have heq : (fun z : C(I, ℝ) × (ℕ → Sign) × I =>
      nthBalancedNegHeight z.1 z.2.1 r z.2.2 k) = H := by
    funext z
    unfold nthBalancedNegHeight H
    change (⨅ h : ℝ, ⨅ (_ : (k : ℕ∞) ≤
        (balancedNegHeights z.1 z.2.1 r z.2.2 ∩ Set.Iic h).encard), (h : EReal)) =
      ⨅ q : ℚ, if (k : ℕ∞) ≤
        (balancedNegHeights z.1 z.2.1 r z.2.2 ∩ Set.Iic (q : ℝ)).encard then
          ((q : ℝ) : EReal) else ⊤
    apply le_antisymm
    · apply le_iInf
      intro q
      by_cases hq : (k : ℕ∞) ≤
          (balancedNegHeights z.1 z.2.1 r z.2.2 ∩ Set.Iic (q : ℝ)).encard
      · simp only [ite_eq_left hq]
        calc
          (⨅ h : ℝ, ⨅ (_ : (k : ℕ∞) ≤
              (balancedNegHeights z.1 z.2.1 r z.2.2 ∩ Set.Iic h).encard), (h : EReal)) ≤
              ⨅ (_ : (k : ℕ∞) ≤
                (balancedNegHeights z.1 z.2.1 r z.2.2 ∩ Set.Iic (q : ℝ)).encard),
                  ((q : ℝ) : EReal) := iInf_le _ (q : ℝ)
          _ ≤ ((q : ℝ) : EReal) := iInf_le _ hq
      · simp [hq]
    · apply le_iInf
      intro h
      apply le_iInf
      intro hh
      by_contra hnot
      have hlt : (h : EReal) <
          (⨅ q : ℚ, if (k : ℕ∞) ≤
            (balancedNegHeights z.1 z.2.1 r z.2.2 ∩ Set.Iic (q : ℝ)).encard then
              ((q : ℝ) : EReal) else ⊤) := lt_of_not_ge hnot
      obtain ⟨q, hhq, hqH⟩ := EReal.exists_rat_btwn_of_lt hlt
      have hhqR : h < (q : ℝ) := by exact_mod_cast hhq
      have hPq : (k : ℕ∞) ≤
          (balancedNegHeights z.1 z.2.1 r z.2.2 ∩ Set.Iic (q : ℝ)).encard := by
        apply le_trans hh
        apply Set.encard_mono
        intro x hx
        exact ⟨hx.1, le_of_lt (lt_of_le_of_lt hx.2 hhqR)⟩
      have hQle : (⨅ q' : ℚ, if (k : ℕ∞) ≤
          (balancedNegHeights z.1 z.2.1 r z.2.2 ∩ Set.Iic (q' : ℝ)).encard then
            ((q' : ℝ) : EReal) else ⊤) ≤
          if (k : ℕ∞) ≤
            (balancedNegHeights z.1 z.2.1 r z.2.2 ∩ Set.Iic (q : ℝ)).encard then
              ((q : ℝ) : EReal) else ⊤ := iInf_le _ q
      rw [ite_eq_left hPq] at hQle
      exact (not_lt_of_ge hQle) hqH
  rw [heq]
  exact hH

end LISPowerLaw.Proofs.CellMeasurability

end
