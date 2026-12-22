module

public import LISPowerLaw.Proofs.P2Mirror.Defs
public import LISPowerLaw.Proofs.Subordinator.MarkovPastFuture

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
theorem separated_increments_indep_of_markov [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ)
    (hmarkov : ∀ u : ℝ≥0, ∃ X' : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (X' t)) ∧
      P.map (fun ω t => X' t ω) = P.map (fun ω t => X t ω) ∧
      IndepFun (fun ω t => X' t ω) (fun ω (r : Set.Iic u) => X r ω) P ∧
      ∀ᵐ ω ∂P, ∀ v, X (u + v) ω = X u ω + X' v ω)
    (s u a b : ℝ≥0) (hsu : s ≤ u) (hua : u ≤ a) (hab : a ≤ b) :
    (fun ω => X u ω - X s ω) ⟂ᵢ[P] (fun ω => X b ω - X a ω) := by
  obtain ⟨X', _, _, hind, hinc⟩ := hmarkov u
  let Past : Ω → Set.Iic u → ℝ := fun ω r => X r ω
  let Future : Ω → ℝ≥0 → ℝ := fun ω t => X' t ω
  let pastDiff : (Set.Iic u → ℝ) → ℝ :=
    fun p => p ⟨u, le_rfl⟩ - p ⟨s, hsu⟩
  let futureDiff : (ℝ≥0 → ℝ) → ℝ := fun p => p (b - u) - p (a - u)
  have hpastDiff : Measurable pastDiff := by
    exact (measurable_pi_apply (⟨u, le_rfl⟩ : Set.Iic u)).sub
      (measurable_pi_apply (⟨s, hsu⟩ : Set.Iic u))
  have hfutureDiff : Measurable futureDiff := by
    exact (measurable_pi_apply (b - u)).sub (measurable_pi_apply (a - u))
  have hcomp := hind.symm.comp hpastDiff hfutureDiff
  have haeq : u + (a - u) = a := add_tsub_cancel_of_le hua
  have hbeq : u + (b - u) = b := add_tsub_cancel_of_le (hua.trans hab)
  have hincab : (fun ω => X b ω - X a ω) =ᵐ[P]
      fun ω => X' (b - u) ω - X' (a - u) ω := by
    filter_upwards [hinc] with ω hω
    have hB : X b ω = X u ω + X' (b - u) ω := by
      calc
        X b ω = X (u + (b - u)) ω := by rw [hbeq]
        _ = X u ω + X' (b - u) ω := hω (b - u)
    have hA : X a ω = X u ω + X' (a - u) ω := by
      calc
        X a ω = X (u + (a - u)) ω := by rw [haeq]
        _ = X u ω + X' (a - u) ω := hω (a - u)
    rw [hB, hA]
    ring
  have hleft : pastDiff ∘ Past = fun ω => X u ω - X s ω := by
    funext ω
    rfl
  have hright : futureDiff ∘ Future =
      fun ω => X' (b - u) ω - X' (a - u) ω := by
    funext ω
    rfl
  rw [hleft, hright] at hcomp
  exact hcomp.congr .rfl hincab.symm

theorem iIndepFun_fin_two_of_indepFun [IsProbabilityMeasure P] {Y Z : Ω → ℝ}
    (hYZ : IndepFun Y Z P) :
    iIndepFun (fun i : Fin 2 => fun ω => if i = 0 then Y ω else Z ω) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hS : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
    by_cases h0 : (0 : Fin 2) ∈ S
    · by_cases h1 : (1 : Fin 2) ∈ S
      · right; right; right
        ext i
        fin_cases i <;> simp [h0, h1]
      · right; left
        ext i
        fin_cases i <;> simp [h0, h1]
    · by_cases h1 : (1 : Fin 2) ∈ S
      · right; right; left
        ext i
        fin_cases i <;> simp [h0, h1]
      · left
        ext i
        fin_cases i <;> simp [h0, h1]
  rcases hS with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    simpa using hYZ.measure_inter_preimage_eq_mul (sets 0) (sets 1) (hsets 0 (by simp))
      (hsets 1 (by simp))


theorem hasStatIndepIncrementsM_of_markov [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hXm : ∀ t, Measurable (X t))
    (hmarkov : ∀ u : ℝ≥0, ∃ X' : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (X' t)) ∧
      P.map (fun ω t => X' t ω) = P.map (fun ω t => X t ω) ∧
      IndepFun (fun ω t => X' t ω) (fun ω (r : Set.Iic u) => X r ω) P ∧
      ∀ᵐ ω ∂P, ∀ v, X (u + v) ω = X u ω + X' v ω) :
    HasStatIndepIncrementsM X P := by
  constructor
  · intro u v
    obtain ⟨X', hX'm, hpathLaw, _, hinc⟩ := hmarkov u
    let Xpath : Ω → ℝ≥0 → ℝ := fun ω t => X t ω
    let X'path : Ω → ℝ≥0 → ℝ := fun ω t => X' t ω
    have hmXpath : Measurable Xpath := measurable_pi_iff.2 hXm
    have hmX'path : Measurable X'path := measurable_pi_iff.2 hX'm
    have hev : Measurable (fun f : ℝ≥0 → ℝ => f v) := measurable_pi_apply v
    have hmapX : P.map (X v) = (P.map Xpath).map (fun f : ℝ≥0 → ℝ => f v) := by
      rw [Measure.map_map hev hmXpath]
      rfl
    have hmapX' : P.map (X' v) = (P.map X'path).map (fun f : ℝ≥0 → ℝ => f v) := by
      rw [Measure.map_map hev hmX'path]
      rfl
    have hX'law : HasLaw (X' v) (P.map (X v)) P := by
      refine ⟨(hX'm v).aemeasurable, ?_⟩
      rw [hmapX', hpathLaw, ← hmapX]
    have hEq : (fun ω => X (u + v) ω - X u ω) =ᵐ[P] fun ω => X' v ω := by
      filter_upwards [hinc] with ω hω
      rw [hω]
      exact add_sub_cancel_left _ _
    exact hX'law.congr hEq
  · intro n s t hst hdisj
    cases n with
    | zero => exact iIndepFun.of_subsingleton
    | succ n =>
      cases n with
      | zero =>
        change iIndepFun (fun i : Fin 1 => fun ω => X (t i) ω - X (s i) ω) P
        rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
        intro S sets hsets
        by_cases hS : S.Nonempty
        · obtain ⟨i, hi⟩ := hS
          have hSi : S = {i} := by
            ext j
            simp only [Finset.mem_singleton]
            constructor
            · intro _
              exact Fin.ext (by omega)
            · intro hji
              rw [hji]
              exact hi
          rw [hSi, Finset.set_biInter_singleton, Finset.prod_singleton]
        · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
          simp [hS0]
      | succ n =>
        cases n with
        | zero =>
          change iIndepFun
            (fun i : Fin 2 => fun ω => X (t i) ω - X (s i) ω) P
          have horder : t 0 ≤ s 1 ∨ t 1 ≤ s 0 := hdisj 0 1 (by decide)
          have h01 : IndepFun (fun ω => X (t 0) ω - X (s 0) ω)
              (fun ω => X (t 1) ω - X (s 1) ω) P := by
            rcases horder with h01 | h10
            · exact separated_increments_indep_of_markov X hmarkov
                (s 0) (t 0) (s 1) (t 1) (hst 0) h01 (hst 1)
            · exact (separated_increments_indep_of_markov X hmarkov
                (s 1) (t 1) (s 0) (t 0) (hst 1) h10 (hst 0)).symm
          convert iIndepFun_fin_two_of_indepFun h01 using 1
          ext i ω
          fin_cases i <;> simp
        | succ n =>
          exact iIndepFun_disjoint_increments_of_markov X hmarkov (n + 3)
            s t hst hdisj

end LISPowerLaw.Proofs.Subordinator

end
