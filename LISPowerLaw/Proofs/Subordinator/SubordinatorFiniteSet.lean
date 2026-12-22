module

public import LISPowerLaw.Proofs.Subordinator.SubordinatorFiniteDimensional

import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- Equal subordinators have equal laws on every finite vector of evaluation times. -/
theorem IsSubordinatorLM.hasLaw_finiteVector_of_same_levy
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    (hX : IsSubordinatorLM X P ν) (hY : IsSubordinatorLM Y P' ν)
    (n : ℕ) (t : Fin n → ℝ≥0) :
    HasLaw (fun (ω : Ω) (i : Fin n) => X (t i) ω)
      (P'.map (fun (ω : Ω') (i : Fin n) => Y (t i) ω)) P := by
  classical
  let S : Finset ℝ≥0 := Finset.univ.image t
  have hmem (i : Fin n) : t i ∈ S := by
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  let τ : Fin (S.card + 1) → ℝ≥0 := fun i =>
    if hi : i = 0 then 0 else S.orderEmbOfFin rfl (i.pred hi)
  have hτ : Monotone τ := by
    intro i j hij
    by_cases hi : i = 0
    · subst i
      simp [τ]
    by_cases hj : j = 0
    · subst j
      have : i = 0 := by
        apply Fin.ext
        have hval := Fin.le_iff_val_le_val.mp hij
        exact Nat.eq_zero_of_le_zero hval
      exact (hi this).elim
    simp only [τ, dite_eq_right (by intro h; exact (hi h).elim),
      dite_eq_right (by intro h; exact (hj h).elim)]
    apply (S.orderEmbOfFin rfl).monotone
    apply Fin.le_iff_val_le_val.mpr
    simp only [Fin.val_pred]
    exact Nat.sub_le_sub_right (Fin.le_iff_val_le_val.mp hij) 1
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hgrid := IsSubordinatorLM.hasLaw_orderedGrid_of_same_levy
    hX hY S.card τ hτ hτ0
  let e : Fin n → Fin S.card := fun i => (S.orderIsoOfFin rfl).symm ⟨t i, hmem i⟩
  let H : (Fin S.card → ℝ) → (Fin n → ℝ) := fun z i => z (e i)
  have hH : Measurable H := by fun_prop
  have hXsorted : AEMeasurable (fun ω (i : Fin S.card) => X (τ i.succ) ω) P := hgrid.1
  have hYsorted : AEMeasurable (fun ω (i : Fin S.card) => Y (τ i.succ) ω) P' := by
    exact (aemeasurable_pi_iff.mpr fun i => IsSubordinatorLM.aemeasurable_eval hY (τ i.succ))
  have hXreindex : (fun (ω : Ω) (i : Fin n) => X (t i) ω) =
      fun ω => H (fun j => X (τ j.succ) ω) := by
    funext ω i
    dsimp [H, e, τ]
    have he : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨t i, hmem i⟩) = t i := by
      rw [← Finset.coe_orderIsoOfFin_apply]
      exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨t i, hmem i⟩)
    exact congrArg (fun u : ℝ≥0 => X u ω) he.symm
  have hYreindex : (fun (ω : Ω') (i : Fin n) => Y (t i) ω) =
      fun ω => H (fun j => Y (τ j.succ) ω) := by
    funext ω i
    dsimp [H, e, τ]
    have he : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨t i, hmem i⟩) = t i := by
      rw [← Finset.coe_orderIsoOfFin_apply]
      exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨t i, hmem i⟩)
    exact congrArg (fun u : ℝ≥0 => Y u ω) he.symm
  have hmap : P.map (fun ω => H (fun j => X (τ j.succ) ω)) =
      P'.map (fun ω => H (fun j => Y (τ j.succ) ω)) := by
    calc
      _ = (P.map (fun ω (j : Fin S.card) => X (τ j.succ) ω)).map H :=
        (hH.aemeasurable.map_map_of_aemeasurable hXsorted).symm
      _ = (P'.map (fun ω (j : Fin S.card) => Y (τ j.succ) ω)).map H :=
        congrArg (fun μ : Measure (Fin S.card → ℝ) => μ.map H) hgrid.2
      _ = _ := hH.aemeasurable.map_map_of_aemeasurable hYsorted
  refine ⟨(hH.comp_aemeasurable hXsorted).congr ?_, ?_⟩
  · filter_upwards [] with ω
    exact congrFun hXreindex.symm ω
  · rw [hXreindex, hYreindex]
    exact hmap

end LISPowerLaw.Proofs.Subordinator

end
