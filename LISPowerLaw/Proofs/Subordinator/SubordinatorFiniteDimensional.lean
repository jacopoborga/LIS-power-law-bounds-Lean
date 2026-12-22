module

public import LISPowerLaw.Proofs.Subordinator.SubordinatorLaw

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- Successive differences on a finite ordered grid telescope over every initial segment. -/
theorem fin_sum_Iic_adjacent_sub {n : ℕ} (i : Fin n) (f : Fin (n + 1) → ℝ) :
    (∑ j ∈ Finset.Iic i, (f j.succ - f j.castSucc)) = f i.succ - f 0 := by
  simpa using Fin.sum_Iic_sub i f

/-- Equal independent-increment laws transfer to any finite vector represented by prefix sums. -/
theorem IsSubordinatorLM.hasLaw_prefixVector_of_same_levy
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    (hX : IsSubordinatorLM X P ν) (hY : IsSubordinatorLM Y P' ν)
    (n : ℕ) (a b v : Fin n → ℝ≥0)
    (hab : ∀ i, a i ≤ b i)
    (hsep : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i)
    (hXprefix : ∀ᵐ ω ∂P, ∀ i,
      X (v i) ω = ∑ j ∈ Finset.Iic i, (X (b j) ω - X (a j) ω))
    (hYprefix : ∀ᵐ ω ∂P', ∀ i,
      Y (v i) ω = ∑ j ∈ Finset.Iic i, (Y (b j) ω - Y (a j) ω)) :
    HasLaw (fun (ω : Ω) (i : Fin n) => X (v i) ω)
      (P'.map (fun (ω : Ω') (i : Fin n) => Y (v i) ω)) P := by
  let DX : Fin n → Ω → ℝ := fun i ω => X (b i) ω - X (a i) ω
  let DY : Fin n → Ω' → ℝ := fun i ω => Y (b i) ω - Y (a i) ω
  let G : (Fin n → ℝ) → (Fin n → ℝ) := fun p i => ∑ j ∈ Finset.Iic i, p j
  have hIncLaw := IsSubordinatorLM.hasLaw_incrementVector_of_same_levy
    hX hY n a b hab hsep
  have hIncMap : P.map (fun ω i => DX i ω) = P'.map (fun ω i => DY i ω) := by
    calc
      P.map (fun ω i => DX i ω) =
          P.map (fun ω i => X (a i + (b i - a i)) ω - X (a i) ω) := by
        congr 1
        funext ω i
        simp [DX, add_tsub_cancel_of_le (hab i)]
      _ = P'.map (fun ω i => Y (a i + (b i - a i)) ω - Y (a i) ω) := hIncLaw.map_eq
      _ = P'.map (fun ω i => DY i ω) := by
        congr 1
        funext ω i
        simp [DY, add_tsub_cancel_of_le (hab i)]
  have hDX : AEMeasurable (fun ω i => DX i ω) P :=
    aemeasurable_pi_iff.mpr fun i =>
      (IsSubordinatorLM.aemeasurable_eval hX (b i)).sub
        (IsSubordinatorLM.aemeasurable_eval hX (a i))
  have hDY : AEMeasurable (fun ω i => DY i ω) P' :=
    aemeasurable_pi_iff.mpr fun i =>
      (IsSubordinatorLM.aemeasurable_eval hY (b i)).sub
        (IsSubordinatorLM.aemeasurable_eval hY (a i))
  have hG : Measurable G := by fun_prop
  have hGmap : P.map (fun ω => G (fun i => DX i ω)) =
      P'.map (fun ω => G (fun i => DY i ω)) := by
    calc
      _ = (P.map (fun ω i => DX i ω)).map G :=
        (hG.aemeasurable.map_map_of_aemeasurable hDX).symm
      _ = (P'.map (fun ω i => DY i ω)).map G := congrArg (fun μ : Measure (Fin n → ℝ) => μ.map G) hIncMap
      _ = _ := hG.aemeasurable.map_map_of_aemeasurable hDY
  have hXeq : (fun ω => G (fun i => DX i ω)) =ᵐ[P]
      (fun (ω : Ω) (i : Fin n) => X (v i) ω) := by
    filter_upwards [hXprefix] with ω hω
    funext i
    exact (hω i).symm
  have hYeq : (fun ω => G (fun i => DY i ω)) =ᵐ[P']
      (fun (ω : Ω') (i : Fin n) => Y (v i) ω) := by
    filter_upwards [hYprefix] with ω hω
    funext i
    exact (hω i).symm
  have hXm : AEMeasurable (fun (ω : Ω) (i : Fin n) => X (v i) ω) P :=
    aemeasurable_pi_iff.mpr fun i => IsSubordinatorLM.aemeasurable_eval hX (v i)
  refine ⟨hXm, ?_⟩
  calc
    P.map (fun (ω : Ω) (i : Fin n) => X (v i) ω) =
        P.map (fun ω => G (fun i => DX i ω)) := (Measure.map_congr hXeq).symm
    _ = P'.map (fun ω => G (fun i => DY i ω)) := hGmap
    _ = P'.map (fun (ω : Ω') (i : Fin n) => Y (v i) ω) := Measure.map_congr hYeq

/-- Equal subordinators have equal finite-dimensional laws on any ordered finite time grid. -/
theorem IsSubordinatorLM.hasLaw_orderedGrid_of_same_levy
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    (hX : IsSubordinatorLM X P ν) (hY : IsSubordinatorLM Y P' ν)
    (n : ℕ) (τ : Fin (n + 1) → ℝ≥0) (hτ : Monotone τ) (hτ0 : τ 0 = 0) :
    HasLaw (fun (ω : Ω) (i : Fin n) => X (τ i.succ) ω)
      (P'.map (fun (ω : Ω') (i : Fin n) => Y (τ i.succ) ω)) P := by
  let a : Fin n → ℝ≥0 := fun i => τ i.castSucc
  let b : Fin n → ℝ≥0 := fun i => τ i.succ
  let v : Fin n → ℝ≥0 := fun i => τ i.succ
  have hab : ∀ i, a i ≤ b i := by
    intro i
    exact hτ (Fin.castSucc_le_succ i)
  have hsep : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij' | hji'
    · left
      apply hτ
      apply Fin.le_iff_val_le_val.mpr
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    · right
      apply hτ
      apply Fin.le_iff_val_le_val.mpr
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
  have hXprefix : ∀ᵐ ω ∂P, ∀ i,
      X (v i) ω = ∑ j ∈ Finset.Iic i, (X (b j) ω - X (a j) ω) := by
    filter_upwards [hX.2.1] with ω hω
    intro i
    have htel := fin_sum_Iic_adjacent_sub i (fun k => X (τ k) ω)
    rw [hτ0, hω.1] at htel
    simpa [a, b, v] using htel.symm
  have hYprefix : ∀ᵐ ω ∂P', ∀ i,
      Y (v i) ω = ∑ j ∈ Finset.Iic i, (Y (b j) ω - Y (a j) ω) := by
    filter_upwards [hY.2.1] with ω hω
    intro i
    have htel := fin_sum_Iic_adjacent_sub i (fun k => Y (τ k) ω)
    rw [hτ0, hω.1] at htel
    simpa [a, b, v] using htel.symm
  simpa [v] using
    IsSubordinatorLM.hasLaw_prefixVector_of_same_levy hX hY n a b v hab hsep
      hXprefix hYprefix

end LISPowerLaw.Proofs.Subordinator

end
