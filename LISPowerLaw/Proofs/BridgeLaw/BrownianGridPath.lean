module

public import LISPowerLaw.Proofs.BridgeLaw.BrownianGridIncrements

/-! Reconstruct finite sampled paths from their increments. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LISPowerLaw.Proofs.BridgeLaw

/-- Extend a finite increment vector by zero after its final coordinate. -/
def gridIncrement {n : ℕ} (v : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : k < n then v ⟨k, h⟩ else 0

/-- Each extended increment coordinate depends measurably on the finite increment vector. -/
theorem measurable_gridIncrement {n : ℕ} (k : ℕ) :
    Measurable (fun v : Fin n → ℝ => gridIncrement v k) := by
  by_cases hk : k < n
  · simp [gridIncrement, hk]
    exact measurable_pi_apply (⟨k, hk⟩ : Fin n)
  · simp [gridIncrement, hk]

/-- The path starting at zero whose increments are the coordinates of `v`. -/
def gridPathOfIncrements {n : ℕ} (v : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  ∑ j ∈ Finset.range k.val, gridIncrement v j

/-- Negate increments at and after a finite grid time. -/
def gridFlipAfter {n : ℕ} (τ : Fin (n + 1)) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if τ.val ≤ i.val then -v i else v i

/-- Reflect finite grid path values after a grid time about their value at that time. -/
def gridReflectPath {n : ℕ} (τ : Fin (n + 1))
    (p : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  if τ.val ≤ k.val then 2 * p τ - p k else p k

/-- A finite grid sign flip preserves any product law with symmetric coordinate measures. -/
theorem map_gridFlipAfter_pi {n : ℕ} (τ : Fin (n + 1))
    (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hsymm : ∀ i, (μ i).map (fun x : ℝ => -x) = μ i) :
    (Measure.pi μ).map (gridFlipAfter τ) = Measure.pi μ := by
  have hcoord (i : Fin n) : AEMeasurable
      (fun x : ℝ => if τ.val ≤ i.val then -x else x) (μ i) := by
    fun_prop
  change (Measure.pi μ).map (fun v i => if τ.val ≤ i.val then -v i else v i) = _
  rw [Measure.pi_map_pi hcoord]
  congr 1
  funext i
  by_cases hi : τ.val ≤ i.val
  · simpa [hi] using hsymm i
  · simp [hi]

/-- Reflection of finite grid path values is measurable. -/
theorem measurable_gridReflectPath {n : ℕ} (τ : Fin (n + 1)) :
    Measurable (fun p : Fin (n + 1) → ℝ => gridReflectPath τ p) := by
  apply measurable_pi_iff.2
  intro k
  by_cases hk : τ.val ≤ k.val
  · simp [gridReflectPath, hk]
    fun_prop
  · simp [gridReflectPath, hk]
    exact measurable_pi_apply k

/-- The finite grid increment sign flip is measurable. -/
theorem measurable_gridFlipAfter {n : ℕ} (τ : Fin (n + 1)) :
    Measurable (fun v : Fin n → ℝ => gridFlipAfter τ v) := by
  apply measurable_pi_iff.2
  intro i
  by_cases hi : τ.val ≤ i.val <;> simp [gridFlipAfter, hi] <;> fun_prop

/-- Consecutive values of the reconstructed grid path differ by the prescribed increment. -/
theorem gridPathOfIncrements_succ {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    gridPathOfIncrements v i.succ - gridPathOfIncrements v i.castSucc = v i := by
  simp [gridPathOfIncrements, gridIncrement, Finset.sum_range_succ, i.isLt]

/-- The reconstructed path starts at zero. -/
theorem gridPathOfIncrements_zero {n : ℕ} (v : Fin n → ℝ) :
    gridPathOfIncrements v (0 : Fin (n + 1)) = 0 := by
  simp [gridPathOfIncrements]

/-- Reflection changes exactly the increments whose left endpoint is at or after the reflection
time. -/
theorem gridReflectPath_increment {n : ℕ} (τ : Fin (n + 1))
    (p : Fin (n + 1) → ℝ) (i : Fin n) :
    gridReflectPath τ p i.succ - gridReflectPath τ p i.castSucc =
      if τ.val ≤ i.val then -(p i.succ - p i.castSucc) else
        p i.succ - p i.castSucc := by
  by_cases hbefore : τ.val ≤ i.val
  · have hsucc : τ.val ≤ i.val + 1 := by omega
    simp only [gridReflectPath, Fin.val_succ, Fin.val_castSucc, hbefore, hsucc]
    simp only [ite_true]
    ring
  · by_cases hsucc : τ.val ≤ i.succ.val
    · have hsucc' : τ.val ≤ i.val + 1 := by simpa using hsucc
      have hτval : τ.val = i.val + 1 := by omega
      have hτ : τ = i.succ := Fin.ext (by simpa using hτval)
      subst τ
      have hlt : ¬(i.val + 1 ≤ i.val) := by omega
      simp [gridReflectPath, Fin.val_succ, Fin.val_castSucc, hlt]
      ring
    · have hsucc' : ¬τ.val ≤ i.val + 1 := by simpa using hsucc
      simp only [gridReflectPath, Fin.val_succ, Fin.val_castSucc,
        hbefore, hsucc']
      simp only [ite_false]

/-- Reflecting the reconstructed path is the same as reflecting its increments. -/
theorem gridPathOfIncrements_flip_eq_reflect {n : ℕ} (τ : Fin (n + 1))
    (v : Fin n → ℝ) (k : Fin (n + 1)) :
    gridPathOfIncrements (gridFlipAfter τ v) k =
      gridReflectPath τ (gridPathOfIncrements v) k := by
  induction k using Fin.induction with
  | zero =>
      by_cases hτ : τ = 0
      · subst τ
        simp [gridReflectPath, gridPathOfIncrements_zero]
      · have hval : τ.val ≠ 0 := by
          intro h
          exact hτ (Fin.ext h)
        have hτpos : ¬τ.val ≤ 0 := by omega
        simp [gridReflectPath, hτpos, gridPathOfIncrements_zero]
  | succ i ih =>
      have hleft := gridPathOfIncrements_succ (gridFlipAfter τ v) i
      simp [gridFlipAfter] at hleft
      have hright := gridReflectPath_increment τ (gridPathOfIncrements v) i
      rw [gridPathOfIncrements_succ] at hright
      linarith [ih, hleft, hright]

/-- The finite partial-sum map from increments to path values is measurable. -/
theorem measurable_gridPathOfIncrements {n : ℕ} :
    Measurable (fun v : Fin n → ℝ => gridPathOfIncrements v) := by
  apply measurable_pi_iff.2
  intro k
  simp only [gridPathOfIncrements]
  exact Finset.measurable_sum _ (by
    intro j hj
    exact measurable_gridIncrement j)

/-- Partial sums of Brownian grid increments recover each sampled value relative to the initial
sample. -/
theorem gridPathOfBrownianIncrements_eq_sample {Ω : Type*}
    {W : ℝ≥0 → Ω → ℝ} {n : ℕ} (t : Fin (n + 1) → ℝ≥0)
    (ω : Ω) (k : Fin (n + 1)) :
    gridPathOfIncrements
        (fun i : Fin n => W (t i.succ) ω - W (t i.castSucc) ω) k =
      W (t k) ω - W (t 0) ω := by
  let q : ℕ → ℝ := fun j => W (t ⟨min j n, by omega⟩) ω
  have hterm (j : ℕ) (hj : j < k.val) :
      gridIncrement (fun i : Fin n =>
        W (t i.succ) ω - W (t i.castSucc) ω) j = q (j + 1) - q j := by
    have hjn : j < n := by omega
    simp [gridIncrement, hjn, q, Nat.min_eq_left (show j ≤ n by omega)]
  change (∑ j ∈ Finset.range k.val, gridIncrement (fun i : Fin n =>
      W (t i.succ) ω - W (t i.castSucc) ω) j) = _
  rw [Finset.sum_congr rfl (fun j hj => hterm j (Finset.mem_range.mp hj))]
  rw [Finset.sum_range_sub]
  simp [q, Nat.min_eq_left (show k.val ≤ n by omega)]

/-- The reconstructed path law is invariant under reflection at any fixed grid time when the
increment coordinates have symmetric product laws. -/
theorem map_gridPathOfIncrements_reflect {n : ℕ} (τ : Fin (n + 1))
    (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hsymm : ∀ i, (μ i).map (fun x : ℝ => -x) = μ i) :
    ((Measure.pi μ).map gridPathOfIncrements).map (gridReflectPath τ) =
      (Measure.pi μ).map gridPathOfIncrements := by
  rw [Measure.map_map (measurable_gridReflectPath τ) measurable_gridPathOfIncrements]
  have hcomp : (fun v : Fin n → ℝ =>
      gridReflectPath τ (gridPathOfIncrements v)) =
      (fun v => gridPathOfIncrements (gridFlipAfter τ v)) := by
    funext v
    exact (funext (gridPathOfIncrements_flip_eq_reflect τ v)).symm
  change (Measure.pi μ).map
    (fun v => gridReflectPath τ (gridPathOfIncrements v)) = _
  rw [hcomp]
  change (Measure.pi μ).map (gridPathOfIncrements ∘ gridFlipAfter τ) = _
  rw [← Measure.map_map measurable_gridPathOfIncrements (measurable_gridFlipAfter τ)]
  rw [map_gridFlipAfter_pi τ μ hsymm]

/-- Centered Brownian samples on a finite monotone grid have the law obtained by summing a
product-Gaussian increment vector. -/
theorem hasLaw_brownian_grid_path_centered {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (n : ℕ)
    (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) :
    HasLaw (fun (ω : Ω) (i : Fin (n + 1)) => W (t i) ω - W (t 0) ω)
      ((Measure.pi fun i : Fin n => gaussianReal 0
        (nnDist (t i.succ).val (t i.castSucc).val)).map gridPathOfIncrements) P := by
  let μ : Fin n → Measure ℝ := fun i =>
    gaussianReal 0 (nnDist (t i.succ).val (t i.castSucc).val)
  let X : Ω → Fin n → ℝ := fun ω i =>
    W (t i.succ) ω - W (t i.castSucc) ω
  have hinc : HasLaw X (Measure.pi μ) P := by
    simpa [X, μ] using hasLaw_brownian_grid_increments hW n t ht
  have hsum : HasLaw (gridPathOfIncrements : (Fin n → ℝ) → Fin (n + 1) → ℝ)
      ((Measure.pi μ).map gridPathOfIncrements) (Measure.pi μ) :=
    ⟨measurable_gridPathOfIncrements.aemeasurable, rfl⟩
  have h := HasLaw.comp hsum hinc
  have hEq : (fun (ω : Ω) (i : Fin (n + 1)) => W (t i) ω - W (t 0) ω) =
      fun ω i => gridPathOfIncrements (X ω) i := by
    funext ω i
    symm
    exact gridPathOfBrownianIncrements_eq_sample t ω i
  rw [hEq]
  simpa [X, μ, Function.comp_def] using h
end LISPowerLaw.Proofs.BridgeLaw

end
