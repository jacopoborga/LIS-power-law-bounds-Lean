module

public import LISPowerLaw.Proofs.PoissonRM.GroupedVector
public import LISPowerLaw.Proofs.PoissonRM.CountLaw

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {N : Ω → Measure α} {P : Measure Ω} {μ : Measure α} [SigmaFinite μ]

def finArrayMeasurableEquiv (m n : ℕ) :
    (Fin m → Fin n → ℝ) ≃ᵐ (Fin (m * n) → ℝ) := by
  let e : (Fin m → Fin n → ℝ) ≃ (Fin (m * n) → ℝ) :=
    { toFun := fun x q => x (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
      invFun := fun y i j => y (finProdFinEquiv (i, j))
      left_inv := by intro x; funext i j; simp
      right_inv := by
        intro y
        funext q
        exact congrArg y (finProdFinEquiv.apply_symm_apply q) }
  refine MeasurableEquiv.mk e ?_ ?_
  · apply measurable_pi_iff.mpr
    intro q
    exact (measurable_pi_apply (finProdFinEquiv.symm q).2).comp
      (measurable_pi_apply (finProdFinEquiv.symm q).1)
  · apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact measurable_pi_apply (finProdFinEquiv (i, j))

private theorem finArray_box_eq_pi (m n : ℕ) :
    Set.Icc (0 : Fin m → Fin n → ℝ) 1 =
      Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : Fin n → ℝ) 1) := by
  ext z
  simp only [Set.mem_Icc, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro hz i
    exact ⟨hz.1 i, hz.2 i⟩
  · intro hz
    exact ⟨fun i j => (hz i).1 j, fun i j => (hz i).2 j⟩

private theorem finArray_box_preimage (m n : ℕ) :
    (finArrayMeasurableEquiv m n) ⁻¹' (Set.Icc (0 : Fin (m * n) → ℝ) 1) =
      Set.Icc (0 : Fin m → Fin n → ℝ) 1 := by
  ext z
  change ((∀ q, 0 ≤ finArrayMeasurableEquiv m n z q) ∧
      (∀ q, finArrayMeasurableEquiv m n z q ≤ 1)) ↔
    ((∀ i j, 0 ≤ z i j) ∧ (∀ i j, z i j ≤ 1))
  constructor
  · intro hz
    constructor <;> intro i j
    · have hi := hz.1 (finProdFinEquiv (i, j))
      change 0 ≤ z (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 at hi
      simpa only [Equiv.symm_apply_apply] using hi
    · have hi := hz.2 (finProdFinEquiv (i, j))
      change z (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 ≤ 1 at hi
      simpa only [Equiv.symm_apply_apply] using hi
  · intro hz
    constructor <;> intro q
    · let p := finProdFinEquiv.symm q
      have hi := hz.1 p.1 p.2
      change 0 ≤ z (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
      have hq : finProdFinEquiv p = q := finProdFinEquiv.apply_symm_apply q
      rw [← hq]
      simpa only [Equiv.symm_apply_apply] using hi
    · let p := finProdFinEquiv.symm q
      have hi := hz.2 p.1 p.2
      change z (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 ≤ 1
      have hq : finProdFinEquiv p = q := finProdFinEquiv.apply_symm_apply q
      rw [← hq]
      simpa only [Equiv.symm_apply_apply] using hi

set_option linter.style.haveILetI false in
/-- The transformed count vectors on disjoint finite-mass blocks have a product law, even when
queries inside one block overlap. -/
theorem IsLaplacePRM.map_exp_count_vectors_blocks
    (hN : IsLaplacePRM N P μ) {m n : ℕ} (B : Fin m → Set α)
    (hB : ∀ i, MeasurableSet (B i)) (hdisj : Pairwise (Function.onFun Disjoint B))
    (hμB : ∀ i, μ (B i) < ∞) (C : Fin m → Fin n → Set α)
    (hC : ∀ i j, MeasurableSet (C i j)) :
    P.map (fun ω i j => Real.exp (-((N ω (C i j ∩ B i)).toReal))) =
      Measure.pi (fun i => P.map (fun ω j =>
        Real.exp (-((N ω (C i j ∩ B i)).toReal)))) := by
  classical
  let X : Fin m → Ω → Fin n → ℝ := fun i ω j =>
    Real.exp (-((N ω (C i j ∩ B i)).toReal))
  let Y : Ω → Fin m → Fin n → ℝ := fun ω i => X i ω
  let Q : Measure (Fin m → Fin n → ℝ) := Measure.pi (fun i => P.map (X i))
  let e := finArrayMeasurableEquiv m n
  have hX : ∀ i, AEMeasurable (X i) P := by
    intro i
    exact IsLaplacePRM.aemeasurable_exp_count_vector hN
      (fun j => C i j ∩ B i) (fun j => (hC i j).inter (hB i))
      (fun j => (measure_mono Set.inter_subset_right).trans_lt (hμB i))
  have hY : AEMeasurable Y P := aemeasurable_pi_iff.mpr hX
  have hYflat : AEMeasurable (fun ω => e (Y ω)) P := e.measurable.comp_aemeasurable hY
  haveI : IsProbabilityMeasure P := hN.1
  haveI : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  have hQflat : AEMeasurable e Q := e.measurable.aemeasurable
  have hpoly (k : Fin (m * n) → ℕ) :
      Measurable (fun z : Fin (m * n) → ℝ => ∏ q, z q ^ k q) := by fun_prop
  have hprod (z : Fin m → Fin n → ℝ) (k : Fin (m * n) → ℕ) :
      ∏ q, (e z q) ^ k q = ∏ i, ∏ j, z i j ^ k (finProdFinEquiv (i, j)) := by
    calc
      ∏ q, (e z q) ^ k q = ∏ p : Fin m × Fin n,
          (e z (finProdFinEquiv p)) ^ k (finProdFinEquiv p) :=
        Fintype.prod_equiv finProdFinEquiv.symm _ _ (by
          intro q
          rw [finProdFinEquiv.apply_symm_apply])
      _ = ∏ i, ∏ j, z i j ^ k (finProdFinEquiv (i, j)) := by
        rw [Fintype.prod_prod_type]
        apply Finset.prod_congr rfl
        intro i hi
        apply Finset.prod_congr rfl
        intro j hj
        rw [show e z (finProdFinEquiv (i, j)) = z i j by
          change z (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
            (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = _
          rw [Equiv.symm_apply_apply]]
  have hMom : ∀ k : Fin (m * n) → ℕ,
      ∫ z, ∏ q, z q ^ k q ∂P.map (fun ω => e (Y ω)) =
      ∫ z, ∏ q, z q ^ k q ∂Q.map e := by
    intro k
    rw [integral_map hYflat (hpoly k).aestronglyMeasurable,
      integral_map hQflat (hpoly k).aestronglyMeasurable]
    let k' : Fin m → Fin n → ℕ := fun i j => k (finProdFinEquiv (i, j))
    have hsource := IsLaplacePRM.integral_mixed_exp_count_moment_blocks_eq_prod hN
      B hB hdisj hμB C hC k'
    calc
      ∫ ω, ∏ q, (e (Y ω) q) ^ k q ∂P =
          ∫ ω, ∏ i, ∏ j, (X i ω j) ^ k' i j ∂P := by
        apply integral_congr_ae
        filter_upwards with ω
        simpa [Y, X, k'] using hprod (Y ω) k
      _ = ∏ i, ∫ ω, ∏ j, (X i ω j) ^ k' i j ∂P := by
        simpa [X, k'] using hsource
      _ = ∫ z, ∏ q, (e z q) ^ k q ∂Q := by
        symm
        calc
          ∫ z, ∏ q, (e z q) ^ k q ∂Q =
              ∫ z, ∏ i, ∏ j, z i j ^ k' i j ∂Q := by
            apply integral_congr_ae
            filter_upwards with z
            simpa [k'] using hprod z k
          _ = ∏ i, ∫ z : Fin n → ℝ, ∏ j, z j ^ k' i j ∂P.map (X i) := by
            simpa [Q, k'] using
              (MeasureTheory.integral_fintype_prod_eq_prod
                (fun i (z : Fin n → ℝ) => ∏ j, z j ^ k' i j))
          _ = ∏ i, ∫ ω, ∏ j, (X i ω j) ^ k' i j ∂P := by
            apply Finset.prod_congr rfl
            intro i hi
            rw [integral_map (hX i) (by fun_prop :
              Measurable (fun z : Fin n → ℝ => ∏ j, z j ^ k' i j)).aestronglyMeasurable]
  have hsourceSupport : (P.map (fun ω => e (Y ω))) (Set.Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hYflat
      (MeasurableSet.compl measurableSet_Icc)]
    have hpre : (fun ω => e (Y ω)) ⁻¹' (Set.Icc (0 : Fin (m * n) → ℝ) 1)ᶜ =
        Y ⁻¹' (Set.Icc (0 : Fin m → Fin n → ℝ) 1)ᶜ := by
      ext ω
      have hh := congrArg (fun s : Set (Fin m → Fin n → ℝ) => Y ω ∈ s)
        (finArray_box_preimage m n)
      simp only [Set.mem_preimage] at hh
      exact not_congr (Iff.of_eq hh)
    rw [hpre]
    have hmatrix := IsLaplacePRM.map_exp_count_array_blocks_compl_Icc_eq_zero
      hN B hB hμB C hC
    rw [Measure.map_apply_of_aemeasurable hY (MeasurableSet.compl measurableSet_Icc)] at hmatrix
    exact hmatrix
  have hrowbox : ∀ i, (P.map (X i)) (Set.Icc 0 1) = 1 := by
    intro i
    have hcompl := IsLaplacePRM.map_exp_count_vector_compl_Icc_eq_zero hN
      (fun j => C i j ∩ B i) (fun j => (hC i j).inter (hB i))
      (fun j => (measure_mono Set.inter_subset_right).trans_lt (hμB i))
    have hIcc : MeasurableSet (Set.Icc (0 : Fin n → ℝ) 1) := measurableSet_Icc
    have hsum := measure_add_measure_compl (μ := P.map (X i)) hIcc
    rw [hcompl, measure_univ] at hsum
    simpa using hsum
  have hbox : Q (Set.Icc (0 : Fin m → Fin n → ℝ) 1) = 1 := by
    rw [finArray_box_eq_pi]
    rw [Measure.pi_pi]
    simp [hrowbox]
  have htargetSupport : (Q.map e) (Set.Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hQflat
      (MeasurableSet.compl measurableSet_Icc)]
    rw [Set.preimage_compl, finArray_box_preimage]
    rw [measure_compl (by rw [finArray_box_eq_pi]; measurability) (measure_ne_top Q _)]
    rw [measure_univ, hbox]
    simp
  have hunique := measure_eq_of_moments_eq_pi hsourceSupport htargetSupport hMom
  have hmap : P.map (fun ω => e (Y ω)) = Q.map e := hunique
  have hmatrix : P.map Y = Q := by
    apply e.map_measurableEquiv_injective
    calc
      (P.map Y).map e = P.map (fun ω => e (Y ω)) :=
        AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hY
      _ = Q.map e := hmap
  simpa [Y, Q] using hmatrix

set_option linter.style.haveILetI false in
/-- Exponentially transformed count vectors on disjoint finite-mass blocks are independent. -/
theorem IsLaplacePRM.iIndepFun_exp_count_vectors_blocks
    (hN : IsLaplacePRM N P μ) {m n : ℕ} (B : Fin m → Set α)
    (hB : ∀ i, MeasurableSet (B i)) (hdisj : Pairwise (Function.onFun Disjoint B))
    (hμB : ∀ i, μ (B i) < ∞) (C : Fin m → Fin n → Set α)
    (hC : ∀ i j, MeasurableSet (C i j)) :
    iIndepFun (fun i ω j => Real.exp (-((N ω (C i j ∩ B i)).toReal))) P := by
  classical
  haveI : IsProbabilityMeasure P := hN.1
  have hmeas : ∀ i, AEMeasurable
      (fun ω j => Real.exp (-((N ω (C i j ∩ B i)).toReal))) P := by
    intro i
    exact IsLaplacePRM.aemeasurable_exp_count_vector hN
      (fun j => C i j ∩ B i) (fun j => (hC i j).inter (hB i))
      (fun j => (measure_mono Set.inter_subset_right).trans_lt (hμB i))
  exact (iIndepFun_iff_map_fun_eq_pi_map hmeas).2
    (IsLaplacePRM.map_exp_count_vectors_blocks hN B hB hdisj hμB C hC)

set_option linter.style.haveILetI false in
/-- Raw finite count vectors on disjoint finite-mass blocks are independent, including overlapping
queries within a block. -/
theorem IsLaplacePRM.iIndepFun_count_vectors_blocks
    (hN : IsLaplacePRM N P μ) {m n : ℕ} (B : Fin m → Set α)
    (hB : ∀ i, MeasurableSet (B i)) (hdisj : Pairwise (Function.onFun Disjoint B))
    (hμB : ∀ i, μ (B i) < ∞) (C : Fin m → Fin n → Set α)
    (hC : ∀ i j, MeasurableSet (C i j)) :
    iIndepFun (fun i ω j => N ω (C i j ∩ B i)) P := by
  classical
  let D : Fin m → Fin n → Set α := fun i j => C i j ∩ B i
  let T : ℝ≥0∞ → ℝ := fun x => Real.exp (-x.toReal)
  let U : ℝ → ℝ≥0∞ := fun y =>
    if y = 0 then ∞ else ENNReal.ofReal (-Real.log y)
  let V : (Fin n → ℝ) → (Fin n → ℝ≥0∞) := fun x j => U (x j)
  let X : Fin m → Ω → Fin n → ℝ := fun i ω j => T (N ω (D i j))
  have hXind := IsLaplacePRM.iIndepFun_exp_count_vectors_blocks hN
    B hB hdisj hμB C hC
  have hD : ∀ i j, MeasurableSet (D i j) := fun i j => (hC i j).inter (hB i)
  have hμD : ∀ i j, μ (D i j) < ∞ := by
    intro i j
    exact (measure_mono Set.inter_subset_right).trans_lt (hμB i)
  have hFinite : ∀ᵐ ω ∂P, ∀ i j, N ω (D i j) ≠ ∞ := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    let g : α → ℝ := (D i j).indicator (fun _ => (1 : ℝ))
    have hgm : Measurable g := measurable_const.indicator (hD i j)
    have hg0 : ∀ x, 0 ≤ g x := by
      intro x
      by_cases hx : x ∈ D i j <;> simp [g, hx]
    have hgi : Integrable g μ := by
      rw [integrable_indicator_iff (hD i j), integrableOn_const_iff]
      exact Or.inr (hμD i j)
    have hae := (hN.2 g hgm hg0 hgi).1
    filter_upwards [hae] with ω hω
    have hOn : IntegrableOn (fun _ : α => (1 : ℝ)) (D i j) (N ω) :=
      (integrable_indicator_iff (hD i j)).mp hω
    have hfin := (integrableOn_const_iff (μ := N ω) (s := D i j)
      (C := (1 : ℝ))).mp hOn
    have hone : ‖(1 : ℝ)‖ₑ ≠ 0 := by simp
    rcases hfin with hzero | hfin
    · exact (hone hzero).elim
    · exact (lt_top_iff_ne_top).mp hfin
  have hUmeas : Measurable U := by
    apply Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const
    exact ENNReal.measurable_ofReal.comp (measurable_neg.comp Real.measurable_log)
  have hVmeas : Measurable V := by
    apply measurable_pi_iff.mpr
    intro j
    exact hUmeas.comp (measurable_pi_apply j)
  have hUinv (x : ℝ≥0∞) (hx : x ≠ ∞) : U (T x) = x := by
    have hxpos : Real.exp (-x.toReal) ≠ 0 := Real.exp_ne_zero _
    simp [U, T, hxpos, ENNReal.ofReal_toReal hx, Real.log_exp]
  have hEq : ∀ i, (fun ω => V (X i ω)) =ᵐ[P]
      (fun ω j => N ω (D i j)) := by
    intro i
    filter_upwards [hFinite] with ω hω
    funext j
    exact hUinv _ (hω i j)
  have hInvInd : iIndepFun (fun i ω => V (X i ω)) P :=
    hXind.comp (fun _ => V) (fun _ => hVmeas)
  exact (iIndepFun_congr hEq).mp (by simpa [X, T, D] using hInvInd)

/-- Finite arrays of evaluations of restrictions to disjoint finite-mass blocks are independent,
with no disjointness requirement on queries within one block. -/
theorem IsLaplacePRM.iIndepFun_restrict_apply_array_blocks
    (hN : IsLaplacePRM N P μ) {m n : ℕ} (B : Fin m → Set α)
    (hB : ∀ i, MeasurableSet (B i)) (hdisj : Pairwise (Function.onFun Disjoint B))
    (hμB : ∀ i, μ (B i) < ∞) (C : Fin m → Fin n → Set α)
    (hC : ∀ i j, MeasurableSet (C i j)) :
    iIndepFun (fun i ω j => (N ω).restrict (B i) (C i j)) P := by
  have hcount := IsLaplacePRM.iIndepFun_count_vectors_blocks hN B hB hdisj hμB C hC
  have heq : ∀ i, (fun ω j => (N ω).restrict (B i) (C i j)) =ᵐ[P]
      (fun ω j => N ω (C i j ∩ B i)) := by
    intro i
    filter_upwards with ω
    funext j
    exact Measure.restrict_apply (hC i j)
  exact (iIndepFun_congr heq).mpr hcount

end LISPowerLaw.Proofs.PoissonRM

end
