module

public import LISPowerLaw.Proofs.Renewal.ShiftedRenewalMass

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace LISPowerLaw.Proofs.Renewal

/-- The first partial sum above `x` occurs at index `n`. -/
def renewalFirstCrossing {Ω : Type*} (X : ℕ → Ω → ℝ) (x : ℝ) (n : ℕ) : Set Ω :=
  {ω | renewalSum X n ω > x ∧ ∀ k ∈ Finset.range n, renewalSum X k ω ≤ x}

/-- Nonnegative increments make renewal partial sums monotone. -/
theorem renewalSum_mono_of_nonneg_at {Ω : Type*} (X : ℕ → Ω → ℝ)
    (ω : Ω) {k l : ℕ} (hX : ∀ i ∈ Finset.range l, 0 ≤ X i ω)
    (hkl : k ≤ l) :
    renewalSum X k ω ≤ renewalSum X l ω := by
  have hdecomp : renewalSum X l ω = renewalSum X k ω +
      ∑ i ∈ Finset.range (l - k), X (k + i) ω := by
    rw [renewalSum, renewalSum, show l = k + (l - k) by omega,
      Finset.sum_range_add]
    simp [Nat.add_sub_of_le hkl]
  rw [hdecomp]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hki : k + i < l := by omega
  exact hX (k + i) (Finset.mem_range.mpr hki)

/-- For nonnegative increments it suffices to check the preceding partial sum
to identify the first crossing. -/
theorem mem_renewalFirstCrossing_iff_adjacent {Ω : Type*}
    (X : ℕ → Ω → ℝ) (x : ℝ) (j : ℕ) (ω : Ω)
    (hX : ∀ i ∈ Finset.range j, 0 ≤ X i ω) :
    ω ∈ renewalFirstCrossing X x j ↔
      renewalSum X j ω > x ∧ (j = 0 ∨ renewalSum X (j - 1) ω ≤ x) := by
  constructor
  · intro hj
    refine ⟨hj.1, ?_⟩
    by_cases hj0 : j = 0
    · exact Or.inl hj0
    · right
      have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      exact hj.2 (j - 1) (Finset.mem_range.mpr (Nat.sub_lt hjpos Nat.zero_lt_one))
  · rintro ⟨hj, hprev⟩
    refine ⟨hj, ?_⟩
    intro k hk
    rcases hprev with hj0 | hprev
    · subst j
      simp at hk
    · have hkj : k ≤ j - 1 := by
        have hk' := Finset.mem_range.mp hk
        omega
      have hXtail : ∀ i ∈ Finset.range (j - 1), 0 ≤ X i ω := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        exact hX i (Finset.mem_range.mpr (by omega))
      exact (renewalSum_mono_of_nonneg_at X ω hXtail hkj).trans hprev

/-- The crossing event factors from an independent future tail once it is
reduced to the preceding and current partial sums. -/
theorem renewalFirstCrossing_tail_factor_of_indepFun {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hnonneg : ∀ i, 0 ≤ᵐ[P] X i)
    (x h : ℝ) (j k : ℕ)
    (hindep : (fun ω => (renewalSum X j ω, renewalSum X (j - 1) ω)) ⟂ᵢ[P]
      (fun ω => ∑ i ∈ Finset.range k, X (j + i) ω)) :
    P (renewalFirstCrossing X x j ∩
        {ω | (∑ i ∈ Finset.range k, X (j + i) ω) ≤ h}) =
      P (renewalFirstCrossing X x j) *
        P {ω | (∑ i ∈ Finset.range k, X (j + i) ω) ≤ h} := by
  let F : Ω → ℝ × ℝ := fun ω =>
    (renewalSum X j ω, renewalSum X (j - 1) ω)
  let G : Ω → ℝ := fun ω => ∑ i ∈ Finset.range k, X (j + i) ω
  let A : Set (ℝ × ℝ) := {p | p.1 > x ∧ (j = 0 ∨ p.2 ≤ x)}
  let B : Set ℝ := {y | y ≤ h}
  have hA : MeasurableSet A := by
    have hfirst : MeasurableSet {p : ℝ × ℝ | p.1 > x} :=
      measurableSet_lt measurable_const measurable_fst
    by_cases hj : j = 0
    · simp [A, hj, hfirst]
    · have hprev : MeasurableSet {p : ℝ × ℝ | p.2 ≤ x} :=
        measurableSet_le measurable_snd measurable_const
      have hInt : {p : ℝ × ℝ | p.1 > x ∧ (j = 0 ∨ p.2 ≤ x)} =
          {p | p.1 > x} ∩ {p | p.2 ≤ x} := by
        ext p
        simp [hj]
      change MeasurableSet {p : ℝ × ℝ | p.1 > x ∧ (j = 0 ∨ p.2 ≤ x)}
      rw [hInt]
      exact hfirst.inter hprev
  have hB : MeasurableSet B := by
    exact measurableSet_le measurable_id measurable_const
  have hcrossAe : renewalFirstCrossing X x j =ᵐ[P] F ⁻¹' A := by
    have hfinite : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range j, 0 ≤ X i ω :=
      (Filter.eventually_all_finset (Finset.range j)).2 fun i hi => hnonneg i
    filter_upwards [hfinite] with ω hω
    change (ω ∈ renewalFirstCrossing X x j) ↔ F ω ∈ A
    simpa [F, A] using mem_renewalFirstCrossing_iff_adjacent X x j ω hω
  have hcrossTailAe : renewalFirstCrossing X x j ∩ {ω | G ω ≤ h} =ᵐ[P]
      (F ⁻¹' A) ∩ (G ⁻¹' B) := by
    filter_upwards [hcrossAe] with ω hω
    simp only [Set.mem_inter_iff, Set.mem_preimage, A, B, F, G] at hω ⊢
    simp [hω]
  have hEq := hindep.measure_inter_preimage_eq_mul A B hA hB
  calc
    P (renewalFirstCrossing X x j ∩ {ω | G ω ≤ h}) = P ((F ⁻¹' A) ∩ (G ⁻¹' B)) :=
      measure_congr hcrossTailAe
    _ = P (F ⁻¹' A) * P (G ⁻¹' B) := hEq
    _ = P (renewalFirstCrossing X x j) * P {ω | G ω ≤ h} := by
      rw [measure_congr hcrossAe]
      simp [G, B]

/-- The adjacent renewal partial sums use only the finite increment prefix,
which is independent of any fixed finite block of future increments. -/
theorem renewal_adjacentSums_indep_shiftedSum {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (j k : ℕ) :
    (fun ω => (renewalSum X j ω, renewalSum X (j - 1) ω)) ⟂ᵢ[P]
      (fun ω => ∑ i ∈ Finset.range k, X (j + i) ω) := by
  let S := Finset.range j
  let T := (Finset.range k).image (fun i => j + i)
  let F : Ω → (i : S) → ℝ := fun ω i => X i ω
  let G : Ω → (i : T) → ℝ := fun ω i => X i ω
  have hdisj : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i hi hTi
    have hi' : i < j := by simpa [S] using hi
    have hTi' : ∃ q ∈ Finset.range k, j + q = i := by
      simpa [T, Finset.mem_image, Finset.mem_range] using hTi
    obtain ⟨q, hq, hqi⟩ := hTi'
    have hji : j ≤ i := by omega
    exact (not_lt_of_ge hji) hi'
  have htuple : F ⟂ᵢ[P] G := by
    simpa [F, G, S, T] using
      (hindep.indepFun_finset S T hdisj hX)
  let prefixExtension : ((i : S) → ℝ) → ℕ → ℝ := fun v i =>
    if hi : i ∈ S then v ⟨i, hi⟩ else 0
  let phi : ((i : S) → ℝ) → ℝ × ℝ := fun v =>
    (∑ i ∈ Finset.range j, prefixExtension v i,
      ∑ i ∈ Finset.range (j - 1), prefixExtension v i)
  let tailExtension : ((i : T) → ℝ) → ℕ → ℝ := fun v q =>
    if hq : q ∈ Finset.range k then
      v ⟨j + q, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩ else 0
  let psi : ((i : T) → ℝ) → ℝ := fun v =>
    ∑ q ∈ Finset.range k, tailExtension v q
  have hphi : Measurable phi := by
    dsimp [phi]
    fun_prop
  have hpsi : Measurable psi := by
    dsimp [psi]
    fun_prop
  have hcomp := htuple.comp hphi hpsi
  have hpref (ω : Ω) (n : ℕ) (hn : n ≤ j) :
      (∑ i ∈ Finset.range n, prefixExtension (F ω) i) = renewalSum X n ω := by
    simp only [renewalSum]
    apply Finset.sum_congr rfl
    intro i hi
    have hij : i < j := lt_of_lt_of_le (Finset.mem_range.mp hi) hn
    simp [prefixExtension, F, S, hij]
  have hpair : (fun ω => (renewalSum X j ω, renewalSum X (j - 1) ω)) = phi ∘ F := by
    funext ω
    change (renewalSum X j ω, renewalSum X (j - 1) ω) =
      (∑ i ∈ Finset.range j, prefixExtension (F ω) i,
        ∑ i ∈ Finset.range (j - 1), prefixExtension (F ω) i)
    exact Prod.ext (hpref ω j le_rfl).symm (hpref ω (j - 1) (Nat.sub_le j 1)).symm
  have htailSum (ω : Ω) :
      (∑ i ∈ Finset.range k, tailExtension (G ω) i) =
        ∑ i ∈ Finset.range k, X (j + i) ω := by
    apply Finset.sum_congr rfl
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    simp [tailExtension, G, T, hik]
  have htail : (fun ω => ∑ i ∈ Finset.range k, X (j + i) ω) = psi ∘ G := by
    funext ω
    exact (htailSum ω).symm
  rw [hpair, htail]
  exact hcomp

/-- Under the renewal hypotheses, a first-crossing event is independent of any
fixed shifted-tail event. -/
theorem renewalFirstCrossing_shiftedTail_factor {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hnonneg : ∀ i, 0 ≤ᵐ[P] X i)
    (x h : ℝ) (j k : ℕ) :
    P (renewalFirstCrossing X x j ∩
        {ω | (∑ i ∈ Finset.range k, X (j + i) ω) ≤ h}) =
      P (renewalFirstCrossing X x j) *
        P {ω | (∑ i ∈ Finset.range k, X (j + i) ω) ≤ h} := by
  exact renewalFirstCrossing_tail_factor_of_indepFun P X hnonneg x h j k
    (renewal_adjacentSums_indep_shiftedSum P X hX hindep j k)

theorem measurableSet_renewalFirstCrossing {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (x : ℝ) (n : ℕ) :
    MeasurableSet (renewalFirstCrossing X x n) := by
  have hprev : MeasurableSet (⋂ k ∈ Finset.range n,
      {ω | renewalSum X k ω ≤ x}) :=
    Finset.measurableSet_biInter (Finset.range n) fun k hk =>
      measurableSet_le (measurable_renewalSum X hX k) measurable_const
  have hcurr : MeasurableSet {ω | renewalSum X n ω > x} :=
    measurableSet_lt measurable_const (measurable_renewalSum X hX n)
  rw [show renewalFirstCrossing X x n =
      {ω | renewalSum X n ω > x} ∩ ⋂ k ∈ Finset.range n,
        {ω | renewalSum X k ω ≤ x} by
      ext ω
      simp [renewalFirstCrossing]]
  exact hcurr.inter hprev

theorem pairwise_disjoint_renewalFirstCrossing {Ω : Type*}
    (X : ℕ → Ω → ℝ) (x : ℝ) :
    Pairwise fun i j => Disjoint (renewalFirstCrossing X x i)
      (renewalFirstCrossing X x j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro ω hi hj
  rcases lt_or_gt_of_ne hij with hij' | hji'
  · exact (not_lt_of_ge (hj.2 i (Finset.mem_range.mpr hij'))) hi.1
  · exact (not_lt_of_ge (hi.2 j (Finset.mem_range.mpr hji'))) hj.1

/-- The total probability of all first-crossing events is at most one. -/
theorem tsum_renewalFirstCrossing_le_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (x : ℝ) :
    ∑' j : ℕ, P (renewalFirstCrossing X x j) ≤ 1 := by
  have hdisj := pairwise_disjoint_renewalFirstCrossing X x
  have hmeas (j : ℕ) := measurableSet_renewalFirstCrossing X hX x j
  calc
    ∑' j : ℕ, P (renewalFirstCrossing X x j) =
        P (⋃ j : ℕ, renewalFirstCrossing X x j) := (measure_iUnion hdisj hmeas).symm
    _ ≤ P Set.univ := measure_mono (Set.subset_univ _)
    _ = 1 := measure_univ

/-- Cauchy multiplication for extended nonnegative series, written using the
finite range antidiagonal on `ℕ`. -/
theorem ENNReal_tsum_mul_tsum_eq_tsum_sum_range
    (p b : ℕ → ENNReal) :
    (∑' j : ℕ, p j) * ∑' k : ℕ, b k =
      ∑' n : ℕ, ∑ j ∈ Finset.range (n + 1), p j * b (n - j) := by
  calc
    (∑' j : ℕ, p j) * ∑' k : ℕ, b k = ∑' j : ℕ, p j * ∑' k : ℕ, b k :=
      (ENNReal.tsum_mul_right).symm
    _ = ∑' j : ℕ, ∑' k : ℕ, p j * b k := by
      congr 1
      funext j
      exact (ENNReal.tsum_mul_left).symm
    _ = ∑' z : ℕ × ℕ, p z.1 * b z.2 := tsum_prod.symm
    _ = ∑' z : Σ n : ℕ, Finset.HasAntidiagonal.antidiagonal n,
          p ((z.2 : ℕ × ℕ).1) * b ((z.2 : ℕ × ℕ).2) := by
      simpa [Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd] using
        (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
          (fun z : ℕ × ℕ => p z.1 * b z.2)).symm
    _ = ∑' n : ℕ, ∑' z : Finset.HasAntidiagonal.antidiagonal n,
          p z.1.1 * b z.1.2 := by
      exact tsum_sigma (fun (n : ℕ)
        (z : Finset.HasAntidiagonal.antidiagonal n) => p z.1.1 * b z.1.2)
    _ = ∑' n : ℕ, ∑ z ∈ Finset.HasAntidiagonal.antidiagonal n,
          p z.1 * b z.2 := by
      congr 1
      funext n
      exact Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal n)
        (fun z => p z.1 * b z.2)
    _ = ∑' n : ℕ, ∑ j ∈ Finset.range (n + 1), p j * b (n - j) := by
      apply tsum_congr
      intro n
      simpa only [Nat.succ_eq_add_one] using
        (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i k => p i * b k) n)

/-- Every partial sum strictly above `x` belongs to exactly one first-crossing event. -/
theorem exists_renewalFirstCrossing_of_sum_gt {Ω : Type*}
    (X : ℕ → Ω → ℝ) (x : ℝ) (n : ℕ) (ω : Ω)
    (hn : x < renewalSum X n ω) :
    ∃ j ≤ n, ω ∈ renewalFirstCrossing X x j := by
  let S := (Finset.range (n + 1)).filter fun k => x < renewalSum X k ω
  have hSne : S.Nonempty := by
    refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n), hn⟩⟩
  let j := S.min' hSne
  have hjS : j ∈ S := Finset.min'_mem S hSne
  have hjle : j ≤ n := by
    have : j ∈ Finset.range (n + 1) := (Finset.mem_filter.mp hjS).1
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp this)
  refine ⟨j, hjle, ?_⟩
  have hjgt : x < renewalSum X j ω := (Finset.mem_filter.mp hjS).2
  refine ⟨hjgt, ?_⟩
  intro k hk
  by_contra hnot
  have hgt : x < renewalSum X k ω := lt_of_not_ge hnot
  have hkS : k ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hk) (Nat.lt_succ_of_le hjle)), hgt⟩
  have hjk : j ≤ k := Finset.min'_le S k hkS
  exact (not_lt_of_ge hjk) (Finset.mem_range.mp hk)

/-- After the first crossing, a renewal point in the same interval has a tail
sum no larger than the interval width. -/
theorem renewal_tail_sum_le_of_mem_Ioc {Ω : Type*}
    (X : ℕ → Ω → ℝ) (x h : ℝ) (n j : ℕ) (ω : Ω)
    (hj : ω ∈ renewalFirstCrossing X x j)
    (hjn : j ≤ n)
    (hn : renewalSum X n ω ∈ Set.Ioc x (x + h)) :
    (∑ i ∈ Finset.range (n - j), X (j + i) ω) ≤ h := by
  have hdecomp : renewalSum X n ω = renewalSum X j ω +
      ∑ i ∈ Finset.range (n - j), X (j + i) ω := by
    rw [renewalSum, renewalSum, show n = j + (n - j) by omega,
      Finset.sum_range_add]
    simp [Nat.add_sub_of_le hjn]
  have hupper : renewalSum X n ω ≤ x + h := hn.2
  have hcross : x < renewalSum X j ω := hj.1
  rw [hdecomp] at hupper
  linarith

/-- A renewal point in an interval is charged to its first crossing and the
remaining tail. Under independence of those two events, this gives a finite
convolution bound for the interval mass. -/
theorem renewal_Ioc_term_le_firstCrossing_sum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hnonneg : ∀ i, 0 ≤ᵐ[P] X i) (x h : ℝ) (n : ℕ) :
    P {ω | renewalSum X n ω ∈ Set.Ioc x (x + h)} ≤
      ∑ j ∈ Finset.range (n + 1),
        P (renewalFirstCrossing X x j) *
          P {ω | (∑ i ∈ Finset.range (n - j), X (j + i) ω) ≤ h} := by
  let A : ℕ → Set Ω := fun j => renewalFirstCrossing X x j ∩
    {ω | (∑ i ∈ Finset.range (n - j), X (j + i) ω) ≤ h}
  have hsub : {ω | renewalSum X n ω ∈ Set.Ioc x (x + h)} ⊆
      ⋃ j ∈ Finset.range (n + 1), A j := by
    intro ω hω
    obtain ⟨j, hjn, hj⟩ := exists_renewalFirstCrossing_of_sum_gt X x n ω hω.1
    have ht := renewal_tail_sum_le_of_mem_Ioc X x h n j ω hj hjn hω
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨
      Finset.mem_range.mpr (Nat.lt_succ_of_le hjn), ⟨hj, ht⟩⟩⟩
  calc
    P {ω | renewalSum X n ω ∈ Set.Ioc x (x + h)} ≤ P (⋃ j ∈ Finset.range (n + 1), A j) :=
      measure_mono hsub
    _ ≤ ∑ j ∈ Finset.range (n + 1), P (A j) := measure_biUnion_finset_le _ _
    _ = ∑ j ∈ Finset.range (n + 1),
        P (renewalFirstCrossing X x j) *
          P {ω | (∑ i ∈ Finset.range (n - j), X (j + i) ω) ≤ h} := by
      apply Finset.sum_congr rfl
      intro j hj
      exact renewalFirstCrossing_shiftedTail_factor P X hX hindep hnonneg
        x h j (n - j)

/-- Summing the first-crossing convolution gives a uniform bound for the total
renewal mass in any translated interval. -/
theorem renewal_Ioc_mass_le_laplace_geometric {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hnonneg : ∀ i, 0 ≤ᵐ[P] X i)
    (hnonlattice : ∀ r : ℝ, 0 < r →
      P {ω | ∀ k : ℤ, X 0 ω ≠ k * r} ≠ 0)
    (x h : ℝ) :
    ∑' n : ℕ, P {ω | renewalSum X n ω ∈ Set.Ioc x (x + h)} ≤
      ENNReal.ofReal (Real.exp h) *
        (1 - ENNReal.ofReal (∫ ω, Real.exp (-X 0 ω) ∂P))⁻¹ := by
  let p : ℕ → ENNReal := fun j => P (renewalFirstCrossing X x j)
  let r : ENNReal := ENNReal.ofReal (∫ ω, Real.exp (-X 0 ω) ∂P)
  let c : ENNReal := ENNReal.ofReal (Real.exp h)
  have hq_nonneg : 0 ≤ ∫ ω, Real.exp (-X 0 ω) ∂P :=
    integral_nonneg fun ω => (Real.exp_pos _).le
  have hq_lt_one : ∫ ω, Real.exp (-X 0 ω) ∂P < 1 :=
    integral_exp_neg_lt_one P (X 0) (hX 0) (hnonneg 0) hnonlattice
  have hr_lt_one : r < 1 := by
    dsimp [r]
    exact ENNReal.ofReal_lt_one.mpr hq_lt_one
  have hp_le_one : ∑' j : ℕ, p j ≤ 1 := by
    simpa [p] using tsum_renewalFirstCrossing_le_one P X hX x
  let b : ℕ → ENNReal := fun k => c * r ^ k
  have hterm (n : ℕ) :
      P {ω | renewalSum X n ω ∈ Set.Ioc x (x + h)} ≤
        ∑ j ∈ Finset.range (n + 1), p j * b (n - j) := by
    calc
      P {ω | renewalSum X n ω ∈ Set.Ioc x (x + h)} ≤
          ∑ j ∈ Finset.range (n + 1), p j *
            P {ω | (∑ i ∈ Finset.range (n - j), X (j + i) ω) ≤ h} := by
        simpa [p] using renewal_Ioc_term_le_firstCrossing_sum
          P X hX hindep hnonneg x h n
      _ ≤ ∑ j ∈ Finset.range (n + 1), p j * b (n - j) := by
        apply Finset.sum_le_sum
        intro j hj
        have ht := shifted_renewal_term_le_laplace_bound P X hX hindep hident
          hnonneg j (n - j) h
        have hconvert : ENNReal.ofReal
            (Real.exp h * (∫ ω, Real.exp (-X 0 ω) ∂P) ^ (n - j)) =
            ENNReal.ofReal (Real.exp h) *
              (ENNReal.ofReal (∫ ω, Real.exp (-X 0 ω) ∂P)) ^ (n - j) := by
          rw [ENNReal.ofReal_mul (Real.exp_nonneg h), ENNReal.ofReal_pow
            (integral_nonneg fun ω => (Real.exp_pos _).le)]
        have hmul : p j *
            P {ω | (∑ i ∈ Finset.range (n - j), X (j + i) ω) ≤ h} ≤ p j * b (n - j) := by
          calc
            _ ≤ p j * ENNReal.ofReal
                (Real.exp h * (∫ ω, Real.exp (-X 0 ω) ∂P) ^ (n - j)) := by gcongr
            _ = p j * b (n - j) := by rw [hconvert]
        exact hmul
  have hcauchy :
      (∑' j : ℕ, p j) * ∑' k : ℕ, b k =
        ∑' n : ℕ, ∑ j ∈ Finset.range (n + 1), p j * b (n - j) := by
    exact ENNReal_tsum_mul_tsum_eq_tsum_sum_range p b
  calc
    ∑' n : ℕ, P {ω | renewalSum X n ω ∈ Set.Ioc x (x + h)} ≤
        ∑' n : ℕ, ∑ j ∈ Finset.range (n + 1), p j * b (n - j) :=
      tsum_le_tsum fun n => hterm n
    _ = (∑' j : ℕ, p j) * ∑' k : ℕ, b k := hcauchy.symm
    _ ≤ 1 * ∑' k : ℕ, b k := by gcongr
    _ = c * ∑' k : ℕ, r ^ k := by
      dsimp [b, c]
      rw [ENNReal.tsum_mul_left]
      simp only [one_mul]
    _ = ENNReal.ofReal (Real.exp h) * (1 -
        ENNReal.ofReal (∫ ω, Real.exp (-X 0 ω) ∂P))⁻¹ := by
      rw [ENNReal.tsum_geometric]
end LISPowerLaw.Proofs.Renewal

end
