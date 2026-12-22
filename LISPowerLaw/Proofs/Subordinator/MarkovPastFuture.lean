module

public import LISPowerLaw.Proofs.P2Mirror.Defs

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
/-- Two finite blocks of increments separated at `u` are independent under the
Markov decomposition; the first block uses only the past and the second only
uses the shifted future path. -/
theorem pastIncrements_indep_futureIncrements_of_markov [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ)
    (hmarkov : ∀ u : ℝ≥0, ∃ X' : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (X' t)) ∧
      P.map (fun ω t => X' t ω) = P.map (fun ω t => X t ω) ∧
      IndepFun (fun ω t => X' t ω) (fun ω (r : Set.Iic u) => X r ω) P ∧
      ∀ᵐ ω ∂P, ∀ v, X (u + v) ω = X u ω + X' v ω)
    (n m : ℕ) (s t : Fin n → ℝ≥0) (a b : Fin m → ℝ≥0) (u : ℝ≥0)
    (hst : ∀ i, s i ≤ t i) (htu : ∀ i, t i ≤ u)
    (hua : ∀ i, u ≤ a i) (hab : ∀ i, a i ≤ b i) :
    (fun ω i => X (t i) ω - X (s i) ω) ⟂ᵢ[P]
      (fun ω j => X (b j) ω - X (a j) ω) := by
  obtain ⟨X', hX'm, _, hind, hinc⟩ := hmarkov u
  let Past : Ω → Set.Iic u → ℝ := fun ω r => X r ω
  let Future : Ω → ℝ≥0 → ℝ := fun ω v => X' v ω
  let pastVector : (Set.Iic u → ℝ) → Fin n → ℝ := fun p i =>
    p ⟨t i, htu i⟩ - p ⟨s i, (hst i).trans (htu i)⟩
  let futureVector : (ℝ≥0 → ℝ) → Fin m → ℝ := fun p j =>
    p (b j - u) - p (a j - u)
  have hpastVector : Measurable pastVector := by
    apply measurable_pi_iff.mpr
    intro i
    exact (measurable_pi_apply (⟨t i, htu i⟩ : Set.Iic u)).sub
      (measurable_pi_apply (⟨s i, (hst i).trans (htu i)⟩ : Set.Iic u))
  have hfutureVector : Measurable futureVector := by
    apply measurable_pi_iff.mpr
    intro j
    exact (measurable_pi_apply (b j - u)).sub (measurable_pi_apply (a j - u))
  have hcomp := hind.symm.comp hpastVector hfutureVector
  have hfutureEq :
      (fun ω j => X (b j) ω - X (a j) ω) =ᵐ[P]
        fun ω j => X' (b j - u) ω - X' (a j - u) ω := by
    filter_upwards [hinc] with ω hω
    funext j
    have haeq : u + (a j - u) = a j := add_tsub_cancel_of_le (hua j)
    have hbeq : u + (b j - u) = b j := add_tsub_cancel_of_le ((hua j).trans (hab j))
    have hB : X (b j) ω = X u ω + X' (b j - u) ω := by
      calc
        X (b j) ω = X (u + (b j - u)) ω := by rw [hbeq]
        _ = X u ω + X' (b j - u) ω := hω (b j - u)
    have hA : X (a j) ω = X u ω + X' (a j - u) ω := by
      calc
        X (a j) ω = X (u + (a j - u)) ω := by rw [haeq]
        _ = X u ω + X' (a j - u) ω := hω (a j - u)
    rw [hB, hA]
    ring
  have hleft : pastVector ∘ Past = fun ω i => X (t i) ω - X (s i) ω := by
    funext ω i
    rfl
  have hright : futureVector ∘ Future =
      fun ω j => X' (b j - u) ω - X' (a j - u) ω := by
    funext ω j
    rfl
  rw [hleft, hright] at hcomp
  exact hcomp.congr (Filter.EventuallyEq.rfl) hfutureEq.symm
/-- Mutual independence of two finite blocks follows when the blocks are
independent and each block is internally mutually independent. -/
theorem iIndepFun_sum_of_independent_blocks [IsProbabilityMeasure P]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Ω → ι → ℝ) (B : Ω → κ → ℝ)
    (hAB : IndepFun A B P)
    (hA : iIndepFun (fun i ω => A ω i) P)
    (hB : iIndepFun (fun j ω => B ω j) P) :
    iIndepFun (fun (i : ι ⊕ κ) (ω : Ω) => Sum.elim (A ω) (B ω) i) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let SA := S.toLeft
  let SB := S.toRight
  let UA : Set (ι → ℝ) := {f | ∀ i ∈ SA, f i ∈ sets (Sum.inl i)}
  let UB : Set (κ → ℝ) := {f | ∀ j ∈ SB, f j ∈ sets (Sum.inr j)}
  have hUAeq : UA = ⋂ i : SA, (fun f : ι → ℝ => f i.1) ⁻¹' sets (Sum.inl i.1) := by
    ext f
    simp [UA]
  have hUA : MeasurableSet UA := by
    rw [hUAeq]
    exact MeasurableSet.iInter fun i =>
      (hsets (Sum.inl i.1) (Finset.mem_toLeft.mp i.2)).preimage (measurable_pi_apply i.1)
  have hUBeq : UB = ⋂ j : SB, (fun f : κ → ℝ => f j.1) ⁻¹' sets (Sum.inr j.1) := by
    ext f
    simp [UB]
  have hUB : MeasurableSet UB := by
    rw [hUBeq]
    exact MeasurableSet.iInter fun j =>
      (hsets (Sum.inr j.1) (Finset.mem_toRight.mp j.2)).preimage (measurable_pi_apply j.1)
  have hAevent : A ⁻¹' UA = ⋂ i ∈ SA,
      (fun ω => A ω i) ⁻¹' sets (Sum.inl i) := by
    ext ω
    simp [UA]
  have hBevent : B ⁻¹' UB = ⋂ j ∈ SB,
      (fun ω => B ω j) ⁻¹' sets (Sum.inr j) := by
    ext ω
    simp [UB]
  have hAprod : P (A ⁻¹' UA) = ∏ i ∈ SA,
      P ((fun ω => A ω i) ⁻¹' sets (Sum.inl i)) := by
    rw [hAevent]
    exact hA.measure_inter_preimage_eq_mul SA
      (sets := fun i => sets (Sum.inl i))
      (by intro i hi; exact hsets (Sum.inl i) (Finset.mem_toLeft.mp hi))
  have hBprod : P (B ⁻¹' UB) = ∏ j ∈ SB,
      P ((fun ω => B ω j) ⁻¹' sets (Sum.inr j)) := by
    rw [hBevent]
    exact hB.measure_inter_preimage_eq_mul SB
      (sets := fun j => sets (Sum.inr j))
      (by intro j hj; exact hsets (Sum.inr j) (Finset.mem_toRight.mp hj))
  have hEvent : (⋂ i ∈ S,
      (fun ω => Sum.elim (fun j => A ω j) (fun j => B ω j) i) ⁻¹' sets i) =
      A ⁻¹' UA ∩ B ⁻¹' UB := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
    constructor
    · intro h
      constructor
      · intro i hi
        exact h (Sum.inl i) (Finset.mem_toLeft.mp hi)
      · intro j hj
        exact h (Sum.inr j) (Finset.mem_toRight.mp hj)
    · rintro ⟨hAω, hBω⟩ i hi
      cases i with
      | inl i => exact hAω i (Finset.mem_toLeft.mpr hi)
      | inr j => exact hBω j (Finset.mem_toRight.mpr hi)
  calc
    P (⋂ i ∈ S,
        (fun ω => Sum.elim (fun j => A ω j) (fun j => B ω j) i) ⁻¹' sets i) =
        P (A ⁻¹' UA ∩ B ⁻¹' UB) := by rw [hEvent]
    _ = P (A ⁻¹' UA) * P (B ⁻¹' UB) :=
      hAB.measure_inter_preimage_eq_mul UA UB hUA hUB
    _ = (∏ i ∈ SA, P ((fun ω => A ω i) ⁻¹' sets (Sum.inl i))) *
        ∏ j ∈ SB, P ((fun ω => B ω j) ⁻¹' sets (Sum.inr j)) := by rw [hAprod, hBprod]
    _ = ∏ i ∈ S, P ((fun ω => Sum.elim (A ω) (B ω) i) ⁻¹' sets i) := by
      let g : ι ⊕ κ → ℝ≥0∞ := fun i =>
        P ((fun ω => Sum.elim (A ω) (B ω) i) ⁻¹' sets i)
      simpa [SA, SB, g] using
        (Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight S g).symm


/-- Mutual independence of increments holds when the intervals are already in
chronological order. -/
theorem iIndepFun_ordered_increments_of_markov [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ)
    (hmarkov : ∀ u : ℝ≥0, ∃ X' : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (X' t)) ∧
      P.map (fun ω t => X' t ω) = P.map (fun ω t => X t ω) ∧
      IndepFun (fun ω t => X' t ω) (fun ω (r : Set.Iic u) => X r ω) P ∧
      ∀ᵐ ω ∂P, ∀ v, X (u + v) ω = X u ω + X' v ω)
    (n : ℕ) (s t : Fin n → ℝ≥0) (hst : ∀ i, s i ≤ t i)
    (horder : ∀ i j, i < j → t i ≤ s j) :
    iIndepFun (fun i ω => X (t i) ω - X (s i) ω) P := by
  induction n with
  | zero => exact iIndepFun.of_subsingleton
  | succ n ih =>
    let s₀ : ℝ≥0 := s 0
    let t₀ : ℝ≥0 := t 0
    let sR : Fin n → ℝ≥0 := fun i => s i.succ
    let tR : Fin n → ℝ≥0 := fun i => t i.succ
    have hstR : ∀ i, sR i ≤ tR i := fun i => hst i.succ
    have horderR : ∀ i j, i < j → tR i ≤ sR j := by
      intro i j hij
      exact horder i.succ j.succ (by exact Nat.succ_lt_succ hij)
    have horder0 : ∀ j : Fin n, t₀ ≤ sR j := by
      intro j
      exact horder 0 j.succ (Fin.succ_pos j)
    have hrest : iIndepFun (fun i ω => X (tR i) ω - X (sR i) ω) P :=
      ih sR tR hstR horderR
    let A : Ω → Fin 1 → ℝ := fun ω _ => X t₀ ω - X s₀ ω
    let B : Ω → Fin n → ℝ := fun ω i => X (tR i) ω - X (sR i) ω
    have hABvec : A ⟂ᵢ[P] B := by
      exact pastIncrements_indep_futureIncrements_of_markov X hmarkov
        1 n (fun _ => s₀) (fun _ => t₀) sR tR t₀
        (fun _ => hst 0) (fun _ => le_rfl) horder0 hstR
    have hA : iIndepFun (fun i ω => A ω i) P := iIndepFun.of_subsingleton
    have hB : iIndepFun (fun i ω => B ω i) P := hrest
    have hsum := iIndepFun_sum_of_independent_blocks A B hABvec hA hB
    let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
      (finSumFinEquiv : Fin 1 ⊕ Fin n ≃ Fin (1 + n)) |>.trans
        (finCongr (by omega))
    have he0 : e (Sum.inl (0 : Fin 1)) = 0 := by
      apply Fin.ext
      simp [e]
    have hesucc (j : Fin n) : e (Sum.inr j) = j.succ := by
      simp [e]
    have hfamily : ∀ k, (fun ω => Sum.elim (A ω) (B ω) (e.symm k)) =ᵐ[P]
          fun ω => X (t k) ω - X (s k) ω := by
      intro k
      filter_upwards [] with ω
      rcases Fin.eq_zero_or_eq_succ k with hk | ⟨j, hk⟩
      · subst k
        have hpre : e.symm 0 = Sum.inl (0 : Fin 1) := by
          apply e.injective
          simpa using he0.symm
        simp [hpre, A, s₀, t₀]
      · subst k
        have hpre : e.symm j.succ = Sum.inr j := by
          apply e.injective
          simpa using (hesucc j).symm
        simp [hpre, B, sR, tR]
    exact iIndepFun.congr hfamily (hsum.precomp e.symm.injective)


/-- Pairwise disjoint intervals admit a reindexing in chronological order. -/
theorem exists_chronological_reindex {n : ℕ} (s t : Fin n → ℝ≥0)
    (hst : ∀ i, s i ≤ t i)
    (hdisj : ∀ i j, i ≠ j → t i ≤ s j ∨ t j ≤ s i) :
    ∃ p : Fin n ≃ Fin n, ∀ i j, i < j → t (p i) ≤ s (p j) := by
  classical
  let key : Fin n → Lex (Lex (ℝ≥0 × ℝ≥0) × Fin n) := fun i =>
    Prod.Lex.toLexOrderHom (Prod.Lex.toLexOrderHom (s i, t i), i)
  have hkey : Function.Injective key := by
    intro i j hij
    change ((s i, t i), i) = ((s j, t j), j) at hij
    exact congrArg Prod.snd hij
  let K : Finset (Lex (Lex (ℝ≥0 × ℝ≥0) × Fin n)) := Finset.univ.image key
  have hKcard : K.card = n := by
    change (Finset.univ.image key).card = n
    rw [Finset.card_image_of_injective _ hkey]
    simp
  let keyMap : Fin n → K := fun i => ⟨key i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hkeyMap : Function.Bijective keyMap := by
    constructor
    · intro i j hij
      exact hkey (congrArg Subtype.val hij)
    · intro y
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp y.property
      exact ⟨i, Subtype.ext hi⟩
  let keyEquiv : Fin n ≃ K := Equiv.ofBijective keyMap hkeyMap
  let sorted : Fin n ≃o K := K.orderIsoOfFin hKcard
  let p : Fin n ≃ Fin n := sorted.toEquiv.trans keyEquiv.symm
  refine ⟨p, ?_⟩
  intro i j hij
  have hsort := sorted.monotone (le_of_lt hij)
  have hkey_i : key (p i) = (sorted i).val := by
    have heq : keyMap (p i) = sorted i := by
      change keyEquiv (keyEquiv.symm (sorted i)) = sorted i
      exact keyEquiv.apply_symm_apply _
    exact congrArg Subtype.val heq
  have hkey_j : key (p j) = (sorted j).val := by
    have heq : keyMap (p j) = sorted j := by
      change keyEquiv (keyEquiv.symm (sorted j)) = sorted j
      exact keyEquiv.apply_symm_apply _
    exact congrArg Subtype.val heq
  have hkeyle : key (p i) ≤ key (p j) := by rw [hkey_i, hkey_j]; exact hsort
  change Prod.Lex.toLexOrderHom (Prod.Lex.toLexOrderHom (s (p i), t (p i)), p i) ≤
      Prod.Lex.toLexOrderHom (Prod.Lex.toLexOrderHom (s (p j), t (p j)), p j) at hkeyle
  rcases Prod.Lex.toLex_le_toLex.mp hkeyle with hinner | ⟨heqinner, _⟩
  · rcases Prod.Lex.toLex_lt_toLex.mp hinner with hs | ⟨hs, ht⟩
    · rcases hdisj (p i) (p j) (fun h => (ne_of_lt hij) (p.injective h)) with hleft | hright
      · exact hleft
      · exact False.elim ((not_le_of_gt hs) ((hst (p j)).trans hright))
    · rcases hdisj (p i) (p j) (fun h => (ne_of_lt hij) (p.injective h)) with hleft | hright
      · exact hleft
      · exact False.elim ((not_le_of_gt ht) (hright.trans (hst (p i))))
  · change (s (p i), t (p i)) = (s (p j), t (p j)) at heqinner
    have ⟨hs, ht⟩ := Prod.mk.inj heqinner
    rcases hdisj (p i) (p j) (fun h => (ne_of_lt hij) (p.injective h)) with hleft | hright
    · exact hleft
    · calc
        t (p i) = t (p j) := ht
        _ ≤ s (p i) := hright
        _ = s (p j) := hs

/-- Mutual independence of increments holds for pairwise disjoint intervals. -/
theorem iIndepFun_disjoint_increments_of_markov [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ)
    (hmarkov : ∀ u : ℝ≥0, ∃ X' : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (X' t)) ∧
      P.map (fun ω t => X' t ω) = P.map (fun ω t => X t ω) ∧
      IndepFun (fun ω t => X' t ω) (fun ω (r : Set.Iic u) => X r ω) P ∧
      ∀ᵐ ω ∂P, ∀ v, X (u + v) ω = X u ω + X' v ω)
    (n : ℕ) (s t : Fin n → ℝ≥0) (hst : ∀ i, s i ≤ t i)
    (hdisj : ∀ i j, i ≠ j → t i ≤ s j ∨ t j ≤ s i) :
    iIndepFun (fun i ω => X (t i) ω - X (s i) ω) P := by
  obtain ⟨p, horder⟩ := exists_chronological_reindex s t hst hdisj
  have hordered := iIndepFun_ordered_increments_of_markov X hmarkov n
    (fun i => s (p i)) (fun i => t (p i)) (fun i => hst (p i)) horder
  have hfamily : ∀ i, (fun ω => X (t (p (p.symm i))) ω - X (s (p (p.symm i))) ω) =ᵐ[P]
      fun ω => X (t i) ω - X (s i) ω := by
    intro i
    filter_upwards [] with ω
    simp
  exact iIndepFun.congr hfamily (hordered.precomp p.symm.injective)

end LISPowerLaw.Proofs.Subordinator

end
