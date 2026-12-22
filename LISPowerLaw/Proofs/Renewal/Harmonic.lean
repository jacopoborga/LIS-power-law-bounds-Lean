module

public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace LISPowerLaw.Proofs.Renewal

/-- Compactness of a pointwise bounded sequence with a common Lipschitz constant. -/
theorem lipschitz_subseq {K : ℝ≥0} (f : ℕ → ℝ → ℝ) (hf : ∀ n, LipschitzWith K (f n))
    (b : ℝ → ℝ) (hb : ∀ n t, |f n t| ≤ b t) :
    ∃ (g : ℝ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ LipschitzWith K g ∧
      ∀ t, Tendsto (fun n => f (φ n) t) atTop (𝓝 (g t)) := by
  let S : Set C(ℝ, ℝ) := {g | LipschitzWith K g ∧ ∀ t, |g t| ≤ b t}
  have hc : IsCompact (ContinuousMap.toFun '' S) := by
    have he : ContinuousMap.toFun '' S =
        (Set.univ.pi fun t => Icc (-b t) (b t)) ∩
        ⋂ x : ℝ, ⋂ y : ℝ, {g : ℝ → ℝ | dist (g x) (g y) ≤ K * dist x y} := by
      ext g
      simp only [mem_image, mem_inter_iff, Set.mem_pi, mem_univ, forall_const,
        mem_Icc, mem_iInter, mem_ofPred_eq]
      constructor
      · rintro ⟨u, ⟨hu, hbu⟩, rfl⟩
        exact ⟨fun t => abs_le.mp (hbu t), hu.dist_le_mul⟩
      · rintro ⟨h, hd⟩
        have hl : LipschitzWith K g := LipschitzWith.of_dist_le_mul hd
        exact ⟨⟨g, hl.continuous⟩, ⟨hl, fun t => abs_le.mpr (h t)⟩, rfl⟩
    rw [he]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le ((continuous_apply x).dist (continuous_apply y)) continuous_const)
  have hS : IsCompact S := ArzelaAscoli.isCompact_of_equicontinuous S hc
    (LipschitzWith.uniformEquicontinuous _ K fun i => i.property.1).equicontinuous
  let u : ℕ → C(ℝ, ℝ) := fun n => ⟨f n, (hf n).continuous⟩
  obtain ⟨g, hg, φ, hφ, hl⟩ := hS.tendsto_subseq (x := u) (fun n => ⟨hf n, hb n⟩)
  exact ⟨g, φ, hφ, hg.1, fun t =>
    ((continuous_eval_const (F := C(ℝ, ℝ)) t).tendsto g).comp hl⟩

theorem lipschitz_translate {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) (x : ℝ) :
    LipschitzWith K (fun t => f (x + t)) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simpa only [dist_add_left] using hf.dist_le_mul (x + a) (x + b)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : ℝ≥0} {f : ℝ → ℝ} {B : ℝ}

theorem integrable_bounded_shift (hc : Continuous f) (hb : ∀ t, |f t| ≤ B) (x : ℝ) :
    Integrable (fun y => f (x - y)) μ := by
  exact (integrable_const B).mono' (by fun_prop)
    (.of_forall fun y => by simpa only [Real.norm_eq_abs] using hb (x - y))

/-- A bounded harmonic function attaining its maximum has the same value
after any backward step in the support of its increment law. -/
theorem harmonic_max_step (hc : Continuous f) (hb : ∀ t, |f t| ≤ B)
    (he : ∀ t, (∫ y, f (t - y) ∂μ) = f t)
    (x : ℝ) (hm : ∀ t, f t ≤ f x) {a : ℝ} (ha : a ∈ μ.support) :
    f (x - a) = f x := by
  have hi : Integrable (fun y => f x - f (x - y)) μ :=
    (integrable_const _).sub (integrable_bounded_shift hc hb x)
  have hz : (∫ y, f x - f (x - y) ∂μ) = 0 := by
    rw [integral_sub (integrable_const _) (integrable_bounded_shift hc hb x), he]
    simp
  have hae := (integral_eq_zero_iff_of_nonneg (fun y => sub_nonneg.mpr (hm (x - y))) hi).mp hz
  apply Measure.support_subset_of_isClosed
    (t := {y | f (x - y) = f x}) (isClosed_eq (by fun_prop) continuous_const) _ ha
  filter_upwards [hae] with y hy
  exact (sub_eq_zero.mp hy).symm

/-- Taking a limit of translates preserves boundedness and harmonicity. -/
theorem harmonic_subseq (hf : LipschitzWith K f) (hb : ∀ t, |f t| ≤ B)
    (he : ∀ t, (∫ y, f (t - y) ∂μ) = f t) (x : ℕ → ℝ) :
    ∃ (g : ℝ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Continuous g ∧ (∀ t, |g t| ≤ B) ∧
      (∀ t, (∫ y, g (t - y) ∂μ) = g t) ∧
      ∀ t, Tendsto (fun n => f (x (φ n) + t)) atTop (𝓝 (g t)) := by
  obtain ⟨g, φ, hp, hg, ht⟩ := lipschitz_subseq (fun n t => f (x n + t))
    (fun n => lipschitz_translate hf _) (fun _ => B) (fun _ _ => hb _)
  refine ⟨g, φ, hp, hg.continuous, fun t => le_of_tendsto (ht t).abs
    (.of_forall fun _ => hb _), ?_, ht⟩
  intro t
  have hlim := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n y => f (x (φ n) + (t - y))) (f := fun y => g (t - y))
    (fun _ => B) (fun n => by have := hf.continuous; fun_prop) (integrable_const _)
    (fun _ => .of_forall fun _ => by rw [Real.norm_eq_abs]; exact hb _)
    (.of_forall fun y => ht (t - y))
  simp only [← add_sub_assoc, he] at hlim
  exact tendsto_nhds_unique hlim (ht t)

/-- Apply the maximum principle to the difference across a support point.
A positive supremum would force unbounded linear growth along a backward orbit. -/
theorem harmonic_le_step (hf : LipschitzWith K f) (hb : ∀ t, |f t| ≤ B)
    (he : ∀ t, (∫ y, f (t - y) ∂μ) = f t) {a : ℝ} (ha : a ∈ μ.support) (x : ℝ) :
    f x ≤ f (x - a) := by
  let D := fun t => f t - f (t - a)
  have hD : BddAbove (range D) := by
    refine ⟨B + B, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp [D]
    linarith [(abs_le.mp (hb t)).2, (abs_le.mp (hb (t - a))).1]
  obtain ⟨u, -, hu, hur⟩ := exists_seq_tendsto_sSup (range_nonempty D) hD
  choose z hz using hur
  obtain ⟨g, φ, hp, hg, hbg, heg, ht⟩ := harmonic_subseq hf hb he z
  let d := fun t => g t - g (t - a)
  have hd (t : ℝ) : Tendsto (fun n => D (z (φ n) + t)) atTop (𝓝 (d t)) := by
    simpa only [D, d, add_sub_assoc] using (ht t).sub (ht (t - a))
  have h0 : d 0 = sSup (range D) := by
    apply tendsto_nhds_unique (hd 0)
    simp only [add_zero, hz]
    exact hu.comp hp.tendsto_atTop
  have hm (t : ℝ) : d t ≤ d 0 := by
    rw [h0]
    exact le_of_tendsto (hd t) (.of_forall fun _ => le_csSup hD (mem_range_self _))
  have hbd (t : ℝ) : |d t| ≤ B + B :=
    (abs_sub _ _).trans (add_le_add (hbg _) (hbg _))
  have hed (t : ℝ) : (∫ y, d (t - y) ∂μ) = d t := by
    dsimp only [d]
    simp_rw [sub_right_comm t _ a]
    rw [integral_sub (integrable_bounded_shift hg hbg t)
      (integrable_bounded_shift hg hbg (t - a)), heg, heg]
  have horbit (n : ℕ) : d (-(n : ℝ) * a) = d 0 ∧
      g (-(n : ℝ) * a) = g 0 - n * d 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, show -((n : ℝ) + 1) * a = -n * a - a by ring]
      refine ⟨(harmonic_max_step (f := d) (by unfold d; fun_prop) hbd hed _
        (fun t => (hm t).trans_eq ih.1.symm) ha).trans ih.1, ?_⟩
      have h := ih.1
      change g _ - g _ = d 0 at h
      linarith [ih.2]
  have hnonpos : d 0 ≤ 0 := by
    by_contra! hpos
    obtain ⟨n, hn⟩ := exists_nat_gt ((g 0 + B) / d 0)
    linarith [(div_lt_iff₀ hpos).mp hn, (horbit n).2, (abs_le.mp (hbg (-n * a))).1]
  exact sub_nonpos.mp ((le_csSup hD (mem_range_self x)).trans (h0.symm.le.trans hnonpos))

/-- Any subgroup carrying the support of a non-arithmetic law is dense. -/
theorem dense_of_nonlattice (ν : Measure ℝ)
    (hn : ∀ r : ℝ, 0 < r → ν {y | ∀ k : ℤ, y ≠ k * r} ≠ 0)
    (H : AddSubgroup ℝ) (hH : ν.support ⊆ H) : Dense (H : Set ℝ) := by
  refine H.dense_or_isCyclic.resolve_right ?_
  intro hc
  obtain ⟨a, ha⟩ := H.isAddCyclic_iff_exists_zmultiples_eq.mp hc
  obtain ⟨r, hr, h⟩ : ∃ r : ℝ, 0 < r ∧ ∀ y ∈ H, ∃ k : ℤ, y = k * r := by
    by_cases h0 : a = 0
    · refine ⟨1, zero_lt_one, fun y hy => ?_⟩
      rw [← ha, h0] at hy
      exact ⟨0, by simpa using hy⟩
    refine ⟨|a|, abs_pos.mpr h0, fun y hy => ?_⟩
    rw [← ha] at hy
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    rcases le_total 0 a with h | h
    · exact ⟨k, by rw [abs_of_nonneg h, zsmul_eq_mul]⟩
    · exact ⟨-k, by rw [abs_of_nonpos h, zsmul_eq_mul, Int.cast_neg, neg_mul_neg]⟩
  apply hn r hr
  apply measure_mono_null _ Measure.measure_compl_support
  intro y hy hs
  obtain ⟨k, hk⟩ := h y (hH hs)
  exact hy k hk

/-- The Choquet–Deny conclusion for bounded Lipschitz functions on the line. -/
theorem harmonic_constant (hf : LipschitzWith K f) (hb : ∀ t, |f t| ≤ B)
    (he : ∀ t, (∫ y, f (t - y) ∂μ) = f t)
    (hn : ∀ r : ℝ, 0 < r → μ {y | ∀ k : ℤ, y ≠ k * r} ≠ 0) (x : ℝ) :
    f x = f 0 := by
  let H : AddSubgroup ℝ := {
    carrier := {a | ∀ t, f (t - a) = f t}
    zero_mem' := fun t => by simp
    add_mem' := by
      intro a b ha hb t
      rw [← sub_sub, hb, ha]
    neg_mem' := by
      intro a ha t
      simpa using (ha (t + a)).symm }
  have hneg (t : ℝ) : (∫ y, -f (t - y) ∂μ) = -f t := by rw [integral_neg, he]
  have hH : μ.support ⊆ H := by
    intro a ha t
    refine le_antisymm ?_ (harmonic_le_step hf hb he ha t)
    exact neg_le_neg_iff.mp (harmonic_le_step (f := fun s => -f s) hf.neg
      (fun s => by simpa using hb s) hneg ha t)
  have hd := dense_of_nonlattice μ hn H hH
  have hs : (H : Set ℝ) ⊆ {t | f t = f 0} := fun t ht => by
    simpa using (show f (t - t) = f t from ht t).symm
  exact closure_minimal hs (isClosed_eq hf.continuous continuous_const) (hd x)

end LISPowerLaw.Proofs.Renewal

end
