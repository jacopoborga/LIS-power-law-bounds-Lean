module

public import LISPowerLaw.Proofs.Regularity.BrownianGerm

/-! # One-sided minima and Hausdorff dimension

Proof of Lemma 2.1(e), source lines 688–718.

* For the lower bound, use the last visit to each intermediate height before
  a higher point. Its right-hand minimum property puts it in the exceptional
  set. The Hölder image bound then gives dimension at least the exponent.
* For the upper bound, group right minima by a fixed positive window. A cell
  containing such a time has a small downward fluctuation from its right
  endpoint by Hölder continuity. Brownian scaling and reflection bound this
  probability linearly in the fluctuation threshold. Fatou's lemma bounds the
  Hausdorff cost of the covers. Reverse time for the left minima.
* Obtain the Hölder exponents below one half by dyadic chaining. Transfer the
  upper bound to the bridge by conditioning on the independent terminal value
  with either sign. Each sign preserves one direction of minima. Translate the
  two pieces of the Vervaat rotation separately and discard the finite seam.
  Use continuous path laws and compact approximation for the final transfer. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.HausdorffDim

open LISPowerLaw MeasureTheory ProbabilityTheory Filter Topology Set
open scoped unitInterval ENNReal NNReal

noncomputable section

open Regularity

/-- One-sided minima, including the two endpoints. -/
def exceptional (f : I → ℝ) := {t : I | ¬ IsRegularPoint f t}


/-- Last-passage times witness every level strictly between the initial
value and any larger value. -/
theorem levels_subset_image {f : I → ℝ} (hf : Continuous f) (b : I) :
    Ioo (f 0) (f b) ⊆ f '' exceptional f := by
  intro y hy
  let A := Icc (0 : I) b ∩ f ⁻¹' Iic y
  have hA : IsCompact A := isCompact_Icc.inter_right (isClosed_Iic.preimage hf)
  have hn : A.Nonempty := ⟨0, ⟨le_rfl, bot_le⟩, hy.1.le⟩
  obtain ⟨t, ht, hmax⟩ := hA.exists_isMaxOn hn (continuous_id.continuousOn)
  have hty : f t ≤ y := ht.2
  have htb : t < b := lt_of_le_of_ne ht.1.2 (by
    rintro rfl
    exact hy.2.not_ge hty)
  have hlast (s : I) (hs : t < s) (hsb : s ≤ b) : y < f s := by
    by_contra! h
    exact hs.not_ge (hmax (show s ∈ A from ⟨⟨bot_le, hsb⟩, h⟩))
  obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc htb.le hf.continuousOn
    (show y ∈ Icc (f t) (f b) from ⟨hty, hy.2.le⟩)
  have hts : t = s := hs.1.eq_of_not_lt (fun h => (hlast s h hs.2).ne hsy.symm)
  refine ⟨t, ?_, hts ▸ hsy⟩
  intro hreg
  obtain ⟨u, htu, hu, hfu⟩ := (hreg ((b : ℝ) - t) (sub_pos.mpr htb)).2
  have hub : u ≤ b := by change (u : ℝ) ≤ b; linarith
  exact (hlast u htu hub).not_ge (hfu.le.trans hty)

theorem dimH_levels {f : I → ℝ} (hf : Continuous f) {b : I} (hb : f 0 < f b) :
    dimH (f '' exceptional f) = 1 := by
  have hn := interior_mono (levels_subset_image hf b)
  rw [isOpen_Ioo.interior_eq] at hn
  simpa using Real.dimH_of_nonempty_interior ((nonempty_Ioo.mpr hb).mono hn)

/-- A translation on a subset preserves its dimension in the interval. -/
theorem dimH_translate {s : Set I} {g : I → I} {a : ℝ}
    (h : ∀ t ∈ s, (g t : ℝ) = a + t) : dimH (g '' s) = dimH s := by
  have hi : Isometry (fun t : I => (t : ℝ)) := isometry_subtypeVal
  have ha : Isometry (fun t : ℝ => a + t) := by
    apply Isometry.of_dist_eq
    intro x y
    simp [Real.dist_eq]
  rw [← hi.dimH_image (g '' s), image_image]
  have heq : (fun t : I => (g t : ℝ)) '' s = (fun t : ℝ => a + t) '' ((↑) '' s : Set ℝ) := by
    rw [image_image]
    exact image_congr h
  rw [heq, ha.dimH_image, hi.dimH_image]

/-- The cut of a cyclic rotation costs only a finite set. -/
theorem dimH_rotate (τ : I) (s : Set I) :
    dimH (rotateUnitInterval τ '' s) = dimH s := by
  let A := {t ∈ s | (τ : ℝ) + t < 1}
  let B := {t ∈ s | 1 ≤ (τ : ℝ) + t ∧ (τ : ℝ) + t < 2}
  let E := s ∩ {1}
  have hE : E.Finite := (finite_singleton _).subset inter_subset_right
  have hA : dimH (rotateUnitInterval τ '' A) = dimH A :=
    dimH_translate (a := τ) fun t ht =>
      rotateUnitInterval_eq_of_add_lt (add_nonneg τ.2.1 t.2.1) ht.2
  have hB : dimH (rotateUnitInterval τ '' B) = dimH B := by
    apply dimH_translate (a := (τ : ℝ) - 1)
    intro t ht
    rw [rotateUnitInterval_eq_of_add_gt_one ht.2.1 ht.2.2]
    ring
  have hs : s = A ∪ B ∪ E := by
    ext t
    constructor
    · intro ht
      rcases lt_or_ge ((τ : ℝ) + t) 1 with h|h
      · exact Or.inl (Or.inl ⟨ht,h⟩)
      by_cases ht1 : (t : ℝ) = 1
      · exact Or.inr ⟨ht, Subtype.ext ht1⟩
      exact Or.inl (Or.inr ⟨ht,h,by linarith [t.2.2.lt_of_ne ht1, τ.2.2]⟩)
    · rintro ((h|h)|h) <;> exact h.1
  conv_lhs => rw [hs, image_union, image_union, dimH_union, dimH_union, hA, hB,
    (hE.image _).dimH_zero]
  conv_rhs => rw [hs, dimH_union, dimH_union, hE.dimH_zero]


theorem dimH_vervaat_le (f : C(I, ℝ)) :
    dimH (exceptional (vervaat f)) ≤ dimH (exceptional f) := by
  let τ := firstArgmin f
  let E : Set I := {0, 1, unitInterval.symm τ}
  have hE : E.Finite := by simp [E]
  have hsub : rotateUnitInterval τ '' exceptional (vervaat f) ⊆
      exceptional f ∪ rotateUnitInterval τ '' E := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases h : t ∈ E
    · exact Or.inr ⟨t, h, rfl⟩
    simp [E] at h
    have h0 : 0 < (t : ℝ) := t.2.1.lt_of_ne (fun he => h.1 (Subtype.ext he.symm))
    have h1 : (t : ℝ) < 1 := t.2.2.lt_of_ne (fun he => h.2.1 (Subtype.ext he))
    have hs : (τ : ℝ) + t ≠ 1 := by
      intro he
      apply h.2.2
      apply Subtype.ext
      rw [unitInterval.coe_symm_eq]
      linarith
    exact Or.inl fun hr => ht (isRegularPoint_cyclicShiftUnitInterval h0 h1 hs hr)
  have hd := dimH_mono hsub
  rwa [dimH_rotate, dimH_union, (hE.image _).dimH_zero, max_eq_left (show (0 : ℝ≥0∞) ≤ dimH (exceptional f) from bot_le)] at hd

theorem le_dimH_vervaat {f : C(I, ℝ)} {C r : ℝ≥0} (hr : 0 < r)
    (h : HolderWith C r f) (hv : Continuous (vervaat f))
    {b : I} (hb : vervaat f 0 < vervaat f b) :
    (r : ℝ≥0∞) ≤ dimH (exceptional (vervaat f)) := by
  let τ := firstArgmin f
  let s := exceptional (vervaat f)
  have hi : Isometry (fun x : ℝ => x - f τ) := by
    apply Isometry.of_dist_eq
    intro x y
    simp [Real.dist_eq]
  have hd := h.dimH_image_le hr (rotateUnitInterval τ '' s)
  rw [dimH_rotate, ← hi.dimH_image, image_image, image_image] at hd
  change dimH (vervaat f '' exceptional (vervaat f)) ≤ _ at hd
  rw [dimH_levels hv hb, ENNReal.le_div_iff_mul_le (Or.inl (by positivity))
    (Or.inl ENNReal.coe_ne_top), one_mul] at hd
  exact hd

end

end LISPowerLaw.Proofs.Paper.HausdorffDim

end
