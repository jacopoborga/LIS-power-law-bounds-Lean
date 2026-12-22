module

public import LISPowerLaw.Proofs.Branching.OutsideInvariant
public import LISPowerLaw.Frozen.D98_cellSignRelation
public import LISPowerLaw.Frozen.S99_subExcursion_zero_one
public import LISPowerLaw.Proofs.ExcursionRegularity.Split
public import LISPowerLaw.Proofs.PoissonMarking.Reindex

/-! Disintegrate marks at fixed path and tags, before applying the one-tag path identity. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Branching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal
open TagBranching Classical

noncomputable section

open ExcursionRegularity PoissonMarking

def markLaw (p : I) := Measure.infinitePi fun _ : ℕ =>
  bernoulliMeasure Sign.plus Sign.minus p

instance (p : I) : IsProbabilityMeasure (markLaw p) := by unfold markLaw; infer_instance

theorem full_iff (f : C(I, ℝ)) (s : Marks) (j : ℕ) (sg : Sign) :
    (full f s).2 j sg ↔ ∃ u : I, u ∈ Set.Ioo (0 : I) 1 ∧
      IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 u ∧ MinSign f s u sg := by
  change cellSignRelation f s 0 1 zero_lt_one 0 j sg ↔ _
  simp only [cellSignRelation, subExcursion_zero_one, Set.Icc.coe_zero, Set.Icc.coe_one,
    mul_zero, mul_one, zero_add, Subtype.val_inj]
  aesop

theorem paint_eq {f : C(I, ℝ)} {a b : I} (hab : a < b) (h : ℝ)
    (g : C(I, ℝ)) (hg : ⇑g = subExcursion f a b hab h)
    (s w : Marks)
    (hpaint : ∀ j, canonicalChildMinimumIndex g j →
      MinSign f s (affineIntervalParam a b (ratIntervalMinimumSelector j g)) (w j)) :
    signed f s a b hab h = full g w := by
  refine Prod.ext hg.symm ?_
  funext j sg
  apply propext
  change cellSignRelation f s a b hab h j sg ↔ (full g w).2 j sg
  rw [full_iff]
  have aux (u : I) (hu : u ∈ Set.Ioo (0 : I) 1)
      (hmin : IsUniqueMinOn g (ratInterval j).1 (ratInterval j).2 u) :
      MinSign f s (affineIntervalParam a b u) sg ↔ MinSign g w u sg := by
    obtain ⟨l,hl,rfl⟩ := exists_canonicalChildMinimumIndex hu ⟨j,hmin⟩
    have h1 := hpaint l hl
    have h2 : MinSign g w (ratIntervalMinimumSelector l g) (w l) :=
      ⟨l,hl.2.1,hl.2.2,rfl⟩
    exact ⟨fun hs => (minSign_unique_sign h1 hs) ▸ h2,
      fun hs => (minSign_unique_sign h2 hs) ▸ h1⟩
  unfold cellSignRelation
  rw [← hg]
  constructor
  · rintro ⟨u,m,hu,hm,he,hs⟩
    have he' : m = affineIntervalParam a b u := Subtype.ext he
    subst m
    exact ⟨_,hu,hm,(aux u hu hm).mp hs⟩
  · rintro ⟨u,hu,hm,hs⟩
    exact ⟨u,_,hu,hm,rfl,(aux u hu hm).mpr hs⟩

theorem lintegral_child_signs (p : I) {f : C(I, ℝ)} {t : I} {h : ℝ} (ht : live f t h)
    (hd : Dense {m : I | IsLocalMin (fun u => f u) m})
    (hr : Regularity.HasStrictDistinctInteriorLocalMinima f)
    (W : Marks → ℝ≥0∞) (hW : Measurable W)
    (hinv : ∀ s r, Set.EqOn s r (external f t h) → W s = W r)
    (φ : SignedPath → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ s, φ (state f s t h) * W s ∂markLaw p =
      (∫⁻ s, φ (full (subPath f _ _ ht.width h) s) ∂markLaw p) *
        ∫⁻ s, W s ∂markLaw p := by
  let a := (ends f t h).1
  let b := (ends f t h).2
  let g := subPath f a b ht.width h
  let C := canonicalChildMinimumIndex g
  have hi : {j | C j}.Infinite :=
    infinite_canonicalChildMinimumIndex_subExcursion_of_dense_localMin ht.width h hd hr
  let u := fun n => ratIntervalMinimumSelector (Nat.nth C n) g
  let m := fun n => affineIntervalParam a b (u n)
  have hu (n : ℕ) : canonicalChildMinimumIndex g (Nat.nth C n) :=
    Nat.nth_mem_of_infinite hi n
  have hm (n : ℕ) : ∃ j, IsUniqueMinOn f (ratInterval j).1 (ratInterval j).2 (m n) :=
    exists_uniqueRatInterval_parent_of_childUnique ht.width h hr (j := Nat.nth C n)
      (hu n).1 (hu n).2.1
  let ι := fun n => Nat.find (hm n)
  have hsign (s : Marks) (n : ℕ) : MinSign f s (m n) (s (ι n)) :=
    ⟨ι n,Nat.find_spec (hm n),fun _ hj => Nat.find_min (hm n) hj,rfl⟩
  have hj (n : ℕ) : minSignIndex (hsign (fun _ => Sign.plus) n) = ι n :=
    minSignIndex_eq_natFind _ (hm n)
  have hab : (a : ℝ) < b := ht.width
  have hinj : Function.Injective ι := by
    intro n l he
    have heq := minSignIndex_injective (hsign (fun _ => Sign.plus) n)
      (hsign (fun _ => Sign.plus) l) ((hj n).trans (he.trans (hj l).symm))
    have hz : (1 - (u n : ℝ)) * a + u n * b = (1 - (u l : ℝ)) * a + u l * b :=
      congrArg Subtype.val heq
    apply canonicalChildMinimum_injective (fun _ : Unit => g) (fun _ => hi) ()
    change u n = u l
    apply Subtype.ext
    apply mul_right_cancel₀ (sub_ne_zero.mpr hab.ne')
    nlinarith
  have hdisj : Disjoint (Set.range ι) (external f t h) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n,rfl⟩ ⟨z,_,hz,hmin⟩
    have heq : m n = z :=
      ((choose_spec (CellMeasurability.exists_measurable_ratIntervalMin (ι n))).2.2 f _
        (Nat.find_spec (hm n))).symm.trans
        ((choose_spec (CellMeasurability.exists_measurable_ratIntervalMin (ι n))).2.2 f _ hmin)
    apply hz
    rw [← heq,ht.interval]
    have hu0 : 0 < (u n : ℝ) := (hu n).1.1
    have hu1 : (u n : ℝ) < 1 := (hu n).1.2
    change (a : ℝ) < (1 - (u n : ℝ)) * a + u n * b ∧
      (1 - (u n : ℝ)) * a + u n * b < (b : ℝ)
    constructor
    · nlinarith [mul_pos hu0 (sub_pos.mpr hab)]
    · nlinarith [mul_pos (sub_pos.mpr hu1) (sub_pos.mpr hab)]
  let paint := fun w : Marks => fun j => w (Nat.count C j)
  have hp : Measurable paint := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have he (s : Marks) : state f s t h = full g (paint (s ∘ ι)) := by
    rw [ht.state_eq]
    apply paint_eq ht.width h g rfl
    intro j hj'
    have hval := hsign s (Nat.count C j)
    have he' : m (Nat.count C j) = affineIntervalParam a b (ratIntervalMinimumSelector j g) := by
      simp only [m,u,Nat.nth_count (show C j from hj')]
    rwa [he'] at hval
  let F := fun w => φ (full g (paint w))
  have hF : Measurable F := hφ.comp (meas_full measurable_const hp)
  have hmap : (markLaw p).map (fun s => s ∘ Nat.nth C) = markLaw p :=
    infinitePi_map_injective_reindex _ _ (Nat.nth_injective hi)
  have havg : (∫⁻ w, F w ∂markLaw p) = ∫⁻ w, φ (full g w) ∂markLaw p := by
    calc
      _ = ∫⁻ w, F (w ∘ Nat.nth C) ∂markLaw p := by
        have hmmap : Measurable (fun w : Marks => w ∘ Nat.nth C) :=
          measurable_pi_iff.mpr fun n => measurable_pi_apply (Nat.nth C n)
        rw [← lintegral_map hF hmmap,hmap]
      _ = _ := by
        apply lintegral_congr
        intro w
        apply congrArg φ
        refine Prod.ext rfl ?_
        funext j sg
        apply propext
        rw [full_iff,full_iff]
        have aux (z : I) (hz : z ∈ Set.Ioo (0 : I) 1)
            (hmin : IsUniqueMinOn g (ratInterval j).1 (ratInterval j).2 z) :
            MinSign g (paint (w ∘ Nat.nth C)) z sg ↔ MinSign g w z sg := by
          obtain ⟨l,hl,rfl⟩ := exists_canonicalChildMinimumIndex hz ⟨j,hmin⟩
          have h1 : MinSign g (paint (w ∘ Nat.nth C)) (ratIntervalMinimumSelector l g) (w l) :=
            ⟨l,hl.2.1,hl.2.2,by simp only [paint,Function.comp_apply,Nat.nth_count (show C l from hl)]⟩
          have h2 : MinSign g w (ratIntervalMinimumSelector l g) (w l) := ⟨l,hl.2.1,hl.2.2,rfl⟩
          exact ⟨fun hs => (minSign_unique_sign h1 hs) ▸ h2,
            fun hs => (minSign_unique_sign h2 hs) ▸ h1⟩
        exact ⟨fun ⟨z,hz,hz',hs⟩ => ⟨z,hz,hz',(aux z hz hz').mp hs⟩,
          fun ⟨z,hz,hz',hs⟩ => ⟨z,hz,hz',(aux z hz hz').mpr hs⟩⟩
  have hw (w : Marks) : W ((external f t h).piecewise w (fun _ => Sign.plus)) = W w :=
    hinv _ _ (fun j hj' => Set.piecewise_eq_of_mem _ _ _ hj')
  have H := lintegral_disjoint_reindex_pair (bernoulliMeasure Sign.plus Sign.minus p)
    ι hinj _ hdisj Sign.plus (fun z => F z.1 * W z.2)
    ((hF.comp measurable_fst).mul (hW.comp measurable_snd))
  simp only [hw,lintegral_const_mul _ hW,lintegral_mul_const _ hF] at H
  simp only [he]
  rw [← havg]
  exact H

end

end LISPowerLaw.Proofs.Branching

end
