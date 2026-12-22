module

public import LISPowerLaw.Proofs.TwoTagBranching.T155ChildLaw
public import LISPowerLaw.Proofs.LowerBoundCells.T162

/-! Rescale cells above a split, transfer negative minima, and pull survival into the child. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TwoTagBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

noncomputable section

open FragmentCells

private def stretch (a c : I) (x : I) : I :=
  ⟨(1 - (x : ℝ)) * a + x * c, by
    have := a.2.1
    have := c.2.1
    have := a.2.2
    have := c.2.2
    have := x.2.1
    have := x.2.2
    constructor <;> nlinarith⟩

private theorem stretch_cont (a c : I) : Continuous (stretch a c) := by
  unfold stretch
  fun_prop

private theorem stretch_mono {a c : I} (hac : a < c) : StrictMono (stretch a c) := by
  intro x y hxy
  change (1 - (x : ℝ)) * a + x * c < (1 - (y : ℝ)) * a + y * c
  nlinarith only [mul_pos (sub_pos.mpr (show (a : ℝ) < c from hac))
    (sub_pos.mpr (show (x : ℝ) < y from hxy))]

private theorem stretch_image {a c : I} (hac : a < c) :
    stretch a c '' Set.Ioo 0 1 = Set.Ioo a c := by
  rw [(stretch_cont a c).image_Ioo_of_strictMono (stretch_mono hac)]
  have h0 : stretch a c 0 = a := by ext; simp [stretch]
  have h1 : stretch a c 1 = c := by ext; simp [stretch]
  rw [h0, h1]

private def scaledPath (f : C(I, ℝ)) (a c : I) (hac : a < c) (b : ℝ) : C(I, ℝ) :=
  ⟨subExcursion f a c hac b,
    ((f.continuous.comp (stretch_cont a c)).sub continuous_const).div_const _⟩

private theorem stretch_cells (f : C(I, ℝ)) {a c : I} (hac : a < c) (b : ℝ)
    (w : I) (hcell : taggedCell f (stretch a c w) b = Set.Ioo a c)
    (r : ℝ) (hr : 0 ≤ r) :
    stretch a c '' taggedCell (scaledPath f a c hac b) w r =
      taggedCell f (stretch a c w) (b + r * Real.sqrt ((c : ℝ) - a)) := by
  have hd : 0 < Real.sqrt ((c : ℝ) - a) := Real.sqrt_pos.mpr (sub_pos.mpr hac)
  have hsub : taggedCell f (stretch a c w) (b + r * Real.sqrt ((c : ℝ) - a)) ⊆
      Set.Ioo a c := hcell ▸ taggedCell_antitone f _ (le_add_of_nonneg_right
        (mul_nonneg hr hd.le))
  have him (x : I) : stretch a c '' Set.uIcc w x =
      Set.uIcc (stretch a c w) (stretch a c x) :=
    (stretch_cont a c).continuousOn.image_uIcc_of_monotoneOn
      ((stretch_mono hac).monotone.monotoneOn _)
  have hval (z : I) : r < scaledPath f a c hac b z ↔
      b + r * Real.sqrt ((c : ℝ) - a) < f (stretch a c z) := by
    change r < (f (stretch a c z) - b) / _ ↔ _
    rw [lt_div_iff₀ hd]
    constructor <;> intro h <;> linarith
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    apply (mem_taggedCell_iff _ _ _ _).mpr
    rw [← him]
    rintro _ ⟨z, hz, rfl⟩
    have ht := (mem_taggedCell_iff _ _ _ _).mp hx hz
    have hz' : stretch a c z ∈ Set.Ioo a c := stretch_image hac ▸
      (Set.mem_image_of_mem (stretch a c) ht.1)
    exact ⟨⟨lt_of_le_of_lt (bot_le : (0 : I) ≤ a) hz'.1,
      lt_of_lt_of_le hz'.2 (le_top : c ≤ (1 : I))⟩, (hval z).mp ht.2⟩
  · intro y hy
    have hmem := hsub hy
    rw [← stretch_image hac] at hmem
    obtain ⟨x, _, rfl⟩ := hmem
    refine ⟨x, (mem_taggedCell_iff _ _ _ _).mpr ?_, rfl⟩
    intro z hz
    have hz' := (him x) ▸ Set.mem_image_of_mem (stretch a c) hz
    have hcz := (ordConnected_taggedCell f _ _).uIcc_subset
      (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp
        (Set.nonempty_of_mem hy))) hy hz'
    have hzin := hsub hcz
    rw [← stretch_image hac] at hzin
    obtain ⟨z', hz'', heq⟩ := hzin
    have hzin := (stretch_mono hac).injective heq ▸ hz''
    exact ⟨hzin, (hval z).mpr ((mem_taggedCell_iff _ _ _ _).mp hy hz').2⟩

private theorem scaled_length (f : C(I, ℝ)) {a c : I} (hac : a < c) (b : ℝ)
    (w : I) (hcell : taggedCell f (stretch a c w) b = Set.Ioo a c)
    (r : ℝ) (hr : 0 ≤ r) :
    taggedFragmentLength f (stretch a c w) (b + r * Real.sqrt ((c : ℝ) - a)) =
      ((c : ℝ) - a) * taggedFragmentLength (scaledPath f a c hac b) w r := by
  unfold taggedFragmentLength
  rw [← stretch_cells f hac b w hcell r hr]
  by_cases hn : (taggedCell (scaledPath f a c hac b) w r).Nonempty
  · rw [taggedCell_eq_Ioo_endpoints _ _ _ hn,
      (stretch_cont a c).image_Ioo_of_strictMono (stretch_mono hac),
      unitInterval.volume_Ioo, unitInterval.volume_Ioo]
    have hl := taggedCell_endpoint_length_pos_of_nonempty _ _ _ hn
    have hle := (stretch_mono hac) hl
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hle.le),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hl.le)]
    simp only [stretch]
    ring
  · simp [Set.not_nonempty_iff_eq_empty.mp hn]


private theorem scaled_negative_height (f : C(I, ℝ)) (s : ℕ → Sign)
    {a c : I} (hac : a < c) (b : ℝ) (w : I)
    (hcell : taggedCell f (stretch a c w) b = Set.Ioo a c)
    (r : ℝ) (hr : r ∈ branchingHeights (scaledPath f a c hac b)
      (t155_sequenceFromCellSignRelation (cellSignRelation f s a c hac b)) Sign.minus) :
    0 < r ∧ b + r * Real.sqrt ((c : ℝ) - a) ∈ branchingHeights f s Sign.minus := by
  obtain ⟨m, hm, ⟨j, hj, _, hminus⟩, rfl⟩ := hr
  have hd : 0 < Real.sqrt ((c : ℝ) - a) := Real.sqrt_pos.mpr (sub_pos.mpr hac)
  have hmem : stretch a c m ∈ taggedCell f (stretch a c w) b := by
    rw [hcell, ← stretch_image hac]
    exact Set.mem_image_of_mem _ hm
  have ht : stretch a c m ∈ excursionFragment f b := connectedComponentIn_subset _ _ hmem
  have hval : scaledPath f a c hac b m = (f (stretch a c m) - b) /
      Real.sqrt ((c : ℝ) - a) := rfl
  rw [hval, div_mul_cancel₀ _ hd.ne', add_sub_cancel]
  refine ⟨div_pos (sub_pos.mpr ht.2) hd, stretch a c m, ht.1, ?_, rfl⟩
  obtain ⟨l, hl, hlm⟩ := exists_between (max_lt hj.1 (show (0 : ℝ) < m from hm.1))
  obtain ⟨u, hmu, hu⟩ := exists_between (lt_min hj.2.1 (show (m : ℝ) < 1 from hm.2))
  let x : I := ⟨l, (lt_of_le_of_lt (le_max_right _ _) hl).le, hlm.le.trans m.2.2⟩
  let y : I := ⟨u, m.2.1.trans hmu.le, (lt_of_lt_of_le hu (min_le_right _ _)).le⟩
  have hmono := stretch_mono hac
  have hstrict : Setup.W3Perm.IsMinPt f (stretch a c x) (stretch a c y) (stretch a c m) := by
    refine ⟨hmono (show x < m from hlm), hmono (show m < y from hmu), ?_⟩
    intro z hx hy hne
    have hz : z ∈ Set.Icc (stretch a c x) (stretch a c y) := ⟨hx, hy⟩
    rw [← (stretch_cont a c).continuousOn.image_Icc_of_monotoneOn
      (show x ≤ y from hlm.le.trans hmu.le) (hmono.monotone.monotoneOn _)] at hz
    obtain ⟨t, ⟨hxt, hty⟩, rfl⟩ := hz
    have ht' := hj.2.2 t ((le_max_left _ _).trans (hl.le.trans hxt))
      (le_trans (show (t : ℝ) ≤ u from hty) (hu.le.trans (min_le_left _ _)))
      (fun he => hne (congrArg _ he))
    change (f (stretch a c m) - b) / _ < (f (stretch a c t) - b) / _ at ht'
    exact (sub_lt_sub_iff_right b).mp ((div_lt_div_iff_of_pos_right hd).mp ht')
  obtain ⟨sg, hsg⟩ := Setup.W3Perm.exists_minSign f s hstrict
  cases sg with
  | minus => exact hsg
  | plus =>
    have hp : cellSignRelation f s a c hac b j Sign.plus :=
      ⟨m, stretch a c m, hm, hj, rfl, hsg⟩
    simp [t155_sequenceFromCellSignRelation, hp] at hminus

private theorem scaled_left_le (f : C(I, ℝ)) {a c : I} (hac : a < c) (b : ℝ)
    (w : I) (hcell : taggedCell f (stretch a c w) b = Set.Ioo a c)
    (r : ℝ) (hr : 0 < r) :
    ((c : ℝ) - a) * taggedFragmentLengthLeft (scaledPath f a c hac b) w r ≤
      taggedFragmentLengthLeft f (stretch a c w) (b + r * Real.sqrt ((c : ℝ) - a)) := by
  have hd : 0 < (c : ℝ) - a := sub_pos.mpr hac
  have hs := Real.sqrt_pos.mpr hd
  unfold taggedFragmentLengthLeft
  apply le_ciInf
  intro l
  let q := max 0 (((l : ℝ) - b) / Real.sqrt ((c : ℝ) - a))
  have hq : q < r := max_lt hr ((div_lt_iff₀ hs).mpr (sub_lt_iff_lt_add'.mpr l.2))
  have hl : (l : ℝ) ≤ b + q * Real.sqrt ((c : ℝ) - a) :=
    sub_le_iff_le_add'.mp ((div_le_iff₀ hs).mp (le_max_right _ _))
  refine le_trans ?_ (taggedFragmentLength_antitone _ _ hl)
  rw [scaled_length f hac b w hcell q (le_max_left _ _)]
  exact mul_le_mul_of_nonneg_left (ciInf_le
    ⟨0, by rintro _ ⟨_, rfl⟩; exact ENNReal.toReal_nonneg⟩ (⟨q, hq⟩ : Set.Iio r)) hd.le

/-- A surviving tag whose hitting height reaches the split also survives in its normalized
child. A strict intermediate height gives a common lower bound on every child killing height. -/
theorem t155_survive_child (f : C(I, ℝ)) (s : ℕ → Sign) (t : I)
    (b : ℝ) {a c : I} (hac : a < c) (hcell : taggedCell f t b = Set.Ioo a c)
    (ε : Set.Ioi (0 : ℝ)) (hb : b ≤ taggedHittingTime f t ε)
    (hsurv : (taggedHittingTime f t ε : EReal) < taggedKillingHeight f s t) :
    ∃ g : C(I, ℝ), ∃ w : I, ∃ δ : Set.Ioi (0 : ℝ),
      (g : I → ℝ) = subExcursion f a c hac b ∧
      (w : ℝ) = ((t : ℝ) - a) / ((c : ℝ) - a) ∧
      (δ : ℝ) = (ε : ℝ) / taggedFragmentLength f t b ∧
      (taggedHittingTime g w δ : EReal) <
        taggedKillingHeight g (t155_sequenceFromCellSignRelation
          (cellSignRelation f s a c hac b)) w := by
  have hn : (taggedCell f t b).Nonempty := hcell.symm ▸ Set.nonempty_Ioo.mpr hac
  have ht : t ∈ taggedCell f t b :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp hn)
  rw [hcell, ← stretch_image hac] at ht
  obtain ⟨w, _, rfl⟩ := ht
  let d := (c : ℝ) - a
  have hd : 0 < d := sub_pos.mpr hac
  have hs := Real.sqrt_pos.mpr hd
  let g := scaledPath f a c hac b
  let δ : Set.Ioi (0 : ℝ) := ⟨(ε : ℝ) / d, div_pos ε.2 hd⟩
  refine ⟨g, w, δ, rfl, ?_, ?_, ?_⟩
  · rw [eq_div_iff hd.ne']
    simp only [stretch]
    ring
  · rw [taggedFragmentLength, hcell, unitInterval.volume_Ioo, ENNReal.toReal_ofReal hd.le]
  obtain ⟨k, hk, hkill⟩ := EReal.exists_between_coe_real hsurv
  have hlt : taggedHittingTime f (stretch a c w) ε < k := by exact_mod_cast hk
  obtain ⟨q, _, hq, hqk⟩ :=
    (KillingEstimates.taggedHittingTime_lt_iff_exists_height _ _ _ _).mp hlt
  obtain ⟨l, hl, hlk⟩ := exists_between (max_lt (hb.trans_lt hlt) hqk)
  have hbl := lt_of_le_of_lt (le_max_left _ _) hl
  have hql := lt_of_le_of_lt (le_max_right _ _) hl
  have hhit : taggedHittingTime g w δ < (k - b) / Real.sqrt d := by
    apply (KillingEstimates.taggedHittingTime_lt_iff_exists_height _ _ _ _).mpr
    have hr := div_pos (sub_pos.mpr hbl) hs
    refine ⟨(l - b) / Real.sqrt d, hr, ?_, div_lt_div_of_pos_right
      (sub_lt_sub_right hlk b) hs⟩
    apply (lt_div_iff₀' hd).mpr
    change ((c : ℝ) - a) * taggedFragmentLength (scaledPath f a c hac b) w _ < _
    rw [← scaled_length f hac b w hcell _ hr.le, div_mul_cancel₀ _ hs.ne', add_sub_cancel]
    exact lt_of_le_of_lt (taggedFragmentLength_antitone _ _ hql.le) hq
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hhit) ?_
  apply le_iInf₂
  rintro r ⟨hr, hsmall⟩
  obtain ⟨hr', hbranch⟩ := scaled_negative_height f s hac b w hcell r hr
  have hsmall' : taggedFragmentLength f (stretch a c w) (b + r * Real.sqrt d) <
      taggedFragmentLengthLeft f (stretch a c w) (b + r * Real.sqrt d) -
        taggedFragmentLength f (stretch a c w) (b + r * Real.sqrt d) := by
    rw [scaled_length f hac b w hcell r hr'.le]
    have hmul := mul_lt_mul_of_pos_left hsmall hd
    rw [mul_sub] at hmul
    exact hmul.trans_le (sub_le_sub (scaled_left_le f hac b w hcell r hr') le_rfl)
  have hle : taggedKillingHeight f s (stretch a c w) ≤
      ((b + r * Real.sqrt d : ℝ) : EReal) := iInf₂_le _ ⟨hbranch, hsmall'⟩
  have hkr := EReal.coe_lt_coe_iff.mp (hkill.trans_le hle)
  exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hs).mpr (by linarith))

end

end LISPowerLaw.Proofs.TwoTagBranching

end
