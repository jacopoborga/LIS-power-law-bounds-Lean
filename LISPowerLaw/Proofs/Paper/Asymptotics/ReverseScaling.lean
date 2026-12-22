module

public import LISPowerLaw.Proofs.Paper.Asymptotics.SplitPast
public import LISPowerLaw.Proofs.BalancedCells.JumpCharacterization

/-!
Prove the converse to the survival implication in T155Scaling. First transport
a parent killing jump above the split to the child. Then use a strict witness
for child survival and the live endpoint of the original tag to bound all
parent killing candidates away from the hit.
-/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Asymptotics

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw TwoTagBranching FragmentCells
open scoped unitInterval ENNReal NNReal

noncomputable section

-- The affine maps and length calculation in T155Scaling are private to that module.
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


private theorem parent_negative_height (f : C(I, ℝ)) (s : ℕ → Sign)
    {a c : I} (hac : a < c) (b : ℝ) {m : I} (hm : m ∈ Set.Ioo (0 : I) 1)
    (hs : MinSign f s (stretch a c m) Sign.minus) :
    scaledPath f a c hac b m ∈ branchingHeights (scaledPath f a c hac b)
      (t155_sequenceFromCellSignRelation (cellSignRelation f s a c hac b)) Sign.minus := by
  let g := scaledPath f a c hac b
  obtain ⟨j, hj, _⟩ := id hs
  let S : Set ℝ := Set.Ioo (ratInterval j).1 (ratInterval j).2
  have hN : (fun z : I => (stretch a c z : ℝ)) ⁻¹' S ∈ 𝓝 m :=
    (continuous_subtypeVal.comp (stretch_cont a c)).continuousAt
      (isOpen_Ioo.mem_nhds ⟨hj.1, hj.2.1⟩)
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨0, hm.1⟩ ⟨1, hm.2⟩).mp hN
  obtain ⟨x, hlx, hxm⟩ := exists_between hl
  obtain ⟨y, hmy, hyu⟩ := exists_between hu
  have hstrict : Setup.W3Perm.IsMinPt g x y m := by
    refine ⟨hxm, hmy, ?_⟩
    intro z hx hy hne
    have hz := hsub (show z ∈ Set.Ioo l u from ⟨hlx.trans_le hx, hy.trans_lt hyu⟩)
    exact div_lt_div_of_pos_right ((sub_lt_sub_iff_right b).mpr
      (hj.2.2 _ hz.1.le hz.2.le (fun h => hne ((stretch_mono hac).injective h))))
      (Real.sqrt_pos.mpr (sub_pos.mpr hac))
  let signs := t155_sequenceFromCellSignRelation (cellSignRelation f s a c hac b)
  obtain ⟨sg, k, hk, hlk, hsg⟩ := Setup.W3Perm.exists_minSign g signs hstrict
  have hrel : cellSignRelation f s a c hac b k Sign.minus :=
    ⟨m, stretch a c m, hm, hk, rfl, hs⟩
  have hnp : ¬ cellSignRelation f s a c hac b k Sign.plus := by
    intro hp
    cases cellSignRelation_unique_sign _ _ _ _ _ _ _ hp hrel
  exact ⟨m, hm, ⟨k, hk, hlk, by simp [t155_sequenceFromCellSignRelation, hnp]⟩, rfl⟩

private theorem parent_left_le (f : C(I, ℝ)) {a c : I} (hac : a < c) (b : ℝ)
    (w : I) (hcell : taggedCell f (stretch a c w) b = Set.Ioo a c)
    (r : ℝ) (hr : 0 < r) :
    taggedFragmentLengthLeft f (stretch a c w) (b + r * Real.sqrt ((c : ℝ) - a)) ≤
      ((c : ℝ) - a) * taggedFragmentLengthLeft (scaledPath f a c hac b) w r := by
  have hd : 0 < (c : ℝ) - a := sub_pos.mpr hac
  have hs := Real.sqrt_pos.mpr hd
  rw [← div_le_iff₀' hd]
  refine le_ciInf fun l => ?_
  let q := max 0 (l : ℝ)
  have hq : q < r := max_lt hr l.2
  have hlt := add_lt_add_right (mul_lt_mul_of_pos_right hq hs) b
  rw [div_le_iff₀' hd]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (taggedFragmentLength_antitone _ _ (le_max_right 0 l.val)) hd.le)
  rw [← scaled_length f hac b w hcell q (le_max_left _ _)]
  exact ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact ENNReal.toReal_nonneg⟩
    (⟨_, hlt⟩ : Set.Iio (b + r * Real.sqrt ((c : ℝ) - a)))

private theorem child_kill_le (f : C(I, ℝ)) (s : ℕ → Sign)
    (hf : Regularity.HasStrictDistinctInteriorLocalMinima f)
    {a c : I} (hac : a < c) (b : ℝ)
    (w : I) (hcell : taggedCell f (stretch a c w) b = Set.Ioo a c)
    (h : ℝ) (hbh : b < h) (hh : h < f (stretch a c w))
    (hb : h ∈ branchingHeights f s Sign.minus)
    (hdro : taggedFragmentLength f (stretch a c w) h <
      taggedFragmentLengthLeft f (stretch a c w) h - taggedFragmentLength f (stretch a c w) h) :
    taggedKillingHeight (scaledPath f a c hac b)
      (t155_sequenceFromCellSignRelation (cellSignRelation f s a c hac b)) w ≤
      (((h - b) / Real.sqrt ((c : ℝ) - a) : ℝ) : EReal) := by
  have hn : (taggedCell f (stretch a c w) b).Nonempty := hcell.symm ▸ Set.nonempty_Ioo.mpr hac
  have ht : stretch a c w ∈ excursionFragment f b := connectedComponentIn_nonempty_iff.mp hn
  have hF : 0 < taggedFragmentLength f (stretch a c w) h :=
    ENNReal.toReal_pos (volume_taggedCell_pos (show stretch a c w ∈ excursionFragment f h
      from ⟨ht.1, hh⟩)).ne' (measure_ne_top _ _)
  obtain ⟨m, hm, hsg, rfl⟩ := hb
  have hmemb := BalancedCells.mem_splitCell_of_taggedFragment_jump f hf hm s hsg rfl hF
    (by linarith)
  have hmem := Set.mem_iInter₂.mp (interior_subset hmemb) b hbh
  have hmin : m ∈ taggedCell f (stretch a c w) b := by
    rw [taggedCell_eq_of_mem hmem]
    exact mem_connectedComponentIn (show m ∈ excursionFragment f b from ⟨hm, hbh⟩)
  rw [hcell, ← stretch_image hac] at hmin
  obtain ⟨v, hv, rfl⟩ := hmin
  have hd : 0 < (c : ℝ) - a := sub_pos.mpr hac
  have hs := Real.sqrt_pos.mpr hd
  let r := (f (stretch a c v) - b) / Real.sqrt ((c : ℝ) - a)
  have hr : 0 < r := div_pos (sub_pos.mpr hbh) hs
  refine iInf₂_le r ⟨parent_negative_height f s hac b hv hsg, ?_⟩
  have hl := parent_left_le f hac b w hcell r hr
  have heq := scaled_length f hac b w hcell r hr.le
  have hback : b + r * Real.sqrt ((c : ℝ) - a) = f (stretch a c v) := by
    unfold r
    rw [div_mul_cancel₀ _ hs.ne', add_sub_cancel]
  rw [hback] at hl heq
  apply (mul_lt_mul_iff_right₀ hd).mp
  rw [mul_sub, ← heq]
  exact hdro.trans_le (sub_le_sub hl le_rfl)

abbrev ChildTest := (((I → ℝ) × (ℕ → Sign → Prop) × I) × ℝ) → Prop

def childSurvives (A : ChildTest) (ε x : ℝ) (z : ChildState) : Prop :=
  A ((z.1.1, (z.1.2, z.2)), ε / x)

def bothChildren (A : ChildTest) (ε : ℝ) : Set ((ℝ × ℝ) × ChildState × ChildState) :=
  {z | (0 < z.1.1 ∧ 0 < z.1.2) ∧
    childSurvives A ε z.1.1 z.2.1 ∧ childSurvives A ε z.1.2 z.2.2}

theorem parent_of_child (A : ChildTest)
    (htrace : ∀ (f : C(I, ℝ)) (R : ℕ → Sign → Prop) (t : I) (δ : Set.Ioi (0 : ℝ)),
      A ((↑f, (R, t)), (δ : ℝ)) ↔ (taggedHittingTime f t δ : EReal) <
        taggedKillingHeight f (t155_sequenceFromCellSignRelation R) t)
    (f : C(I, ℝ)) (s : ℕ → Sign) (t : I) (b : ℝ) (ε : Set.Ioi (0 : ℝ))
    (hf : Regularity.HasStrictDistinctInteriorLocalMinima f)
    (hreg : IsRegularPoint f t) (hb : 0 < b) (ht : t ∈ excursionFragment f b)
    (hsafe : safeThrough f s t b)
    (hch : childSurvives A ε (taggedFragmentLength f t b) (projectChild (childAt f s t b))) :
    (taggedHittingTime f t ε : EReal) < taggedKillingHeight f s t := by
  have hn : (taggedCell f t b).Nonempty := ⟨t, mem_connectedComponentIn ht⟩
  have hac := taggedCell_endpoint_length_pos_of_nonempty f t b hn
  have hcell := taggedCell_eq_Ioo_endpoints f t b hn
  unfold childAt at hch
  rw [dite_eq_left hac] at hch
  generalize sInf (taggedCell f t b) = a, sSup (taggedCell f t b) = c at hac hcell hch
  have hm : t ∈ taggedCell f t b := mem_connectedComponentIn ht
  rw [hcell, ← stretch_image hac] at hm
  obtain ⟨w, _, rfl⟩ := hm
  let d := (c : ℝ) - a
  have hd : 0 < d := sub_pos.mpr hac
  have hs := Real.sqrt_pos.mpr hd
  have hw : ((stretch a c w : ℝ) - a) / ((c : ℝ) - a) = (w : ℝ) := by
    rw [div_eq_iff hd.ne']
    simp only [stretch]
    ring
  have hlen : taggedFragmentLength f (stretch a c w) b = d := by
    rw [taggedFragmentLength, hcell, unitInterval.volume_Ioo, ENNReal.toReal_ofReal hd.le]
  simp only [childSurvives, projectChild, cellChild, hlen, hw, Set.projIcc_val] at hch
  let g := scaledPath f a c hac b
  let δ : Set.Ioi (0 : ℝ) := ⟨(ε : ℝ) / d, div_pos ε.2 hd⟩
  have hsurv := (htrace g (cellSignRelation f s a c hac b) w δ).mp hch
  obtain ⟨k, hk, hk'⟩ := EReal.exists_between_coe_real hsurv
  obtain ⟨q, hq, hsmall, hqk⟩ := (KillingEstimates.taggedHittingTime_lt_iff_exists_height
    g w δ k).mp (EReal.coe_lt_coe_iff.mp hk)
  have hphys : taggedHittingTime f (stretch a c w) ε < b + k * Real.sqrt d := by
    apply (KillingEstimates.taggedHittingTime_lt_iff_exists_height _ _ _ _).mpr
    refine ⟨b + q * Real.sqrt d, by positivity, ?_, by gcongr⟩
    rw [scaled_length f hac b w hcell q hq.le]
    exact (lt_div_iff₀' hd).mp hsmall
  have hend := (taggedHittingTime_lt_of_isRegularPoint hreg (hb.trans ht.2) ε).1
  refine (EReal.coe_lt_coe_iff.mpr (lt_min hphys hend)).trans_le ?_
  apply le_iInf₂
  rintro h ⟨hneg, hdrop⟩
  apply EReal.coe_le_coe_iff.mpr
  by_cases htop : f (stretch a c w) ≤ h
  · exact min_le_of_right_le htop
  have hbh : b < h := lt_of_not_ge fun hle => hsafe ⟨h, hneg, hle, hdrop⟩
  have hbound := child_kill_le f s hf hac b w hcell h hbh (lt_of_not_ge htop) hneg hdrop
  have hlt := (lt_div_iff₀ hs).mp (EReal.coe_lt_coe_iff.mp (hk'.trans_le hbound))
  exact min_le_of_left_le (by linarith)

end

end LISPowerLaw.Proofs.Paper.Asymptotics

end
