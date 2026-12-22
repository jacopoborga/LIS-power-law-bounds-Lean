module

public import Mathlib
public import Mathlib.Topology.Algebra.Order.UpperLower
public import LISPowerLaw.Frozen.D61_excursionFragment
public import LISPowerLaw.Frozen.D62_taggedCell
public import LISPowerLaw.Frozen.D63_taggedFragmentLength
public import LISPowerLaw.Frozen.D75_taggedFragmentLengthLeft
public import LISPowerLaw.Frozen.S76_taggedFragmentLength_antitone
public import LISPowerLaw.Frozen.D77_taggedHittingTime
public import LISPowerLaw.Frozen.D80_splitCell
public import LISPowerLaw.Frozen.D21_IsRegularPoint
public import LISPowerLaw.Proofs.Regularity.Core

@[expose] public section

namespace LISPowerLaw.Proofs.FragmentCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem mem_taggedCell_iff (f : C(I, ℝ)) (t v : I) (h : ℝ) :
    v ∈ taggedCell f t h ↔ Set.uIcc t v ⊆ excursionFragment f h := by
  constructor
  · intro hv
    have hpre : IsPreconnected (taggedCell f t h) := by
      change IsPreconnected (connectedComponentIn (excursionFragment f h) t)
      exact isPreconnected_connectedComponentIn
    have hord : (taggedCell f t h).OrdConnected :=
      isPreconnected_iff_ordConnected.mp hpre
    have htF : t ∈ excursionFragment f h := by
      have : (connectedComponentIn (excursionFragment f h) t).Nonempty := ⟨v, hv⟩
      exact connectedComponentIn_nonempty_iff.mp this
    have ht : t ∈ taggedCell f t h := by
      change t ∈ connectedComponentIn (excursionFragment f h) t
      exact mem_connectedComponentIn htF
    have hseg := hord.uIcc_subset ht hv
    exact hseg.trans (connectedComponentIn_subset _ _)
  · intro hsub
    have hv' : v ∈ connectedComponentIn (excursionFragment f h) t :=
      (isPreconnected_uIcc.subset_connectedComponentIn
        (x := t) (F := excursionFragment f h) Set.left_mem_uIcc hsub) Set.right_mem_uIcc
    change v ∈ connectedComponentIn (excursionFragment f h) t
    exact hv'

theorem ordConnected_taggedCell (f : C(I, ℝ)) (t : I) (h : ℝ) :
    (taggedCell f t h).OrdConnected := by
  apply isPreconnected_iff_ordConnected.mp
  change IsPreconnected (connectedComponentIn (excursionFragment f h) t)
  exact isPreconnected_connectedComponentIn

theorem taggedCell_antitone (f : C(I, ℝ)) (t : I) : Antitone (taggedCell f t) := by
  intro h₁ h₂ h12 v hv
  have hv' := (mem_taggedCell_iff f t v h₂).mp hv
  apply (mem_taggedCell_iff f t v h₁).mpr
  intro x hx
  have hx₂ := hv' hx
  change x ∈ Set.Ioo (0 : I) 1 ∧ h₁ < f x
  refine ⟨?_, lt_of_le_of_lt h12 hx₂.2⟩
  have htF := hv' Set.left_mem_uIcc
  have hvF := hv' Set.right_mem_uIcc
  rcases le_total t v with htv | hvt
  · have hx' : t ≤ x ∧ x ≤ v := by
      simpa only [Set.mem_Icc] using (show x ∈ Set.Icc t v by simpa only [Set.uIcc_of_le htv] using hx)
    exact ⟨lt_of_lt_of_le (by exact_mod_cast htF.1.1) hx'.1,
      lt_of_le_of_lt hx'.2 (by exact_mod_cast hvF.1.2)⟩
  · have hx' : v ≤ x ∧ x ≤ t := by
      have hxcomm : x ∈ Set.uIcc v t := by simpa only [Set.uIcc_comm] using hx
      simpa only [Set.uIcc_of_le hvt, Set.mem_Icc] using hxcomm
    exact ⟨lt_of_lt_of_le (by exact_mod_cast hvF.1.1) hx'.1,
      lt_of_le_of_lt hx'.2 (by exact_mod_cast htF.1.2)⟩

theorem taggedCell_eq_of_mem {f : C(I, ℝ)} {t v : I} {h : ℝ}
    (hv : v ∈ taggedCell f t h) : taggedCell f v h = taggedCell f t h := by
  change connectedComponentIn (excursionFragment f h) v =
    connectedComponentIn (excursionFragment f h) t
  exact (connectedComponentIn_eq hv).symm

theorem taggedCell_subset_or_disjoint (f : C(I, ℝ)) (t v : I) {h h' : ℝ}
    (hh : h ≤ h') :
    taggedCell f v h' ⊆ taggedCell f t h ∨
      Disjoint (taggedCell f v h') (taggedCell f t h) := by
  by_cases hd : Disjoint (taggedCell f v h') (taggedCell f t h)
  · exact Or.inr hd
  · left
    obtain ⟨x, hx₁, hx₂⟩ := Set.not_disjoint_iff.mp hd
    have hlevel : excursionFragment f h' ⊆ excursionFragment f h := by
      intro y hy
      exact ⟨hy.1, lt_of_le_of_lt hh hy.2⟩
    have heq₁ := connectedComponentIn_eq hx₁
    have heq₂ := connectedComponentIn_eq hx₂
    change connectedComponentIn (excursionFragment f h') v =
      connectedComponentIn (excursionFragment f h') x at heq₁
    change connectedComponentIn (excursionFragment f h) t =
      connectedComponentIn (excursionFragment f h) x at heq₂
    change connectedComponentIn (excursionFragment f h') v ⊆
      connectedComponentIn (excursionFragment f h) t
    calc
      connectedComponentIn (excursionFragment f h') v =
          connectedComponentIn (excursionFragment f h') x := heq₁
      _ ⊆ connectedComponentIn (excursionFragment f h) x := connectedComponentIn_mono x hlevel
      _ = connectedComponentIn (excursionFragment f h) t := heq₂.symm

theorem isOpen_taggedCell (f : C(I, ℝ)) (t : I) (h : ℝ) :
    IsOpen (taggedCell f t h) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hFopen : IsOpen (excursionFragment f h) := by
    change IsOpen (Set.Ioo (0 : I) 1 ∩ {x : I | h < f x})
    exact isOpen_Ioo.inter (isOpen_lt continuous_const f.continuous)
  have hxF : x ∈ excursionFragment f h :=
    connectedComponentIn_subset _ _ hx
  have hn := hFopen.mem_nhds hxF
  obtain ⟨a, b, hxI, hI⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨0, hxF.1.1⟩ ⟨1, hxF.1.2⟩).mp hn
  have hpre : IsPreconnected (Set.Ioo a b : Set I) := isPreconnected_Ioo
  have hsub : Set.Ioo a b ⊆ excursionFragment f h := hI
  have hcomp : Set.Ioo a b ⊆ taggedCell f t h := by
    intro y hy
    have hy' : y ∈ connectedComponentIn (excursionFragment f h) x :=
      hpre.subset_connectedComponentIn hxI hsub hy
    have heq := connectedComponentIn_eq hx
    change y ∈ connectedComponentIn (excursionFragment f h) t
    rw [heq]
    exact hy'
  filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy
  exact hcomp hy

theorem taggedFragmentLength_le_left (f : C(I, ℝ)) (t : I) (h : ℝ) :
    taggedFragmentLength f t h ≤ taggedFragmentLengthLeft f t h := by
  change taggedFragmentLength f t h ≤ ⨅ l : Set.Iio h, taggedFragmentLength f t l
  apply le_ciInf
  intro l
  exact (taggedFragmentLength_antitone f t) (show (l : ℝ) ≤ h from l.2.le)

theorem taggedFragmentLengthLeft_eq (f : C(I, ℝ)) (t : I) (h : ℝ) :
    taggedFragmentLengthLeft f t h =
      (volume (⋂ l ∈ Set.Iio h, taggedCell f t l)).toReal := by
  unfold taggedFragmentLengthLeft
  change (⨅ l : Set.Iio h, (volume (taggedCell f t l)).toReal) = _
  rw [← ENNReal.toReal_iInf (fun l : Set.Iio h => measure_ne_top _ _)]
  congr 1
  change (⨅ l : Set.Iio h, volume (taggedCell f t l)) =
    volume (⋂ l ∈ Set.Iio h, taggedCell f t l)
  rw [Set.biInter_eq_iInter]
  symm
  apply Antitone.measure_iInter
  · intro l₁ l₂ h12
    exact (taggedCell_antitone f t) h12
  · intro l
    exact (isOpen_taggedCell f t l).measurableSet.nullMeasurableSet
  · refine ⟨⟨h - 1, ?_⟩, ?_⟩
    · change h - 1 < h
      linarith
    · exact measure_ne_top _ _

theorem volume_taggedCell_pos {f : C(I, ℝ)} {t : I} {h : ℝ}
    (ht : t ∈ excursionFragment f h) : 0 < volume (taggedCell f t h) := by
  have hopen := isOpen_taggedCell f t h
  have hmem : t ∈ taggedCell f t h := by
    change t ∈ connectedComponentIn (excursionFragment f h) t
    exact mem_connectedComponentIn ht
  have hn := hopen.mem_nhds hmem
  obtain ⟨a, b, htI, hI⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨0, ht.1.1⟩ ⟨1, ht.1.2⟩).mp hn
  have hvol : 0 < volume (Set.Ioo a b) := by
    rw [unitInterval.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_trans htI.1 htI.2))
  exact lt_of_lt_of_le hvol (measure_mono hI)

theorem taggedCell_eq_biUnion_Ioi (f : C(I, ℝ)) (t : I) (h : ℝ) :
    taggedCell f t h = ⋃ h' ∈ Set.Ioi h, taggedCell f t h' := by
  ext x
  constructor
  · intro hx
    have hsegF : Set.uIcc t x ⊆ excursionFragment f h :=
      (mem_taggedCell_iff f t x h).mp hx
    obtain ⟨y, hy, hmin⟩ := (isCompact_uIcc : IsCompact (Set.uIcc t x)).exists_isMinOn
      Set.nonempty_uIcc (f.continuous.continuousOn)
    have hyF := hsegF hy
    let h' : ℝ := (h + f y) / 2
    have hh' : h < h' := by dsimp [h']; linarith [hyF.2]
    have h'fy : h' < f y := by dsimp [h']; linarith [hyF.2]
    have hsegF' : Set.uIcc t x ⊆ excursionFragment f h' := by
      intro z hz
      have hzF := hsegF hz
      exact ⟨hzF.1, lt_of_lt_of_le h'fy (hmin hz)⟩
    have hx' : x ∈ taggedCell f t h' := (mem_taggedCell_iff f t x h').mpr hsegF'
    exact Set.mem_iUnion.2 ⟨h', Set.mem_iUnion.2 ⟨hh', hx'⟩⟩
  · intro hx
    obtain ⟨h', hh', hx'⟩ := Set.mem_iUnion₂.mp hx
    exact (taggedCell_antitone f t) hh'.le hx'

theorem continuousWithinAt_taggedFragmentLength (f : C(I, ℝ)) (t : I) (h : ℝ) :
    ContinuousWithinAt (taggedFragmentLength f t) (Set.Ici h) h := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  have hmono : ∀ r₁ r₂, h < r₁ → r₁ ≤ r₂ →
      (taggedCell f t r₁)ᶜ ⊆ (taggedCell f t r₂)ᶜ := by
    intro r₁ r₂ _r1h hr12 x hx
    exact fun hx₂ => hx ((taggedCell_antitone f t) hr12 hx₂)
  have hmeas : ∀ r > h, NullMeasurableSet ((taggedCell f t r)ᶜ) volume := by
    intro r _
    exact (isOpen_taggedCell f t r).measurableSet.compl.nullMeasurableSet
  have hfinite : ∃ r > h, volume ((taggedCell f t r)ᶜ) ≠ ∞ := by
    refine ⟨h + 1, by linarith, ?_⟩
    exact ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
      (measure_lt_top _ _))
  have hmeasure := tendsto_measure_biInter_gt hmeas hmono hfinite
  have hset : (⋂ r > h, (taggedCell f t r)ᶜ) = (taggedCell f t h)ᶜ := by
    have hbi : (⋃ r > h, taggedCell f t r) = ⋃ r ∈ Set.Ioi h, taggedCell f t r := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Ioi]
    rw [← Set.compl_iUnion₂]
    rw [hbi]
    rw [taggedCell_eq_biUnion_Ioi]
  rw [hset] at hmeasure
  have htoReal := (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hmeasure
  have hcomp_len (r : ℝ) : (volume ((taggedCell f t r)ᶜ)).toReal =
      1 - taggedFragmentLength f t r := by
    have hcell_le : volume (taggedCell f t r) ≤ 1 := by
      calc
        volume (taggedCell f t r) ≤ volume (Set.univ : Set I) :=
          measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    rw [measure_compl (isOpen_taggedCell f t r).measurableSet (measure_ne_top _ _)]
    rw [measure_univ, ENNReal.toReal_sub_of_le
      hcell_le ENNReal.one_ne_top]
    rfl
  have htoReal' : Tendsto (fun r => 1 - taggedFragmentLength f t r)
      (𝓝[>] h) (𝓝 (1 - taggedFragmentLength f t h)) := by
    change Tendsto (fun r => (volume ((taggedCell f t r)ᶜ)).toReal)
      (𝓝[>] h) (𝓝 ((volume ((taggedCell f t h)ᶜ)).toReal)) at htoReal
    simpa only [hcomp_len] using htoReal
  have hlenT : Tendsto (taggedFragmentLength f t) (𝓝[>] h)
      (𝓝 (taggedFragmentLength f t h)) := by
    have hflip : ContinuousAt (fun x : ℝ => 1 - x) (1 - taggedFragmentLength f t h) :=
      continuousAt_const.sub continuousAt_id
    have hflipT := hflip.tendsto.comp htoReal'
    have heq : (fun r => (fun x : ℝ => 1 - x) (1 - taggedFragmentLength f t r)) =
        taggedFragmentLength f t := by
      funext r
      dsimp
      ring
    have hval : 1 - (1 - taggedFragmentLength f t h) = taggedFragmentLength f t h := by ring
    change Tendsto (fun r => (fun x : ℝ => 1 - x) (1 - taggedFragmentLength f t r))
      (𝓝[>] h) (𝓝 (1 - (1 - taggedFragmentLength f t h))) at hflipT
    rw [heq, hval] at hflipT
    exact hflipT
  exact hlenT

theorem taggedFragmentLength_taggedHittingTime_le (f : C(I, ℝ)) (t : I)
    (ε : Set.Ioi (0 : ℝ)) :
    taggedFragmentLength f t (taggedHittingTime f t ε) ≤ (ε : ℝ) := by
  let S : Set ℝ := {r | 0 < r ∧ taggedFragmentLength f t r < (ε : ℝ)}
  let H : ℝ := taggedHittingTime f t ε
  have hH : H = sInf S := rfl
  have hS_nonempty : S.Nonempty := by
    obtain ⟨y, -, hymax⟩ := isCompact_univ.exists_isMaxOn
      (Set.univ_nonempty (α := I)) f.continuous.continuousOn
    let r : ℝ := max 1 (f y + 1)
    have hrpos : 0 < r := by dsimp [r]; positivity
    have hFempty : excursionFragment f r = ∅ := by
      ext x
      simp only [excursionFragment, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro _ hxr
      have hxy : f x ≤ f y := hymax (Set.mem_univ x)
      dsimp [r] at hxr
      have hymax' : f y + 1 ≤ max 1 (f y + 1) := le_max_right _ _
      linarith
    have hcellEmpty : taggedCell f t r = ∅ := by
      change connectedComponentIn (excursionFragment f r) t = ∅
      rw [hFempty]
      exact connectedComponentIn_eq_empty (by simp)
    refine ⟨r, hrpos, ?_⟩
    simp [taggedFragmentLength, hcellEmpty, ENNReal.toReal_zero]
    exact ε.property
  have hHnonneg : 0 ≤ H := by
    rw [hH]
    exact le_csInf hS_nonempty (fun r hr => hr.1.le)
  by_contra hnot
  have hbad : (ε : ℝ) < taggedFragmentLength f t H := lt_of_not_ge hnot
  have hnear : ∀ᶠ r in 𝓝[Set.Ici H] H, (ε : ℝ) < taggedFragmentLength f t r :=
    (continuousWithinAt_taggedFragmentLength f t H).eventually (Ioi_mem_nhds hbad)
  obtain ⟨U, hUn, hU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnear
  obtain ⟨a, b, hHab, habU⟩ := (mem_nhds_iff_exists_Ioo_subset).mp hUn
  have hHb : H < b := hHab.2
  obtain ⟨r, hrS, hrlt⟩ := exists_lt_of_csInf_lt hS_nonempty (by rw [← hH]; exact hHb)
  have hHr : H ≤ r := by
    rw [hH]
    exact csInf_le ⟨0, fun x hx => hx.1.le⟩ hrS
  have hrU : r ∈ U := habU ⟨lt_of_lt_of_le hHab.1 hHr, hrlt⟩
  have hrIci : r ∈ Set.Ici H := hHr
  have hεr := hU ⟨hrU, hrIci⟩
  exact (not_lt_of_ge (le_of_lt hrS.2)) hεr

theorem taggedHittingTime_lt_of_isRegularPoint {f : C(I, ℝ)} {t : I}
    (ht : IsRegularPoint f t) (hpos : 0 < f t) (ε : Set.Ioi (0 : ℝ)) :
    taggedHittingTime f t ε < f t ∧
      t ∈ taggedCell f t (taggedHittingTime f t ε) := by
  have hδ : 0 < (ε : ℝ) / 3 := div_pos ε.property (by norm_num)
  obtain ⟨⟨t₁, ht₁lo, ht₁t, ht₁f⟩, ⟨t₂, htt₂, ht₂hi, ht₂f⟩⟩ := ht ((ε : ℝ) / 3) hδ
  have htpos : (0 : I) < t := lt_of_le_of_lt t₁.2.1 ht₁t
  have httop : t < (1 : I) := lt_of_lt_of_le htt₂ t₂.2.2
  have htI : t ∈ Set.Ioo (0 : I) 1 := ⟨htpos, httop⟩
  have hM : max (f t₁) (f t₂) < f t := max_lt_iff.mpr ⟨ht₁f, ht₂f⟩
  have hbase : max 0 (max (f t₁) (f t₂)) < f t := max_lt hpos hM
  let r : ℝ := (f t + max 0 (max (f t₁) (f t₂))) / 2
  have hrpos : 0 < r := by
    dsimp [r]
    have hnonneg : 0 ≤ max 0 (max (f t₁) (f t₂)) := le_max_left _ _
    linarith [hpos]
  have hrlo : max 0 (max (f t₁) (f t₂)) < r := by dsimp [r]; linarith [hbase]
  have hrhi : r < f t := by dsimp [r]; linarith [hbase]
  have hrt₁ : f t₁ < r :=
    lt_of_le_of_lt (le_trans (le_max_left (f t₁) (f t₂)) (le_max_right 0 _)) hrlo
  have hrt₂ : f t₂ < r :=
    lt_of_le_of_lt (le_trans (le_max_right (f t₁) (f t₂)) (le_max_right 0 _)) hrlo
  have hspan : (t₂ : ℝ) - (t₁ : ℝ) < (ε : ℝ) := by
    linarith [ht₁lo, ht₂hi, ε.property]
  have hcell_sub : taggedCell f t r ⊆ Set.Ioo t₁ t₂ := by
    intro x hx
    have hsegF := (mem_taggedCell_iff f t x r).mp hx
    have ht₁not : t₁ ∉ excursionFragment f r := by
      intro hz
      exact (not_lt_of_ge hrt₁.le) hz.2
    have ht₂not : t₂ ∉ excursionFragment f r := by
      intro hz
      exact (not_lt_of_ge hrt₂.le) hz.2
    have ht₁x : t₁ < x := by
      by_contra hnot
      have hxt₁ : x ≤ t₁ := le_of_not_gt hnot
      have hxt : x ≤ t := hxt₁.trans ht₁t.le
      have ht₁seg : t₁ ∈ Set.uIcc t x := by
        rw [Set.uIcc_comm]
        simpa only [Set.uIcc_of_le hxt] using
          (show t₁ ∈ Set.Icc x t from ⟨hxt₁, ht₁t.le⟩)
      exact ht₁not (hsegF ht₁seg)
    have hxt₂ : x < t₂ := by
      by_contra hnot
      have ht₂x : t₂ ≤ x := le_of_not_gt hnot
      have htx : t ≤ x := htt₂.le.trans ht₂x
      have ht₂seg : t₂ ∈ Set.uIcc t x := by
        simpa only [Set.uIcc_of_le htx] using
          (show t₂ ∈ Set.Icc t x from ⟨htt₂.le, ht₂x⟩)
      exact ht₂not (hsegF ht₂seg)
    exact ⟨ht₁x, hxt₂⟩
  have hlen : taggedFragmentLength f t r < (ε : ℝ) := by
    have hlen_le : taggedFragmentLength f t r ≤ (t₂ : ℝ) - (t₁ : ℝ) := by
      calc
        taggedFragmentLength f t r = (volume (taggedCell f t r)).toReal := rfl
        _ ≤ (volume (Set.Ioo t₁ t₂)).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hcell_sub)
        _ = (t₂ : ℝ) - (t₁ : ℝ) := by
          rw [unitInterval.volume_Ioo]
          exact ENNReal.toReal_ofReal
            (sub_nonneg.mpr (by exact_mod_cast (ht₁t.trans htt₂).le))
    exact lt_of_le_of_lt hlen_le hspan
  have hHle : taggedHittingTime f t ε ≤ r := by
    unfold taggedHittingTime
    apply csInf_le
    · exact ⟨0, fun x hx => hx.1.le⟩
    · exact ⟨hrpos, hlen⟩
  have hHlt : taggedHittingTime f t ε < f t := lt_of_le_of_lt hHle hrhi
  have htag : t ∈ excursionFragment f (taggedHittingTime f t ε) := ⟨htI, hHlt⟩
  have hmem : t ∈ taggedCell f t (taggedHittingTime f t ε) := by
    change t ∈ connectedComponentIn (excursionFragment f (taggedHittingTime f t ε)) t
    exact mem_connectedComponentIn htag
  exact ⟨hHlt, hmem⟩

theorem taggedCell_subset_splitCell {f : C(I, ℝ)} {m t : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : I,
      |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x)
    {h : ℝ}
    (ht : t ∈ ⋂ l ∈ Set.Iio (f m), taggedCell f m l) (hh : f m ≤ h) :
    taggedCell f t h ⊆ splitCell f m hm := by
  change taggedCell f t h ⊆ interior (⋂ l ∈ Set.Iio (f m), taggedCell f m l)
  apply interior_maximal
  · intro x hx
    apply Set.mem_iInter₂.2
    intro l hl
    have hxt : x ∈ taggedCell f t h := hx
    have hlevel : excursionFragment f h ⊆ excursionFragment f l := by
      intro y hy
      exact ⟨hy.1, lt_trans (lt_of_lt_of_le hl hh) hy.2⟩
    have hxt' : x ∈ connectedComponentIn (excursionFragment f l) t :=
      connectedComponentIn_mono t hlevel hxt
    have htm : t ∈ taggedCell f m l := Set.mem_iInter₂.1 ht l hl
    have heq := connectedComponentIn_eq htm
    change x ∈ connectedComponentIn (excursionFragment f l) m
    rw [heq]
    exact hxt'
  · exact isOpen_taggedCell f t h

theorem volume_splitCell {f : C(I, ℝ)} {m : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : I,
      |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x) :
    volume (splitCell f m hm) = volume (⋂ l ∈ Set.Iio (f m), taggedCell f m l) := by
  let S : Set I := ⋂ l ∈ Set.Iio (f m), taggedCell f m l
  have hS_nonempty : S.Nonempty := by
    refine ⟨m, Set.mem_iInter₂.2 ?_⟩
    intro l hl
    have hml : m ∈ excursionFragment f l := ⟨hm.1, hl⟩
    change m ∈ connectedComponentIn (excursionFragment f l) m
    exact mem_connectedComponentIn hml
  have hS_ord : S.OrdConnected :=
    Set.ordConnected_biInter (fun l hl => ordConnected_taggedCell f m l)
  have hboundary : S \ interior S ⊆ {sInf S, sSup S} := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    have hinfle : sInf S ≤ x := csInf_le (OrderBot.bddBelow S) hx.1
    have hinflt : sInf S < x := lt_of_le_of_ne hinfle (fun heq => hnot.1 heq.symm)
    have hsuple : x ≤ sSup S := le_csSup (OrderTop.bddAbove S) hx.1
    have hxsup : x < sSup S := lt_of_le_of_ne hsuple hnot.2
    obtain ⟨a, haS, hax⟩ := exists_lt_of_csInf_lt hS_nonempty hinflt
    obtain ⟨b, hbS, hxb⟩ := exists_lt_of_lt_csSup hS_nonempty hxsup
    have hab : a < b := hax.trans hxb
    have hIoo_sub : Set.Ioo a b ⊆ S := by
      intro y hy
      have hyseg : y ∈ Set.uIcc a b := by
        simpa only [Set.uIcc_of_le (le_of_lt hab)] using
          (show y ∈ Set.Icc a b from ⟨hy.1.le, hy.2.le⟩)
      exact hS_ord.uIcc_subset haS hbS hyseg
    have hxint : x ∈ interior S :=
      mem_interior_iff_mem_nhds.mpr <| Filter.mem_of_superset (Ioo_mem_nhds hax hxb) hIoo_sub
    exact hx.2 hxint
  have hboundary_null : volume (S \ interior S) = 0 := by
    apply le_antisymm ?_ bot_le
    calc
      volume (S \ interior S) ≤ volume {sInf S, sSup S} := measure_mono hboundary
      _ ≤ volume ({sInf S} : Set I) + volume ({sSup S} : Set I) := by
        calc
          volume {sInf S, sSup S} ≤ volume ({sInf S} ∪ {sSup S}) :=
            measure_mono (by
              intro x hx
              simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] using hx)
          _ ≤ volume ({sInf S} : Set I) + volume ({sSup S} : Set I) := measure_union_le _ _
      _ = 0 := by simp
  have hvolume : volume (interior S) = volume S :=
    measure_eq_measure_of_null_sdiff interior_subset hboundary_null
  change volume (interior S) = volume S
  exact hvolume

theorem taggedFragmentLengthLeft_of_mem_splitCell {f : C(I, ℝ)} {m : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : I,
      |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x)
    {t : I} (ht : t ∈ splitCell f m hm) :
    taggedFragmentLengthLeft f t (f m) = (volume (splitCell f m hm)).toReal := by
  let S : Set I := ⋂ l ∈ Set.Iio (f m), taggedCell f m l
  have htS : t ∈ S := by
    change t ∈ interior S at ht
    exact interior_subset ht
  have hcells (l : ℝ) (hl : l ∈ Set.Iio (f m)) :
      taggedCell f t l = taggedCell f m l :=
    taggedCell_eq_of_mem (Set.mem_iInter₂.1 htS l hl)
  have hinter : (⋂ l ∈ Set.Iio (f m), taggedCell f t l) = S := by
    change (⋂ l ∈ Set.Iio (f m), taggedCell f t l) =
      ⋂ l ∈ Set.Iio (f m), taggedCell f m l
    exact Set.iInter₂_congr hcells
  calc
    taggedFragmentLengthLeft f t (f m) =
        (volume (⋂ l ∈ Set.Iio (f m), taggedCell f t l)).toReal :=
      taggedFragmentLengthLeft_eq f t (f m)
    _ = (volume S).toReal := by rw [hinter]
    _ = (volume (splitCell f m hm)).toReal := by rw [volume_splitCell hm]

theorem splitCell_value_strict {f : C(I, ℝ)} {m : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : I,
      |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x)
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    {x : I} (hx : x ∈ splitCell f m hm) (hxm : x ≠ m) : f m < f x := by
  let S : Set I := ⋂ l ∈ Set.Iio (f m), taggedCell f m l
  have hxS : x ∈ S := by
    change x ∈ interior S at hx
    exact interior_subset hx
  have hle : f m ≤ f x := by
    by_contra hnot
    have hlt : f x < f m := lt_of_not_ge hnot
    let l : ℝ := (f x + f m) / 2
    have hl : l ∈ Set.Iio (f m) := by
      change l < f m
      dsimp [l]
      linarith
    have hxl : x ∈ taggedCell f m l := Set.mem_iInter₂.1 hxS l hl
    have hxf : x ∈ excursionFragment f l := connectedComponentIn_subset _ _ hxl
    exact (not_lt_of_ge (le_of_lt (by dsimp [l]; linarith))) hxf.2
  have hxI : x ∈ Set.Ioo (0 : I) 1 := by
    let l : ℝ := f m - 1
    have hl : l ∈ Set.Iio (f m) := by change l < f m; dsimp [l]; linarith
    have hxl : x ∈ taggedCell f m l := Set.mem_iInter₂.1 hxS l hl
    exact (connectedComponentIn_subset _ _ hxl).1
  have hm_local : IsLocalMin (fun y : I => f y) m := by
    change ∀ᶠ y : I in 𝓝 m, f m ≤ f y
    obtain ⟨δ, hδ, hδmin⟩ := hm.2
    filter_upwards [Metric.ball_mem_nhds m hδ] with y hy
    have hy' : |(y : ℝ) - (m : ℝ)| < δ := by
      change dist (y : I) m < δ at hy
      have hdist : dist (y : I) m = dist (y : ℝ) (m : ℝ) := rfl
      rw [hdist, Real.dist_eq] at hy
      exact hy
    exact hδmin y hy'
  by_contra hnot
  have hEq : f x = f m := le_antisymm (le_of_not_gt hnot) hle
  have hx_local : IsLocalMin (fun y : I => f y) x := by
    change ∀ᶠ y : I in 𝓝 x, f x ≤ f y
    filter_upwards [(isOpen_interior.mem_nhds hx)] with y hy
    have hyS : y ∈ S := interior_subset hy
    rw [hEq]
    by_contra hnot
    have hlt : f y < f m := lt_of_not_ge hnot
    let l : ℝ := (f y + f m) / 2
    have hl : l ∈ Set.Iio (f m) := by change l < f m; dsimp [l]; linarith
    have hyl : y ∈ taggedCell f m l := Set.mem_iInter₂.1 hyS l hl
    have hyf : y ∈ excursionFragment f l := connectedComponentIn_subset _ _ hyl
    exact (not_lt_of_ge (le_of_lt (by dsimp [l]; linarith))) hyf.2
  have hxy : f m ≠ f x := hf.2 m x (by exact_mod_cast hm.1.1) (by exact_mod_cast hm.1.2)
    (by exact_mod_cast hxI.1) (by exact_mod_cast hxI.2)
    hm_local hx_local (Ne.symm hxm)
  exact hxy hEq.symm

theorem taggedCell_eq_splitCell_inter_Iio
    {f : C(I, ℝ)} {m : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : I,
      |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x)
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    {t : I} (ht : t ∈ splitCell f m hm) (htm : t < m) :
    taggedCell f t (f m) = splitCell f m hm ∩ Set.Iio m := by
  have htS : t ∈ ⋂ l ∈ Set.Iio (f m), taggedCell f m l := interior_subset ht
  have hcell_sub := taggedCell_subset_splitCell (f := f) (m := m) (t := t) hm htS le_rfl
  have hsplit_ord : (splitCell f m hm).OrdConnected := by
    apply Set.ordConnected_iff_uIcc_subset.mpr
    intro a ha b hb y hy
    change y ∈ Set.uIcc a b at hy
    change a ∈ interior (⋂ l ∈ Set.Iio (f m), taggedCell f m l) at ha
    change b ∈ interior (⋂ l ∈ Set.Iio (f m), taggedCell f m l) at hb
    let S : Set I := ⋂ l ∈ Set.Iio (f m), taggedCell f m l
    have haS : a ∈ S := interior_subset ha
    have hbS : b ∈ S := interior_subset hb
    have hord : S.OrdConnected := Set.ordConnected_biInter fun l hl => ordConnected_taggedCell f m l
    have hsub : Set.uIcc a b ⊆ S := hord.uIcc_subset haS hbS
    have hyS : y ∈ S := hsub hy
    by_cases hay : a = y
    · subst y
      exact ha
    by_cases hby : b = y
    · subst y
      exact hb
    rcases le_total a b with hab | hba
    · have hycc : y ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hy
      have hay' : a < y := lt_of_le_of_ne hycc.1 hay
      have hyb' : y < b := lt_of_le_of_ne hycc.2 (Ne.symm hby)
      obtain ⟨p, hp⟩ := exists_between hay'
      obtain ⟨q, hq⟩ := exists_between hyb'
      have hsubset : Set.Ioo p q ⊆ S := by
        intro z hz
        have haz : a < z := hp.1.trans hz.1
        have hzb : z < b := hz.2.trans hq.2
        have hzab : z ∈ Set.Icc a b := ⟨haz.le, hzb.le⟩
        exact hsub (by simpa only [Set.uIcc_of_le hab] using hzab)
      have hnhds : Set.Ioo p q ∈ 𝓝 y := Ioo_mem_nhds hp.2 hq.1
      exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hnhds hsubset)
    · have hy' : y ∈ Set.uIcc b a := by simpa only [Set.uIcc_comm] using hy
      have hycc : y ∈ Set.Icc b a := by simpa only [Set.uIcc_of_le hba] using hy'
      have hby' : b < y := lt_of_le_of_ne hycc.1 hby
      have hya' : y < a := lt_of_le_of_ne hycc.2 (Ne.symm hay)
      obtain ⟨p, hp⟩ := exists_between hby'
      obtain ⟨q, hq⟩ := exists_between hya'
      have hsubset : Set.Ioo p q ⊆ S := by
        intro z hz
        have hbz : b < z := hp.1.trans hz.1
        have hza : z < a := hz.2.trans hq.2
        have hzba : z ∈ Set.Icc b a := ⟨hbz.le, hza.le⟩
        have hzab : z ∈ Set.uIcc a b := by
          have : z ∈ Set.uIcc b a := by simpa only [Set.uIcc_of_le hba] using hzba
          simpa only [Set.uIcc_comm] using this
        exact hsub hzab
      have hnhds : Set.Ioo p q ∈ 𝓝 y := Ioo_mem_nhds hp.2 hq.1
      exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hnhds hsubset)
  ext x
  constructor
  · intro hx
    have hxsplit : x ∈ splitCell f m hm := hcell_sub hx
    have hxm : x < m := by
      by_contra hnot
      have hmx : m ≤ x := le_of_not_gt hnot
      have hseg := (mem_taggedCell_iff f t x (f m)).mp hx
      have hmseg : m ∈ Set.uIcc t x := by
        simpa only [Set.uIcc_of_le (htm.le.trans hmx)] using
          (show m ∈ Set.Icc t x from ⟨htm.le, hmx⟩)
      have hmf : m ∈ excursionFragment f (f m) := hseg hmseg
      exact (lt_irrefl (f m)) hmf.2
    exact ⟨hxsplit, hxm⟩
  · intro hx
    rcases hx with ⟨hxsplit, hxm⟩
    apply (mem_taggedCell_iff f t x (f m)).mpr
    intro y hy
    have hySplit : y ∈ splitCell f m hm := hsplit_ord.uIcc_subset ht hxsplit hy
    have hym : y < m := by
      rcases le_total t x with htx | hxt
      · have hy' : y ≤ x := by
          have hycc : y ∈ Set.Icc t x := by
            simpa only [Set.uIcc_of_le htx] using hy
          exact hycc.2
        exact lt_of_le_of_lt hy' hxm
      · have hy' : y ≤ t := by
          have hycomm : y ∈ Set.uIcc x t := by simpa only [Set.uIcc_comm] using hy
          have hycc : y ∈ Set.Icc x t := by
            simpa only [Set.uIcc_of_le hxt] using hycomm
          exact hycc.2
        exact lt_of_le_of_lt hy' htm
    have hymne : y ≠ m := ne_of_lt hym
    have hyStrict := splitCell_value_strict hm hf hySplit hymne
    have hyInterior : y ∈ Set.Ioo (0 : I) 1 := by
      let S : Set I := ⋂ l ∈ Set.Iio (f m), taggedCell f m l
      have hyS : y ∈ S := by change y ∈ interior S at hySplit; exact interior_subset hySplit
      let l : ℝ := f m - 1
      have hl : l ∈ Set.Iio (f m) := by change l < f m; dsimp [l]; linarith
      have hyl : y ∈ taggedCell f m l := Set.mem_iInter₂.1 hyS l hl
      exact (connectedComponentIn_subset _ _ hyl).1
    exact ⟨hyInterior, hyStrict⟩

theorem taggedCell_eq_splitCell_inter_Ioi
    {f : C(I, ℝ)} {m : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : I,
      |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x)
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    {t : I} (ht : t ∈ splitCell f m hm) (hmt : m < t) :
    taggedCell f t (f m) = splitCell f m hm ∩ Set.Ioi m := by
  have htS : t ∈ ⋂ l ∈ Set.Iio (f m), taggedCell f m l := interior_subset ht
  have hcell_sub := taggedCell_subset_splitCell (f := f) (m := m) (t := t) hm htS le_rfl
  have hsplit_ord : (splitCell f m hm).OrdConnected := by
    apply Set.ordConnected_iff_uIcc_subset.mpr
    intro a ha b hb y hy
    change y ∈ Set.uIcc a b at hy
    change a ∈ interior (⋂ l ∈ Set.Iio (f m), taggedCell f m l) at ha
    change b ∈ interior (⋂ l ∈ Set.Iio (f m), taggedCell f m l) at hb
    let S : Set I := ⋂ l ∈ Set.Iio (f m), taggedCell f m l
    have haS : a ∈ S := interior_subset ha
    have hbS : b ∈ S := interior_subset hb
    have hord : S.OrdConnected := Set.ordConnected_biInter fun l hl => ordConnected_taggedCell f m l
    have hsub : Set.uIcc a b ⊆ S := hord.uIcc_subset haS hbS
    have hyS : y ∈ S := hsub hy
    by_cases hay : a = y
    · subst y
      exact ha
    by_cases hby : b = y
    · subst y
      exact hb
    rcases le_total a b with hab | hba
    · have hycc : y ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hy
      have hay' : a < y := lt_of_le_of_ne hycc.1 hay
      have hyb' : y < b := lt_of_le_of_ne hycc.2 (Ne.symm hby)
      obtain ⟨p, hp⟩ := exists_between hay'
      obtain ⟨q, hq⟩ := exists_between hyb'
      have hsubset : Set.Ioo p q ⊆ S := by
        intro z hz
        have haz : a < z := hp.1.trans hz.1
        have hzb : z < b := hz.2.trans hq.2
        have hzab : z ∈ Set.Icc a b := ⟨haz.le, hzb.le⟩
        exact hsub (by simpa only [Set.uIcc_of_le hab] using hzab)
      have hnhds : Set.Ioo p q ∈ 𝓝 y := Ioo_mem_nhds hp.2 hq.1
      exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hnhds hsubset)
    · have hy' : y ∈ Set.uIcc b a := by simpa only [Set.uIcc_comm] using hy
      have hycc : y ∈ Set.Icc b a := by simpa only [Set.uIcc_of_le hba] using hy'
      have hby' : b < y := lt_of_le_of_ne hycc.1 hby
      have hya' : y < a := lt_of_le_of_ne hycc.2 (Ne.symm hay)
      obtain ⟨p, hp⟩ := exists_between hby'
      obtain ⟨q, hq⟩ := exists_between hya'
      have hsubset : Set.Ioo p q ⊆ S := by
        intro z hz
        have hbz : b < z := hp.1.trans hz.1
        have hza : z < a := hz.2.trans hq.2
        have hzba : z ∈ Set.Icc b a := ⟨hbz.le, hza.le⟩
        have hzab : z ∈ Set.uIcc a b := by
          have : z ∈ Set.uIcc b a := by simpa only [Set.uIcc_of_le hba] using hzba
          simpa only [Set.uIcc_comm] using this
        exact hsub hzab
      have hnhds : Set.Ioo p q ∈ 𝓝 y := Ioo_mem_nhds hp.2 hq.1
      exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hnhds hsubset)
  ext x
  constructor
  · intro hx
    have hxsplit : x ∈ splitCell f m hm := hcell_sub hx
    have hmx : m < x := by
      by_contra hnot
      have hxm : x ≤ m := le_of_not_gt hnot
      have hseg := (mem_taggedCell_iff f t x (f m)).mp hx
      have hmseg : m ∈ Set.uIcc t x := by
        have hxt : x ≤ t := hxm.trans hmt.le
        have hmcc : m ∈ Set.Icc x t := ⟨hxm, le_of_lt hmt⟩
        have hmcc' : m ∈ Set.uIcc x t := by
          simpa only [Set.uIcc_of_le hxt] using hmcc
        simpa only [Set.uIcc_comm] using hmcc'
      have hmf : m ∈ excursionFragment f (f m) := hseg hmseg
      exact (lt_irrefl (f m)) hmf.2
    exact ⟨hxsplit, hmx⟩
  · intro hx
    rcases hx with ⟨hxsplit, hmx⟩
    apply (mem_taggedCell_iff f t x (f m)).mpr
    intro y hy
    have hySplit : y ∈ splitCell f m hm := hsplit_ord.uIcc_subset ht hxsplit hy
    have hmy : m < y := by
      rcases le_total t x with htx | hxt
      · have hy' : t ≤ y := by
          have hycc : y ∈ Set.Icc t x := by simpa only [Set.uIcc_of_le htx] using hy
          exact hycc.1
        exact lt_of_lt_of_le hmt hy'
      · have hy' : x ≤ y := by
          have hycomm : y ∈ Set.uIcc x t := by simpa only [Set.uIcc_comm] using hy
          have hycc : y ∈ Set.Icc x t := by simpa only [Set.uIcc_of_le hxt] using hycomm
          exact hycc.1
        exact lt_of_lt_of_le hmx hy'
    have hymne : y ≠ m := ne_of_gt hmy
    have hyStrict := splitCell_value_strict hm hf hySplit hymne
    have hyInterior : y ∈ Set.Ioo (0 : I) 1 := by
      let S : Set I := ⋂ l ∈ Set.Iio (f m), taggedCell f m l
      have hyS : y ∈ S := by change y ∈ interior S at hySplit; exact interior_subset hySplit
      let l : ℝ := f m - 1
      have hl : l ∈ Set.Iio (f m) := by change l < f m; dsimp [l]; linarith
      have hyl : y ∈ taggedCell f m l := Set.mem_iInter₂.1 hyS l hl
      exact (connectedComponentIn_subset _ _ hyl).1
    exact ⟨hyInterior, hyStrict⟩

end LISPowerLaw.Proofs.FragmentCells

end
