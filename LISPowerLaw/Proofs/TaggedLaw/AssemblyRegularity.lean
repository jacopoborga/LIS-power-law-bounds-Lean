module

public import LISPowerLaw.Proofs.TagBranching.InteriorPositivity
public import LISPowerLaw.Proofs.TaggedLaw.TL1
public import LISPowerLaw.Proofs.TaggedLaw.TL5
public import LISPowerLaw.Proofs.TagBranching.Definitions
public import LISPowerLaw.Proofs.TagBranching.CellGeometry
public import LISPowerLaw.Proofs.TaggedLaw.TL3
public import LISPowerLaw.Proofs.Lamperti.PathProperties
public import LISPowerLaw.Frozen.D89_taggedLampertiXi

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- Almost surely, the tagged fragment length is a Lamperti path with lifetime equal to the
excursion height at the independent uniform tag. -/
theorem ae_isLampertiPath_taggedFragmentLength {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P) (hU : HasLaw U (volume : Measure I) P) :
    ∀ᵐ ω ∂P, Lamperti.IsLampertiPath (taggedFragmentLength (e ω) (U ω)) (e ω (U ω)) := by
  have hregular := LISPowerLaw.Proofs.TagBranching.ae_tag_interior_and_positive
    P e U he_meas he hU
  have hpositive := LISPowerLaw.Proofs.ExcursionRegularity.ae_pos_interior e he_meas he
  filter_upwards [hregular, hpositive] with ω hω hpos
  exact isLampertiPath_taggedFragmentLength (e ω)
    (fun t ht => hpos t ht.1 ht.2) (U ω) hω.1


/-- Almost surely, the tagged Lamperti process has the path clauses inherited from a Lamperti
path: it starts at zero, is monotone and right-continuous, and is finite exactly before the clock
crosses the lifetime. -/
theorem ae_taggedLampertiXi_path_properties {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P) (hU : HasLaw U (volume : Measure I) P) :
    ∀ᵐ ω ∂P,
      taggedLampertiXi (e ω) (U ω) 0 = 0 ∧
      Monotone (taggedLampertiXi (e ω) (U ω)) ∧
      (∀ u : ℝ≥0, ContinuousWithinAt (taggedLampertiXi (e ω) (U ω)) (Set.Ici u) u) ∧
      ∀ u : ℝ≥0,
        (taggedLampertiXi (e ω) (U ω) u ≠ ⊤ ↔
          ∃ h, ∃ hh : 0 ≤ h, h < e ω (U ω) ∧
            (u : ℝ≥0∞) < taggedLampertiClock (e ω) (U ω) ⟨h, hh⟩) := by
  filter_upwards [ae_isLampertiPath_taggedFragmentLength P e U he_meas he hU] with ω hF
  have hpath := Lamperti.xiOf_path hF
  have hxi : taggedLampertiXi (e ω) (U ω) =
      Lamperti.xiOf (fun r => taggedFragmentLength (e ω) (U ω) r) := rfl
  have hclock : ∀ h : Set.Ici (0 : ℝ),
      taggedLampertiClock (e ω) (U ω) h =
        Lamperti.clockOf (fun r => taggedFragmentLength (e ω) (U ω) r) h := by
    intro h
    rfl
  simpa only [hxi, hclock] using hpath





/-- The killed, nonnegative-extended Lamperti process is measurable at each time. -/
theorem measurable_taggedLampertiXi_toENNReal {Ω : Type*} [MeasurableSpace Ω]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (hU_meas : Measurable U) :
    ∀ u : ℝ≥0, Measurable fun ω => (taggedLampertiXi (e ω) (U ω) u).toENNReal := by
  obtain ⟨Ξ, hΞmeas, hΞid⟩ := exists_measurable_xiMap
  have hconv : Measurable fun x : EReal => x.toENNReal := by
    have hform : (fun x : EReal => x.toENNReal) =
        fun x => if x = ⊤ then ⊤ else ENNReal.ofReal x.toReal := by
      funext x
      by_cases hx : x = ⊤
      · simp [hx]
      · simp [hx]
    rw [hform]
    exact Measurable.ite (measurableSet_singleton ⊤) measurable_const
      (ENNReal.measurable_ofReal.comp measurable_ereal_toReal)
  have hpath : Measurable fun ω : Ω => (⇑(e ω) : I → ℝ) :=
    measurable_pi_iff.2 (fun t => he_meas t)
  intro u
  have hcoord : Measurable fun ω : Ω => Ξ (⇑(e ω), U ω) u :=
    (measurable_pi_apply u).comp (hΞmeas.comp (hpath.prodMk hU_meas))
  have heq : (fun ω : Ω => Ξ (⇑(e ω), U ω) u) =
      fun ω => taggedLampertiXi (e ω) (U ω) u := by
    funext ω
    exact congrFun (hΞid (e ω) (U ω)) u
  have heq' : (fun ω : Ω => (Ξ (⇑(e ω), U ω) u).toENNReal) =
      fun ω => (taggedLampertiXi (e ω) (U ω) u).toENNReal := by
    funext ω
    rw [congrFun heq ω]
  exact heq'.symm ▸ hconv.comp hcoord
/-- Almost surely, the killed `ℝ≥0∞` version starts at zero and is monotone. -/
theorem ae_taggedLampertiXi_toENNReal_zero_mono {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P) (hU : HasLaw U (volume : Measure I) P) :
    ∀ᵐ ω ∂P,
      (taggedLampertiXi (e ω) (U ω) 0).toENNReal = 0 ∧
        Monotone (fun u : ℝ≥0 => (taggedLampertiXi (e ω) (U ω) u).toENNReal) := by
  filter_upwards [ae_isLampertiPath_taggedFragmentLength P e U he_meas he hU] with ω hF
  have hpath := Lamperti.xiOf_path hF
  have hxi : taggedLampertiXi (e ω) (U ω) =
      Lamperti.xiOf (fun r => taggedFragmentLength (e ω) (U ω) r) := rfl
  have hstart : taggedLampertiXi (e ω) (U ω) 0 = 0 := by
    simpa only [hxi] using hpath.1
  have hmono : Monotone (taggedLampertiXi (e ω) (U ω)) := by
    simpa only [hxi] using hpath.2.1
  refine ⟨?_, ?_⟩
  · rw [hstart]
    exact EReal.toENNReal_zero
  · intro a b hab
    exact EReal.toENNReal_le_toENNReal (hmono hab)

/-- The Lamperti concatenation identity applies to a tagged parent and its rescaled child once
both paths are Lamperti paths and the fragment lengths obey the Brownian scaling identity. -/
theorem taggedLampertiXi_add_eq_child_of_scaling (e : C(I, ℝ)) (t : I) (τ : ℝ)
    (g : C(I, ℝ))
    (H H' : ℝ) (hF : Lamperti.IsLampertiPath (taggedFragmentLength e t) H)
    (hG : Lamperti.IsLampertiPath (taggedFragmentLength g (TagBranching.childTag e t τ)) H')
    (u : ℝ≥0) (hu : taggedLampertiXi e t u ≠ ⊤)
    (hscale : ∀ r, 0 ≤ r →
      taggedFragmentLength e t
          (sInf {h : ℝ | ∃ hh : 0 ≤ h,
            (u : ℝ≥0∞) < Lamperti.clockOf (taggedFragmentLength e t) ⟨h, hh⟩} + r) =
        taggedFragmentLength e t
          (sInf {h : ℝ | ∃ hh : 0 ≤ h,
            (u : ℝ≥0∞) < Lamperti.clockOf (taggedFragmentLength e t) ⟨h, hh⟩}) *
          taggedFragmentLength g (TagBranching.childTag e t τ)
            (r / Real.sqrt (taggedFragmentLength e t
              (sInf {h : ℝ | ∃ hh : 0 ≤ h,
                (u : ℝ≥0∞) < Lamperti.clockOf (taggedFragmentLength e t) ⟨h, hh⟩})))) :
    ∀ v : ℝ≥0,
      taggedLampertiXi e t (u + v) =
        taggedLampertiXi e t u +
          taggedLampertiXi g (TagBranching.childTag e t τ) v := by
  have hxi : taggedLampertiXi e t =
      Lamperti.xiOf (taggedFragmentLength e t) := rfl
  have hchild : taggedLampertiXi g (TagBranching.childTag e t τ) =
      Lamperti.xiOf (taggedFragmentLength g (TagBranching.childTag e t τ)) := rfl
  rw [hxi] at hu
  have hsum := Lamperti.xiOf_concat hF hG u hu hscale
  intro v
  rw [hxi, hchild]
  exact hsum v



/-- The rescaled child tag is interior, and its child path is positive at every interior point. -/
theorem childTag_interior_childPath_pos (e : C(I, ℝ)) (t : I) (h : ℝ)
    (ht : t ∈ Set.Ioo (0 : I) 1) (hh : h < e t) :
    TagBranching.childTag e t h ∈ Set.Ioo (0 : I) 1 ∧
      ∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < TagBranching.childPath e t h u := by
  have hlo := TagBranching.cellLo_lt_tag_of_superlevel ht hh
  have hhi := TagBranching.tag_lt_cellHi_of_superlevel ht hh
  have hwidth := TagBranching.cellLo_lt_cellHi_of_superlevel ht hh
  have htagcoord := TagBranching.childTag_eq_rescaledCoord_of_superlevel ht hh
  have htagreal : 0 < (TagBranching.childTag e t h : ℝ) ∧
      (TagBranching.childTag e t h : ℝ) < 1 := by
    rw [htagcoord]
    constructor
    · exact div_pos (sub_pos.mpr hlo) (sub_pos.mpr hwidth)
    · apply (div_lt_one (sub_pos.mpr hwidth)).2
      linarith
  have htag : TagBranching.childTag e t h ∈ Set.Ioo (0 : I) 1 := by
    exact_mod_cast htagreal
  refine ⟨htag, ?_⟩
  intro u hu
  let y : ℝ := (1 - (u : ℝ)) * TagBranching.cellLo e t h +
    (u : ℝ) * TagBranching.cellHi e t h
  have huR : 0 < (u : ℝ) ∧ (u : ℝ) < 1 := by exact_mod_cast hu
  have hylo : TagBranching.cellLo e t h < y := by
    dsimp [y]
    nlinarith [huR.1, hwidth]
  have hyhi : y < TagBranching.cellHi e t h := by
    dsimp [y]
    nlinarith [huR.2, hwidth]
  have hlo0 : 0 ≤ TagBranching.cellLo e t h := by
    unfold TagBranching.cellLo
    exact_mod_cast (sInf (TagBranching.cellOf e t h)).property.1
  have hhi1 : TagBranching.cellHi e t h ≤ 1 := by
    unfold TagBranching.cellHi
    exact_mod_cast (sSup (TagBranching.cellOf e t h)).property.2
  have hyI : y ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor <;> linarith
  let x : I := ⟨y, ⟨le_of_lt hyI.1, le_of_lt hyI.2⟩⟩
  have hxcell : x ∈ TagBranching.cellOf e t h :=
    TagBranching.mem_cellOf_between_endpoints ht hh hylo hyhi
  have hxlevel := TagBranching.cellOf_subset_superlevel e t h hxcell
  have hxpositive : 0 < e x - h := sub_pos.mpr hxlevel.2
  have hdenom : 0 < Real.sqrt (TagBranching.cellHi e t h - TagBranching.cellLo e t h) :=
    Real.sqrt_pos.2 (sub_pos.mpr hwidth)
  have hproj : Set.projIcc 0 1 zero_le_one y = x :=
    Set.projIcc_of_mem zero_le_one ⟨hyI.1.le, hyI.2.le⟩
  have hformula : TagBranching.childPath e t h u =
      (e x - h) / Real.sqrt (TagBranching.cellHi e t h - TagBranching.cellLo e t h) := by
    simp [TagBranching.childPath, y, x, hproj]
  rw [hformula]
  exact div_pos hxpositive hdenom

/-- TL3 supplies the scaling premise at the inverse clock height, hence Lamperti's theorem gives
additivity of the tagged process across the rescaled child. -/
theorem taggedLampertiXi_add_eq_child_of_TL3 (e : C(I, ℝ)) (t : I)
    (ht : t ∈ Set.Ioo (0 : I) 1)
    (hpos : ∀ x : I, x ∈ Set.Ioo (0 : I) 1 → 0 < e x)
    (g : C(I, ℝ)) (u : ℝ≥0)
    (hg : ∀ x, g x = TagBranching.childPath e t
      (sInf {h : ℝ | ∃ hh : 0 ≤ h,
        (u : ℝ≥0∞) < Lamperti.clockOf (taggedFragmentLength e t) ⟨h, hh⟩}) x)
    (hu : taggedLampertiXi e t u ≠ ⊤) :
    ∀ v : ℝ≥0,
      taggedLampertiXi e t (u + v) = taggedLampertiXi e t u +
        taggedLampertiXi g (TagBranching.childTag e t
          (sInf {h : ℝ | ∃ hh : 0 ≤ h,
            (u : ℝ≥0∞) < Lamperti.clockOf (taggedFragmentLength e t) ⟨h, hh⟩})) v := by
  have hF : Lamperti.IsLampertiPath (taggedFragmentLength e t) (e t) :=
    isLampertiPath_taggedFragmentLength e hpos t ht
  have hxi : taggedLampertiXi e t = Lamperti.xiOf (taggedFragmentLength e t) := rfl
  have hu' : Lamperti.xiOf (taggedFragmentLength e t) u ≠ ⊤ := by
    rw [← hxi]
    exact hu
  obtain ⟨a, ha0, haH, haClock⟩ :=
    (Lamperti.xiOf_ne_top_iff hF u).1 hu'
  let S : Set ℝ := {h | ∃ hh : 0 ≤ h,
    (u : ℝ≥0∞) < Lamperti.clockOf (taggedFragmentLength e t) ⟨h, hh⟩}
  have hS : S.Nonempty := ⟨a, ha0, haClock⟩
  have hSbound : BddBelow S := ⟨0, fun x hx => hx.choose⟩
  have hstar0 : 0 ≤ sInf S := le_csInf hS (fun x hx => hx.choose)
  have hstarH : sInf S < e t := by
    have hle : sInf S ≤ a := csInf_le hSbound ⟨ha0, haClock⟩
    exact lt_of_le_of_lt hle haH
  have hgS : ∀ x, g x = TagBranching.childPath e t (sInf S) x := by
    intro x
    simpa only [S] using hg x
  obtain ⟨htag, hchildPos⟩ :=
    childTag_interior_childPath_pos e t (sInf S) ht hstarH
  have hGpos : ∀ x : I, x ∈ Set.Ioo (0 : I) 1 → 0 < g x := by
    intro x hx
    rw [hgS x]
    exact hchildPos x hx
  have hG : Lamperti.IsLampertiPath (taggedFragmentLength g (TagBranching.childTag e t (sInf S)))
      (g (TagBranching.childTag e t (sInf S))) :=
    isLampertiPath_taggedFragmentLength g hGpos (TagBranching.childTag e t (sInf S)) htag
  have hchildLen (r : ℝ) :
      taggedFragmentLength g (TagBranching.childTag e t (sInf S))
          (r / Real.sqrt (taggedFragmentLength e t (sInf S))) =
        ((volume : Measure I) (connectedComponentIn
          {x : I | x ∈ Set.Ioo (0 : I) 1 ∧
            r / Real.sqrt (taggedFragmentLength e t (sInf S)) <
              TagBranching.childPath e t (sInf S) x}
          (TagBranching.childTag e t (sInf S)))).toReal := by
    unfold taggedFragmentLength
    apply congrArg ENNReal.toReal
    congr 1
    ext y
    simp only [LISPowerLaw.taggedCell, LISPowerLaw.excursionFragment]
    simp only [hgS]
  have hscale : ∀ r, 0 ≤ r →
      taggedFragmentLength e t (sInf S + r) =
        taggedFragmentLength e t (sInf S) *
          taggedFragmentLength g (TagBranching.childTag e t (sInf S))
            (r / Real.sqrt (taggedFragmentLength e t (sInf S))) := by
    intro r hr
    rw [hchildLen]
    exact taggedFragmentLength_add_eq_mul_child e hpos t ht (sInf S) hstar0 hstarH r hr
  have hsum := taggedLampertiXi_add_eq_child_of_scaling e t (sInf S) g
    (e t) (g (TagBranching.childTag e t (sInf S))) hF hG u hu hscale
  simpa only [S] using hsum
/-- Pointwise, a finite tagged Lamperti value can only have its inverse cut below the tagged
height. -/
theorem taggedInverseClock_lt_lifetime_of_alive (e : C(I, ℝ)) (t : I) (u : ℝ≥0)
    (hu : taggedLampertiXi e t u ≠ ⊤) :
    sInf {h : ℝ | ∃ hh : 0 ≤ h,
      (u : ℝ≥0∞) < taggedLampertiClock e t ⟨h, hh⟩} < e t := by
  let hstar := sInf {h : ℝ | ∃ hh : 0 ≤ h,
    (u : ℝ≥0∞) < taggedLampertiClock e t ⟨h, hh⟩}
  have hlength : taggedFragmentLength e t hstar ≠ 0 := by
    simpa [hstar, taggedLampertiXi] using hu
  by_contra hnot
  have hge : e t ≤ hstar := le_of_not_gt hnot
  have hcell : TagBranching.cellOf e t hstar = ∅ :=
    TagBranching.cellOf_eq_empty_of_not_superlevel (Or.inr hge)
  have hzero : taggedFragmentLength e t hstar = 0 := by
    unfold taggedFragmentLength
    rw [← TagBranching.cellOf_eq_taggedCell, hcell]
    simp
  exact hlength hzero

/-- The inverse-clock cut is nonnegative, including when its defining set is empty. -/
theorem taggedInverseClock_nonneg (e : C(I, ℝ)) (t : I) (u : ℝ≥0) :
    0 ≤ sInf {h : ℝ | ∃ hh : 0 ≤ h,
      (u : ℝ≥0∞) < taggedLampertiClock e t ⟨h, hh⟩} := by
  apply Real.sInf_nonneg
  intro h hh
  exact hh.choose
end LISPowerLaw.Proofs.TaggedLaw

end
