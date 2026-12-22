module

public import LISPowerLaw.Frozen.D63_taggedFragmentLength
public import LISPowerLaw.Frozen.D107_balancedCell
public import LISPowerLaw.Proofs.FragmentCells.Core
public import LISPowerLaw.Proofs.BalancedPoisson.PoissonJump
public import LISPowerLaw.Proofs.GateStatements.INT
public import LISPowerLaw.Proofs.GateStatements.W3
public import LISPowerLaw.Proofs.Regularity.BrownianGerm
public import LISPowerLaw.Proofs.Regularity.Measurability
public import LISPowerLaw.Proofs.ExcursionRegularity.Positivity
public import LISPowerLaw.Proofs.BalancedPoisson.T134Passage

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

universe u

/-- On the finite, non-bottom branch, the balanced cell has the tagged fragment
length at its selected height. This is the pathwise volume identity used at the
start of the T134 argument. -/
theorem balancedCell_volume_eq_taggedFragmentLength
    (e : C(I, ℝ)) (s : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) (t : I) (m : ℕ)
    (hTop : nthBalancedNegHeight e s r t m ≠ ⊤)
    (hBot : nthBalancedNegHeight e s r t m ≠ ⊥) :
    (volume (balancedCell e s r t m)).toReal =
      taggedFragmentLength e t (nthBalancedNegHeight e s r t m).toReal := by
  simp [balancedCell, hTop, hBot, taggedFragmentLength]

/-- The T119 mirror supplies the Lamperti formula at every height below the
excursion maximum, simultaneously almost surely. -/
theorem ae_taggedFragmentLength_lampertiTimeChange_of_T119
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P)
    (h119 : GateStatements.prop2_3_law_tagged.{u}) :
    ∀ᵐ ω ∂P, ∀ h : ℝ, ∀ hh : 0 ≤ h, h < e ω (U ω) →
      lampertiTimeChange (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
          ⟨h, hh⟩ ≠ ⊤ ∧
        taggedFragmentLength (e ω) (U ω) h =
          Real.exp (-(taggedLampertiXi (e ω) (U ω)
            (lampertiTimeChange
              (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal) ⟨h, hh⟩).toNNReal).toReal) := by
  exact (h119 P e U he_meas he hU hU_ind).2.2

theorem ae_nthBalancedNegHeight_ne_top_of_T132
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (m : ℕ)
    (h132 : GateStatements.nthBalancedNegHeight_lt_top.{u}) :
    ∀ᵐ ω ∂P, nthBalancedNegHeight (e ω) (s ω) r (U ω) m ≠ ⊤ := by
  filter_upwards [h132 p hp0 hp1 P e s U he_meas he hs hes hU hU_ind r m] with ω hω
  exact ne_of_lt hω

/-- A positive index forces its extended-real order statistic away from `⊥`.
The compact path has a global minimum, which bounds every admissible height. -/
theorem nthBalancedNegHeight_ne_bot_of_pos
    (f : C(I, ℝ)) (w : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) (t : I)
    {k : ℕ} (hk : 0 < k) : nthBalancedNegHeight f w r t k ≠ ⊥ := by
  obtain ⟨m₀, _hm₀, hmmin⟩ :=
    isCompact_univ.exists_isMinOn (Set.univ_nonempty : (Set.univ : Set I).Nonempty)
      f.continuous.continuousOn
  let a := f m₀
  have hbound : ∀ h : ℝ,
      (k : ℕ∞) ≤ (balancedNegHeights f w r t ∩ Set.Iic h).encard → a ≤ h := by
    intro h hh
    have hnonempty : (balancedNegHeights f w r t ∩ Set.Iic h).Nonempty := by
      apply Set.one_le_encard_iff_nonempty.mp
      exact le_trans (by exact_mod_cast hk) hh
    obtain ⟨b, hb⟩ := hnonempty
    rw [balancedNegHeights] at hb
    rcases hb.1 with ⟨m, hm, hsg, hmb, _htS, _hbal⟩
    have hmin : a ≤ f m := hmmin (Set.mem_univ m)
    rw [hmb] at hmin
    exact le_trans hmin hb.2
  have hle : (a : EReal) ≤ nthBalancedNegHeight f w r t k := by
    unfold nthBalancedNegHeight
    apply le_iInf
    intro h
    apply le_iInf
    intro hh
    exact EReal.coe_le_coe_iff.mpr (hbound h hh)
  intro hbot
  have hlebot : (a : EReal) ≤ (⊥ : EReal) := hbot ▸ hle
  exact EReal.coe_ne_bot a (le_bot_iff.mp hlebot)

theorem balancedNegHeight_lt_eval_of_not_localMin
    (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) {t : I}
    (ht : ¬ IsLocalMin (fun x : I => f x) t) {b : ℝ}
    (hb : b ∈ balancedNegHeights f w r t) : b < f t := by
  rw [balancedNegHeights] at hb
  rcases hb with ⟨m, hm, hsg, hmb, htS, _hbal⟩
  have hmS := minSign_splitCellWitness f w m Sign.minus hm hsg
  have hlocal : IsLocalMin (fun x : I => f x) m := by
    change ∀ᶠ x : I in 𝓝 m, f m ≤ f x
    obtain ⟨ε, hε, hmin⟩ := hmS.2
    filter_upwards [Metric.ball_mem_nhds m hε] with x hx
    exact hmin x (by exact_mod_cast (Metric.mem_ball.mp hx))
  have htm : t ≠ m := by
    intro heq
    subst t
    exact ht hlocal
  rw [← hmb]
  exact LISPowerLaw.Proofs.FragmentCells.splitCell_value_strict hmS hf htS htm

/-- A finite positive-index balanced order statistic lies below the path value
at every tag that is not a local minimum. -/
theorem nthBalancedNegHeight_lt_eval_of_not_localMin
    (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) {t : I} {k : ℕ}
    (hk : 0 < k) (ht : ¬ IsLocalMin (fun x : I => f x) t)
    (hfinite : nthBalancedNegHeight f w r t k ≠ ⊤) :
    nthBalancedNegHeight f w r t k < (f t : EReal) := by
  have hthreshold : ∃ h : ℝ, (k : ℕ∞) ≤
      (balancedNegHeights f w r t ∩ Set.Iic h).encard := by
    by_contra hnone
    have hQfalse : ∀ h : ℝ, ¬ (k : ℕ∞) ≤
        (balancedNegHeights f w r t ∩ Set.Iic h).encard := by
      intro h hh
      exact hnone ⟨h, hh⟩
    apply hfinite
    unfold nthBalancedNegHeight
    simp [hQfalse]
  obtain ⟨h, hh⟩ := hthreshold
  obtain ⟨T, hTsub, hTcard⟩ := Set.exists_subset_encard_eq hh
  have hTcardNat : T.encard = (k : ℕ∞) := hTcard
  have hTfinite : T.Finite := Set.finite_of_encard_eq_coe (by exact_mod_cast hTcardNat)
  have hTpos : 1 ≤ T.encard := by rw [hTcardNat]; exact_mod_cast hk
  have hTne : T.Nonempty := Set.one_le_encard_iff_nonempty.mp hTpos
  let F := hTfinite.toFinset
  have hFne : F.Nonempty := by simpa [F] using hTne
  let c := F.max' hFne
  have hcT : c ∈ T := by
    have hcF : c ∈ F := Finset.max'_mem F hFne
    simpa [F, c] using hcF
  have hcS : c ∈ balancedNegHeights f w r t ∩ Set.Iic h := hTsub hcT
  have hcf : c < f t := balancedNegHeight_lt_eval_of_not_localMin f hf w r ht hcS.1
  have hkc : (k : ℕ∞) ≤
      (balancedNegHeights f w r t ∩ Set.Iic c).encard := by
    calc
      (k : ℕ∞) = T.encard := hTcardNat.symm
      _ ≤ (balancedNegHeights f w r t ∩ Set.Iic c).encard := Set.encard_mono (by
        intro b hb
        have hbT : b ∈ T := hb
        have hbF : b ∈ F := hTfinite.mem_toFinset.mpr hbT
        have hbc : b ≤ c := Finset.le_max' F b hbF
        exact ⟨(hTsub hbT).1, hbc⟩)
  have hle : nthBalancedNegHeight f w r t k ≤ (c : EReal) := by
    unfold nthBalancedNegHeight
    exact iInf_le_of_le c (iInf_le_of_le hkc le_rfl)
  exact lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr hcf)

/-- A regular point has lower values arbitrarily close on the left, so it cannot
be a local minimum. -/
theorem not_isLocalMin_of_isRegularPoint {f : I → ℝ} {t : I}
    (ht : IsRegularPoint f t) : ¬ IsLocalMin f t := by
  intro hlocal
  change ∀ᶠ x : I in 𝓝 t, f t ≤ f x at hlocal
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hlocal
  obtain ⟨t₁, h₁, h₂, h₃⟩ := (ht ε hε).1
  have hdist : dist t₁ t < ε := by
    change |(t₁ : ℝ) - (t : ℝ)| < ε
    rw [abs_lt]
    constructor
    · linarith
    · have h₂R : (t₁ : ℝ) < (t : ℝ) := by exact_mod_cast h₂
      linarith
  have hlocal₁ : f t ≤ f t₁ := hball (Metric.mem_ball.mpr hdist)
  exact (not_le_of_gt h₃) hlocal₁

/-- At a regular sampled tag, every finite positive-index balanced height is
strictly below the tag's path value. -/
theorem nthBalancedNegHeight_lt_eval_of_isRegularPoint
    (f : C(I, ℝ))
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (w : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) {t : I} {k : ℕ}
    (hk : 0 < k) (hfinite : nthBalancedNegHeight f w r t k ≠ ⊤)
    (ht : IsRegularPoint f t) :
    nthBalancedNegHeight f w r t k < (f t : EReal) := by
  exact nthBalancedNegHeight_lt_eval_of_not_localMin f hf w r hk
    (not_isLocalMin_of_isRegularPoint ht) hfinite

/-- If the path is positive on the interior, every positive-index balanced
order statistic is nonnegative. -/
theorem nthBalancedNegHeight_nonneg_of_posInterior
    (f : C(I, ℝ)) (w : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) (t : I)
    {k : ℕ} (hk : 0 < k)
    (hpos : ∀ x : I, x ∈ Set.Ioo (0 : I) 1 → 0 < f x) :
    (0 : EReal) ≤ nthBalancedNegHeight f w r t k := by
  have hbound : ∀ h : ℝ,
      (k : ℕ∞) ≤ (balancedNegHeights f w r t ∩ Set.Iic h).encard → 0 ≤ h := by
    intro h hh
    have hnonempty : (balancedNegHeights f w r t ∩ Set.Iic h).Nonempty := by
      apply Set.one_le_encard_iff_nonempty.mp
      exact le_trans (by exact_mod_cast hk) hh
    obtain ⟨b, hb⟩ := hnonempty
    rw [balancedNegHeights] at hb
    rcases hb.1 with ⟨m, hm, _hsg, hmb, _htS, _hbal⟩
    have hbm : 0 < b := by rw [← hmb]; exact hpos m hm
    exact le_trans (le_of_lt hbm) hb.2
  unfold nthBalancedNegHeight
  apply le_iInf
  intro h
  apply le_iInf
  intro hh
  exact EReal.coe_le_coe_iff.mpr (hbound h hh)

/-- Turn the EReal order-statistic bound into the nonnegativity condition on
its real representative. -/
theorem nthBalancedNegHeight_toReal_nonneg_of_posInterior
    (f : C(I, ℝ)) (w : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) (t : I)
    {k : ℕ} (hk : 0 < k)
    (hpos : ∀ x : I, x ∈ Set.Ioo (0 : I) 1 → 0 < f x)
    (hTop : nthBalancedNegHeight f w r t k ≠ ⊤)
    (hBot : nthBalancedNegHeight f w r t k ≠ ⊥) :
    0 ≤ (nthBalancedNegHeight f w r t k).toReal := by
  have hle := nthBalancedNegHeight_nonneg_of_posInterior f w r t hk hpos
  have hcoe := EReal.coe_toReal hTop hBot
  have hle' : (0 : EReal) ≤ ((nthBalancedNegHeight f w r t k).toReal : EReal) := by
    rw [hcoe]
    exact hle
  exact EReal.coe_le_coe_iff.mp hle'

/-- A regular point is necessarily an interior point of the unit interval. -/
theorem isRegularPoint_mem_Ioo {f : I → ℝ} {t : I}
    (ht : IsRegularPoint f t) : t ∈ Set.Ioo (0 : I) 1 := by
  obtain ⟨⟨t₁, _h₁, h₂, _h₃⟩, ⟨t₂, h₄, _h₅, _h₆⟩⟩ := ht 1 (by norm_num)
  constructor
  · exact lt_of_le_of_lt bot_le h₂
  · exact lt_of_lt_of_le h₄ le_top

/-- Under path positivity, strict distinctness, sampled-point regularity, and
T132's finite-height event, the selected order statistic is a valid Lamperti
height: it is nonnegative and below the path maximum at the tag. -/
theorem ae_nthBalancedNegHeight_toReal_bounds
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (r : Set.Ioo (1 / 2 : ℝ) 1) {m : ℕ} (hm : 0 < m)
    (hTop : ∀ᵐ ω ∂P, nthBalancedNegHeight (e ω) (s ω) r (U ω) m ≠ ⊤)
    (hStrict : ∀ᵐ ω ∂P,
      LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima (e ω))
    (hRegular : ∀ᵐ ω ∂P, IsRegularPoint (e ω) (U ω))
    (hPositive : ∀ᵐ ω ∂P, ∀ t : I,
      t ∈ Set.Ioo (0 : I) 1 → 0 < e ω t) :
    ∀ᵐ ω ∂P,
      0 ≤ (nthBalancedNegHeight (e ω) (s ω) r (U ω) m).toReal ∧
        (nthBalancedNegHeight (e ω) (s ω) r (U ω) m).toReal < e ω (U ω) := by
  have hBot : ∀ᵐ ω ∂P,
      nthBalancedNegHeight (e ω) (s ω) r (U ω) m ≠ ⊥ :=
    Filter.Eventually.of_forall fun ω => nthBalancedNegHeight_ne_bot_of_pos
      (e ω) (s ω) r (U ω) hm
  filter_upwards [hTop, hBot, hStrict, hRegular, hPositive]
    with ω htop hbot hstrict hreg hpos
  have hnonneg := nthBalancedNegHeight_toReal_nonneg_of_posInterior
    (e ω) (s ω) r (U ω) hm hpos htop hbot
  have hltE := nthBalancedNegHeight_lt_eval_of_isRegularPoint
    (e ω) hstrict (s ω) r hm htop hreg
  have hcoe :
      ((nthBalancedNegHeight (e ω) (s ω) r (U ω) m).toReal : EReal) =
        nthBalancedNegHeight (e ω) (s ω) r (U ω) m := EReal.coe_toReal htop hbot
  have hlt : ((nthBalancedNegHeight (e ω) (s ω) r (U ω) m).toReal : EReal) <
      (e ω (U ω) : EReal) := by
    rw [hcoe]
    exact hltE
  exact ⟨hnonneg, EReal.coe_lt_coe_iff.mp hlt⟩

/-- Transfer a product-law almost-everywhere statement through independent maps. -/
theorem ae_pair_of_indep_of_ae_product {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Ω → X) (V : Ω → Y) (hF : AEMeasurable F P) (hV : AEMeasurable V P)
    (hInd : IndepFun F V P) (A : X → Y → Prop)
    (hA : MeasurableSet {q : X × Y | A q.1 q.2})
    (hprod : ∀ᵐ x ∂(P.map F), ∀ᵐ y ∂(P.map V), A x y) :
    ∀ᵐ ω ∂P, A (F ω) (V ω) := by
  have hmap : P.map (fun ω => (F ω, V ω)) = (P.map F).prod (P.map V) :=
    (indepFun_iff_map_prod_eq_prod_map_map hF hV).1 hInd
  have hprod' : ∀ᵐ q : X × Y ∂(P.map F).prod (P.map V), A q.1 q.2 :=
    (Measure.ae_prod_iff_ae_ae hA).2 hprod
  let pair : Ω → X × Y := fun ω => (F ω, V ω)
  have hp : HasLaw pair (P.map pair) P := hasLaw_map (hF.prodMk hV)
  have hAmeas : Measurable fun q : X × Y => A q.1 q.2 := measurableSet_setOfPred.1 hA
  change ∀ᵐ ω ∂P, (fun q : X × Y => A q.1 q.2) (pair ω)
  rw [hp.ae_iff hAmeas, hp.map_eq, hmap]
  exact hprod'

/-- Independence from the coordinate-function path implies independence from
its continuous-map representation. -/
theorem indepFun_continuousMap_of_coe {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (hInd : IndepFun (fun ω => ((fun t : I => e ω t : I → ℝ), s ω)) U P) :
    IndepFun (fun ω => (e ω, s ω)) U P := by
  let pathState : Ω → (I → ℝ) × (ℕ → Sign) :=
    fun ω => ((fun t : I => e ω t), s ω)
  let X : Ω → C(I, ℝ) × (ℕ → Sign) := fun ω => (e ω, s ω)
  let mPath : MeasurableSpace ((I → ℝ) × (ℕ → Sign)) := inferInstance
  let mState : MeasurableSpace (C(I, ℝ) × (ℕ → Sign)) := inferInstance
  have heAlt : Measurable[MeasurableSpace.comap pathState mPath, inferInstance] e := by
    apply (@ContinuousMap.measurable_iff_eval I ℝ _ _ _ _ _ _ _ _ Ω
      (mPath.comap pathState) e).2
    intro t
    exact (measurable_pi_apply t).comp
      (measurable_fst.comp (comap_measurable pathState))
  have hsAlt : Measurable[MeasurableSpace.comap pathState mPath, inferInstance] s :=
    measurable_snd.comp (comap_measurable pathState)
  have hXAlt : Measurable[MeasurableSpace.comap pathState mPath, mState] X :=
    heAlt.prodMk hsAlt
  rw [IndepFun_iff] at hInd ⊢
  intro a b ha hb
  rcases ha with ⟨a', ha', haEq⟩
  have haY : MeasurableSet[MeasurableSpace.comap pathState mPath] a := by
    rw [← haEq]
    exact hXAlt ha'
  exact hInd a b haY hb

/-- An independent uniform tag avoids a pathwise null set of irregular times. -/
theorem ae_regular_uniform_tag_of_pathBad
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he : Measurable e) (hs : AEMeasurable s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => (e ω, s ω)) U P)
    (hR1 : ∀ᵐ ω ∂P, volume {t : I | ¬ IsRegularPoint (e ω) t} = 0) :
    ∀ᵐ ω ∂P, IsRegularPoint (e ω) (U ω) := by
  let X : Ω → C(I, ℝ) × (ℕ → Sign) := fun ω => (e ω, s ω)
  let T : Ω → I := U
  have hX : AEMeasurable X P := he.aemeasurable.prodMk hs
  have hT : AEMeasurable T P := hU.aemeasurable
  have hInd : IndepFun X T P := hU_ind
  have hjoint := LISPowerLaw.Setup.measurableSet_isRegularPoint_joint
  have hbad : MeasurableSet {q : C(I, ℝ) × I | ¬ IsRegularPoint q.1 q.2} := hjoint.compl
  have hvol : Measurable (fun f : C(I, ℝ) => volume {t : I | ¬ IsRegularPoint f t}) := by
    have hsec : (fun f : C(I, ℝ) => volume {t : I | ¬ IsRegularPoint f t}) =
        fun f => volume ((fun t : I => (f, t)) ⁻¹'
          {q : C(I, ℝ) × I | ¬ IsRegularPoint q.1 q.2}) := by
      funext f
      rfl
    rw [hsec]
    exact measurable_measure_prodMk_left hbad
  have hR1set : MeasurableSet {f : C(I, ℝ) |
      volume {t : I | ¬ IsRegularPoint f t} = 0} :=
    measurableSet_preimage hvol (measurableSet_singleton 0)
  have hR1state : ∀ᵐ a ∂(P.map X),
      volume {t : I | ¬ IsRegularPoint a.1 t} = 0 := by
    have hXlaw : HasLaw X (P.map X) P := hasLaw_map hX
    have hstateSet : MeasurableSet {a : C(I, ℝ) × (ℕ → Sign) |
        volume {t : I | ¬ IsRegularPoint a.1 t} = 0} :=
      hR1set.preimage measurable_fst
    rw [← hXlaw.ae_iff (measurableSet_setOfPred.1 hstateSet)]
    exact hR1
  let A : C(I, ℝ) × (ℕ → Sign) → I → Prop := fun a t => IsRegularPoint a.1 t
  have hset : MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × I | A q.1 q.2} := by
    change MeasurableSet {q : (C(I, ℝ) × (ℕ → Sign)) × I |
      IsRegularPoint q.1.1 q.2}
    have hmap : Measurable (fun q : (C(I, ℝ) × (ℕ → Sign)) × I => (q.1.1, q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    exact hjoint.preimage hmap
  have hprod : ∀ᵐ a ∂(P.map X), ∀ᵐ t ∂(P.map T), A a t := by
    filter_upwards [hR1state] with a ha
    have hreg : ∀ᵐ t : I ∂(volume : Measure I), IsRegularPoint a.1 t := by
      rw [ae_iff]
      exact ha
    simpa only [A, T, hU.map_eq] using hreg
  have hω := ae_pair_of_indep_of_ae_product X T hX hT hInd A hset hprod
  simpa [X, T, A] using hω

/-- The Brownian-excursion regularity theorem supplies the pathwise null set
needed by the independent uniform-tag transfer. -/
theorem ae_regular_uniform_tag
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : AEMeasurable s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t : I => e ω t : I → ℝ), s ω)) U P) :
    ∀ᵐ ω ∂P, IsRegularPoint (e ω) (U ω) := by
  have hR1 := LISPowerLaw.Proofs.Regularity.ae_volume_not_isRegularPoint he_meas he
  have hU_ind' := indepFun_continuousMap_of_coe e s U hU_ind
  exact ae_regular_uniform_tag_of_pathBad e s U
    (LISPowerLaw.Proofs.Regularity.measurable_continuous_sample he_meas) hs
    hU hU_ind' hR1

/-- The packet's actual excursion and independence hypotheses imply the two
height bounds needed to invoke the T119 Lamperti formula. -/
theorem ae_nthBalancedNegHeight_toReal_bounds_of_T132
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (r : Set.Ioo (1 / 2 : ℝ) 1) {m : ℕ} (hm : 0 < m)
    (h132 : GateStatements.nthBalancedNegHeight_lt_top.{u}) :
    ∀ᵐ ω ∂P,
      0 ≤ (nthBalancedNegHeight (e ω) (s ω) r (U ω) m).toReal ∧
        (nthBalancedNegHeight (e ω) (s ω) r (U ω) m).toReal < e ω (U ω) := by
  have hTop := ae_nthBalancedNegHeight_ne_top_of_T132 p hp0 hp1 P e s U
    he_meas he hs hes hU hU_ind r m h132
  have hStrict := LISPowerLaw.Proofs.Regularity.ae_localMin_strict_distinct he_meas he
  have hRegular := ae_regular_uniform_tag e s U he_meas he hs.aemeasurable hU hU_ind
  have hPositive := LISPowerLaw.Proofs.ExcursionRegularity.ae_pos_interior e he_meas he
  have hPositive' : ∀ᵐ ω ∂P, ∀ t : I,
      t ∈ Set.Ioo (0 : I) 1 → 0 < e ω t := by
    filter_upwards [hPositive] with ω hω
    intro t ht
    exact hω t ht.1 ht.2
  exact ae_nthBalancedNegHeight_toReal_bounds P e s U r hm hTop hStrict hRegular hPositive'

theorem volume_splitCell_eq_side_sum {f : C(I, ℝ)} {m : I}
    (hm : m ∈ Set.Ioo (0 : I) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : I, |(x : ℝ) - (m : ℝ)| < ε → f m ≤ f x) :
    volume (splitCell f m hm) =
      volume (splitCell f m hm ∩ Set.Iio m) + volume (splitCell f m hm ∩ Set.Ioi m) := by
  let S := splitCell f m hm
  let L := S ∩ Set.Iio m
  let R := S ∩ Set.Ioi m
  have hdecomp : S = L ∪ R ∪ (S ∩ {m}) := by
    ext x
    simp only [L, R, Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      rcases lt_trichotomy x m with hxm | hxm | hmx
      · exact Or.inl (Or.inl ⟨hx, hxm⟩)
      · exact Or.inr ⟨hx, hxm⟩
      · exact Or.inl (Or.inr ⟨hx, hmx⟩)
    · intro hx
      rcases hx with hx | hx
      · rcases hx with hx | hx
        · exact hx.1
        · exact hx.1
      · exact hx.1
  have hdisjLR : Disjoint L R := by
    rw [Set.disjoint_left]
    intro x hxL hxR
    exact (not_lt_of_ge hxL.2.le) hxR.2
  have hdisjPoint : Disjoint (L ∪ R) (S ∩ {m}) := by
    rw [Set.disjoint_left]
    intro x hx hxP
    rcases hx with hxL | hxR
    · rw [hxP.2] at hxL
      exact (lt_irrefl m) hxL.2
    · rw [hxP.2] at hxR
      exact (lt_irrefl m) hxR.2
  have hmeasS : MeasurableSet S := by
    dsimp [S]
    exact isOpen_interior.measurableSet
  have hmeasR : MeasurableSet R := hmeasS.inter measurableSet_Ioi
  have hmeasPoint : MeasurableSet (S ∩ {m}) := hmeasS.inter (measurableSet_singleton m)
  have hsubset : S ∩ ({m} : Set I) ⊆ ({m} : Set I) := fun _ hx => hx.2
  have hzero : volume (S ∩ {m}) = 0 :=
    measure_mono_null hsubset (measure_singleton (μ := (volume : Measure I)) m)
  calc
    volume S = volume ((L ∪ R) ∪ (S ∩ {m})) := by rw [← hdecomp]
    _ = volume (L ∪ R) + volume (S ∩ {m}) := measure_union hdisjPoint hmeasPoint
    _ = volume L + volume R := by rw [measure_union hdisjLR hmeasR, hzero]; simp

theorem balanced_ratio_implies_log_band {r F L : ℝ}
    (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) (hF : 0 < F) (hL : 0 < L)
    (hbal : max F (L - F) ≤ r * L) :
    -Real.log r ≤ Real.log L - Real.log F ∧
      Real.log L - Real.log F ≤ -Real.log (1 - r) := by
  have hrpos : 0 < r := lt_trans (by norm_num : 0 < (1 / 2 : ℝ)) hr.1
  have hsubpos : 0 < 1 - r := by linarith [hr.2]
  have hFle : F ≤ r * L := le_trans (le_max_left _ _) hbal
  have hFge : (1 - r) * L ≤ F := by
    have hother : L - F ≤ r * L := le_trans (le_max_right _ _) hbal
    linarith
  have hratioLo : 1 / r ≤ L / F := by
    apply (div_le_div_iff₀ hrpos hF).2
    nlinarith
  have hlogLo := Real.log_le_log (one_div_pos.mpr hrpos) hratioLo
  have hlogLo' : -Real.log r ≤ Real.log L - Real.log F := by
    calc
      -Real.log r = Real.log (1 / r) := by simp [one_div]
      _ ≤ Real.log (L / F) := hlogLo
      _ = Real.log L - Real.log F := Real.log_div hL.ne' hF.ne'
  have hratioHi : L / F ≤ 1 / (1 - r) := by
    apply (div_le_div_iff₀ hF hsubpos).2
    nlinarith
  have hlogHi := Real.log_le_log (div_pos hL hF) hratioHi
  have hlogHi' : Real.log L - Real.log F ≤ -Real.log (1 - r) := by
    calc
      Real.log L - Real.log F = Real.log (L / F) := (Real.log_div hL.ne' hF.ne').symm
      _ ≤ Real.log (1 / (1 - r)) := hlogHi
      _ = -Real.log (1 - r) := by simp [one_div]
  exact ⟨hlogLo', hlogHi'⟩

/-- The balanced-height condition at a regular tag is exactly a negative jump
whose tagged-fragment length ratio lies in the prescribed band. -/
theorem jump_of_mem_balancedNegHeights
    (f : C(I, ℝ)) (w : ℕ → Sign)
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (r : Set.Ioo (1 / 2 : ℝ) 1) {t : I} (ht : IsRegularPoint f t) {b : ℝ}
    (hb : b ∈ balancedNegHeights f w r t) :
    b ∈ branchingHeights f w Sign.minus ∧
      0 < taggedFragmentLength f t b ∧
      taggedFragmentLength f t b < taggedFragmentLengthLeft f t b ∧
      -Real.log (r : ℝ) ≤
        Real.log (taggedFragmentLengthLeft f t b) - Real.log (taggedFragmentLength f t b) ∧
      Real.log (taggedFragmentLengthLeft f t b) - Real.log (taggedFragmentLength f t b) ≤
        -Real.log (1 - (r : ℝ)) := by
  rw [balancedNegHeights] at hb
  rcases hb with ⟨m, hm, hsg, hmb, htS, hbal⟩
  let hmS := minSign_splitCellWitness f w m Sign.minus hm hsg
  have htne : t ≠ m := by
    intro hEq
    subst t
    obtain ⟨ε, hε, hmin⟩ := hmS.2
    obtain ⟨t₁, hleft, hlt, hlow⟩ := (ht ε hε).1
    have habs : |(t₁ : ℝ) - (m : ℝ)| < ε := by
      rw [abs_lt]
      constructor
      · linarith
      · have hltR : (t₁ : ℝ) < (m : ℝ) := by exact_mod_cast hlt
        linarith
    exact (not_lt_of_ge (hmin t₁ habs)) hlow
  have hstrict := LISPowerLaw.Proofs.FragmentCells.splitCell_value_strict hmS hf htS htne
  have htInterior : t ∈ Set.Ioo (0 : I) 1 := by
    have htCore : t ∈ ⋂ l ∈ Set.Iio (f m), taggedCell f m l := interior_subset htS
    let l : ℝ := f m - 1
    have hl : l ∈ Set.Iio (f m) := by
      change l < f m
      dsimp [l]
      linarith
    have htag : t ∈ taggedCell f m l := Set.mem_iInter₂.1 htCore l hl
    exact (connectedComponentIn_subset _ _ htag).1
  have htFrag : t ∈ excursionFragment f (f m) := ⟨htInterior, hstrict⟩
  have hbranch : b ∈ branchingHeights f w Sign.minus := by
    change ∃ m : I, m ∈ Set.Ioo (0 : I) 1 ∧ MinSign f w m Sign.minus ∧ f m = b
    exact ⟨m, hm, hsg, hmb⟩
  have hFpos : 0 < taggedFragmentLength f t (f m) := by
    rw [show taggedFragmentLength f t (f m) =
      (volume (taggedCell f t (f m))).toReal by rfl]
    exact ENNReal.toReal_pos
      (ne_of_gt (LISPowerLaw.Proofs.FragmentCells.volume_taggedCell_pos htFrag))
      (measure_ne_top _ _)
  have hL : taggedFragmentLengthLeft f t (f m) = (volume (splitCell f m hmS)).toReal :=
    LISPowerLaw.Proofs.FragmentCells.taggedFragmentLengthLeft_of_mem_splitCell hmS htS
  have hLpos : 0 < taggedFragmentLengthLeft f t (f m) :=
    lt_of_lt_of_le hFpos (LISPowerLaw.Proofs.FragmentCells.taggedFragmentLength_le_left f t (f m))
  have hsum : volume (splitCell f m hmS) =
      volume (splitCell f m hmS ∩ Set.Iio m) + volume (splitCell f m hmS ∩ Set.Ioi m) :=
    volume_splitCell_eq_side_sum hmS
  have hrealSum : (volume (splitCell f m hmS)).toReal =
      (volume (splitCell f m hmS ∩ Set.Iio m)).toReal +
        (volume (splitCell f m hmS ∩ Set.Ioi m)).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hsum]
  have hbalSide : max (volume (splitCell f m hmS ∩ Set.Iio m)).toReal
      (volume (splitCell f m hmS ∩ Set.Ioi m)).toReal ≤
      (r : ℝ) * ((volume (splitCell f m hmS ∩ Set.Iio m)).toReal +
        (volume (splitCell f m hmS ∩ Set.Ioi m)).toReal) := by
    simpa [hmS] using hbal
  have hratio : max (taggedFragmentLength f t (f m))
      (taggedFragmentLengthLeft f t (f m) - taggedFragmentLength f t (f m)) ≤
        (r : ℝ) * taggedFragmentLengthLeft f t (f m) := by
    rcases lt_or_gt_of_ne htne with htm | hmt
    · have hF : taggedFragmentLength f t (f m) =
          (volume (splitCell f m hmS ∩ Set.Iio m)).toReal := by
        unfold taggedFragmentLength
        rw [LISPowerLaw.Proofs.FragmentCells.taggedCell_eq_splitCell_inter_Iio hmS hf htS htm]
      rw [hF, hL, hrealSum]
      have hrest :
          (volume (splitCell f m hmS ∩ Set.Iio m)).toReal +
            (volume (splitCell f m hmS ∩ Set.Ioi m)).toReal -
              (volume (splitCell f m hmS ∩ Set.Iio m)).toReal =
            (volume (splitCell f m hmS ∩ Set.Ioi m)).toReal := by ring
      rw [hrest]
      exact hbalSide
    · have hF : taggedFragmentLength f t (f m) =
          (volume (splitCell f m hmS ∩ Set.Ioi m)).toReal := by
        unfold taggedFragmentLength
        rw [LISPowerLaw.Proofs.FragmentCells.taggedCell_eq_splitCell_inter_Ioi hmS hf htS hmt]
      rw [hF, hL, hrealSum]
      have hrest :
          (volume (splitCell f m hmS ∩ Set.Iio m)).toReal +
            (volume (splitCell f m hmS ∩ Set.Ioi m)).toReal -
              (volume (splitCell f m hmS ∩ Set.Ioi m)).toReal =
            (volume (splitCell f m hmS ∩ Set.Iio m)).toReal := by ring
      rw [hrest, max_comm]
      exact hbalSide
  have hlog := balanced_ratio_implies_log_band r.2 hFpos hLpos hratio
  have hFlt : taggedFragmentLength f t (f m) < taggedFragmentLengthLeft f t (f m) := by
    have hFle : taggedFragmentLength f t (f m) ≤
        (r : ℝ) * taggedFragmentLengthLeft f t (f m) :=
      le_trans (le_max_left _ _) hratio
    nlinarith [r.2.2, hLpos]
  exact ⟨hbranch, by simpa [hmb] using hFpos,
    by simpa [hmb] using hFlt,
    by simpa [hmb] using hlog.1,
    by simpa [hmb] using hlog.2⟩

/-- At regular tags, balanced-height membership is equivalent to being a
negative branch jump in the prescribed length-ratio band. -/
theorem mem_balancedNegHeights_iff_jump_band
    (f : C(I, ℝ)) (w : ℕ → Sign)
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima f)
    (r : Set.Ioo (1 / 2 : ℝ) 1) {t : I} (ht : IsRegularPoint f t) {b : ℝ} :
    b ∈ balancedNegHeights f w r t ↔
      b ∈ branchingHeights f w Sign.minus ∧
        0 < taggedFragmentLength f t b ∧
        taggedFragmentLength f t b < taggedFragmentLengthLeft f t b ∧
        -Real.log (r : ℝ) ≤
          Real.log (taggedFragmentLengthLeft f t b) - Real.log (taggedFragmentLength f t b) ∧
        Real.log (taggedFragmentLengthLeft f t b) - Real.log (taggedFragmentLength f t b) ≤
          -Real.log (1 - (r : ℝ)) := by
  constructor
  · exact jump_of_mem_balancedNegHeights f w hf r ht
  · rintro ⟨hb, hpos, hjump, hlo, hhi⟩
    exact taggedFragmentLength_jump_mem_balancedNegHeights f w hf r t
      hb hpos hjump hlo hhi

/-- Fewer than `k` balanced heights can lie strictly below their `k`th
order-statistic threshold. -/
theorem encard_balancedNegHeights_below_nth_lt
    (f : C(I, ℝ)) (w : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) (t : I)
    {k : ℕ} (hk : 0 < k) :
    ({b : ℝ | b ∈ balancedNegHeights f w r t ∧
      (b : EReal) < nthBalancedNegHeight f w r t k}).encard < (k : ℕ∞) := by
  let B : Set ℝ := {b | b ∈ balancedNegHeights f w r t ∧
    (b : EReal) < nthBalancedNegHeight f w r t k}
  by_contra hnot
  have hkB : (k : ℕ∞) ≤ B.encard := le_of_not_gt hnot
  obtain ⟨T, hTB, hTcard⟩ := Set.exists_subset_encard_eq hkB
  have hTcardNat : T.encard = (k : ℕ∞) := hTcard
  have hTfinite : T.Finite := Set.finite_of_encard_eq_coe (by exact_mod_cast hTcardNat)
  have hTpos : 1 ≤ T.encard := by rw [hTcardNat]; exact_mod_cast hk
  have hTne : T.Nonempty := Set.one_le_encard_iff_nonempty.mp hTpos
  let F := hTfinite.toFinset
  have hFne : F.Nonempty := by simpa [F] using hTne
  let c := F.max' hFne
  have hcT : c ∈ T := by
    have hcF : c ∈ F := Finset.max'_mem F hFne
    simpa [F, c] using hcF
  have hcB : c ∈ B := hTB hcT
  have hcLt : (c : EReal) < nthBalancedNegHeight f w r t k := hcB.2
  have hkc : (k : ℕ∞) ≤
      (balancedNegHeights f w r t ∩ Set.Iic c).encard := by
    calc
      (k : ℕ∞) = T.encard := hTcardNat.symm
      _ ≤ (balancedNegHeights f w r t ∩ Set.Iic c).encard := Set.encard_mono (by
        intro b hb
        have hbT : b ∈ T := hb
        have hbB : b ∈ B := hTB hbT
        have hbF : b ∈ F := hTfinite.mem_toFinset.mpr hbT
        have hbc : b ≤ c := Finset.le_max' F b hbF
        exact ⟨hbB.1, hbc⟩)
  have hle : nthBalancedNegHeight f w r t k ≤ (c : EReal) := by
    unfold nthBalancedNegHeight
    exact iInf_le_of_le c (iInf_le_of_le hkc le_rfl)
  exact (not_lt_of_ge hle) hcLt

theorem taggedMarkedJumpWindowSource_height_mem_balanced
    (e : C(I, ℝ)) (s : ℕ → Sign)
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima e)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (t : I)
    (u : ℝ≥0) (x : {x : ℝ × Sign // 0 < x.1 ∧
      x.1 ∈ branchingHeights e s x.2 ∧
      0 < taggedFragmentLength e t x.1 ∧
      taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1})
    (hx : x ∈ taggedMarkedJumpWindowSource e s t r u) :
    x.1.1 ∈ balancedNegHeights e s r t := by
  obtain ⟨hsign, hlo, hhi⟩ := taggedMarkedJumpWindowSource_data e s t r u x hx
  have hbranch : x.1.1 ∈ branchingHeights e s Sign.minus := by
    simpa [hsign] using x.2.2.1
  exact taggedFragmentLength_jump_mem_balancedNegHeights e s hf r t
    hbranch x.2.2.2.1 x.2.2.2.2 hlo hhi

/-- The closed order-statistic sublevel contains at most its rank many
balanced heights. -/
theorem encard_balancedNegHeights_le_nth
    (f : C(I, ℝ)) (w : ℕ → Sign) (r : Set.Ioo (1 / 2 : ℝ) 1) (t : I)
    {k : ℕ} (hk : 0 < k) :
    {b : ℝ | b ∈ balancedNegHeights f w r t ∧
      (b : EReal) ≤ nthBalancedNegHeight f w r t k}.encard ≤ (k : ℕ∞) := by
  let B : Set ℝ := {b | b ∈ balancedNegHeights f w r t ∧
    (b : EReal) ≤ nthBalancedNegHeight f w r t k}
  by_contra hnot
  have hlarge : (k + 1 : ℕ∞) ≤ B.encard := by
    exact ENat.natCast_add_one_le_iff.mpr (lt_of_not_ge hnot)
  obtain ⟨T, hTB, hTcard⟩ := Set.exists_subset_encard_eq hlarge
  have hTcardNat : T.encard = (k + 1 : ℕ∞) := hTcard
  have hTfinite : T.Finite := Set.finite_of_encard_eq_coe (by exact_mod_cast hTcardNat)
  have hTpos : 1 ≤ T.encard := by rw [hTcardNat]; exact_mod_cast (Nat.succ_pos k)
  have hTne : T.Nonempty := Set.one_le_encard_iff_nonempty.mp hTpos
  let F := hTfinite.toFinset
  have hFne : F.Nonempty := by simpa [F] using hTne
  let c := F.max' hFne
  have hcT : c ∈ T := by
    have hcF : c ∈ F := Finset.max'_mem F hFne
    simpa [F, c] using hcF
  have hcB : c ∈ B := hTB hcT
  have hcLe : (c : EReal) ≤ nthBalancedNegHeight f w r t k := hcB.2
  have hFcard : F.card = k + 1 := by
    have h := hTfinite.encard_eq_coe_toFinset_card
    rw [hTcardNat] at h
    exact_mod_cast h.symm
  let E : Set ℝ := (F.erase c : Finset ℝ)
  have hEcard : E.encard = (k : ℕ∞) := by
    change ((F.erase c : Finset ℝ) : Set ℝ).encard = (k : ℕ∞)
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_erase_of_mem
      (Finset.max'_mem F hFne), hFcard]
    simp
  have hEsubset : E ⊆ balancedNegHeights f w r t ∩ Set.Iic c := by
    intro b hb
    change b ∈ F.erase c at hb
    have hbF : b ∈ F := (Finset.mem_erase.mp hb).2
    have hbT : b ∈ T := hTfinite.mem_toFinset.mp hbF
    have hbB : b ∈ B := hTB hbT
    exact ⟨hbB.1, Finset.le_max' F b hbF⟩
  have hkle : (k : ℕ∞) ≤
      (balancedNegHeights f w r t ∩ Set.Iic c).encard := by
    rw [← hEcard]
    exact Set.encard_mono hEsubset
  have hcle : nthBalancedNegHeight f w r t k ≤ (c : EReal) := by
    unfold nthBalancedNegHeight
    exact iInf_le_of_le c (iInf_le_of_le hkle le_rfl)
  have hcEq : (c : EReal) = nthBalancedNegHeight f w r t k := le_antisymm hcLe hcle
  have hstrict : E ⊆
      {b : ℝ | b ∈ balancedNegHeights f w r t ∧
        (b : EReal) < nthBalancedNegHeight f w r t k} := by
    intro b hb
    change b ∈ F.erase c at hb
    have hbF : b ∈ F := (Finset.mem_erase.mp hb).2
    have hbT : b ∈ T := hTfinite.mem_toFinset.mp hbF
    have hbB : b ∈ B := hTB hbT
    refine ⟨hbB.1, ?_⟩
    have hbc : b < c := by
      simpa [c] using
        (Finset.lt_max'_of_mem_erase_max' (s := F) (H := hFne) hb)
    exact (EReal.coe_lt_coe_iff.mpr hbc).trans_le (le_of_eq hcEq)
  have hkle' : (k : ℕ∞) ≤
      {b : ℝ | b ∈ balancedNegHeights f w r t ∧
        (b : EReal) < nthBalancedNegHeight f w r t k}.encard := by
    rw [← hEcard]
    exact Set.encard_mono hstrict
  have hlt := encard_balancedNegHeights_below_nth_lt f w r t hk
  exact (not_lt_of_ge hkle') hlt

/-- The marked-jump source window contains at most `k` points if its branch
heights lie below the `k`th balanced-height threshold. -/
theorem taggedMarkedJumpWindowSource_encard_le_nth
    (e : C(I, ℝ)) (s : ℕ → Sign) (t : I) (r : Set.Ioo (1 / 2 : ℝ) 1)
    (u : ℝ≥0) {k : ℕ} (hk : 0 < k)
    (hBalanced : ∀ x ∈ taggedMarkedJumpWindowSource e s t r u,
      x.1.1 ∈ balancedNegHeights e s r t)
    (hHeight : ∀ x ∈ taggedMarkedJumpWindowSource e s t r u,
      (x.1.1 : EReal) ≤ nthBalancedNegHeight e s r t k) :
    (taggedMarkedJumpWindowSource e s t r u).encard ≤ (k : ℕ∞) := by
  have htransfer : (taggedMarkedJumpWindowSource e s t r u).encard ≤
      {b : ℝ | b ∈ balancedNegHeights e s r t ∧
        (b : EReal) ≤ nthBalancedNegHeight e s r t k}.encard := by
    apply Set.encard_le_encard_of_injOn
      (f := fun x : {x : ℝ × Sign // 0 < x.1 ∧
        x.1 ∈ branchingHeights e s x.2 ∧
        0 < taggedFragmentLength e t x.1 ∧
        taggedFragmentLength e t x.1 < taggedFragmentLengthLeft e t x.1} => x.1.1)
    · intro x hx
      exact ⟨hBalanced x hx, hHeight x hx⟩
    · rw [taggedMarkedJumpWindowSource]
      exact taggedMarkedJumpMeasure_window_height_injOn e s t r u
  exact le_trans htransfer (encard_balancedNegHeights_le_nth e s r t hk)
