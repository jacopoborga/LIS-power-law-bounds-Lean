module

public import LISPowerLaw.Proofs.BalancedPoisson.T134Geometry

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedPoisson

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

universe u

/-- The T119 subordinator mirror supplies monotone, right-continuous Lamperti
paths on one probability-one set. -/
theorem ae_taggedLampertiXi_path_regular_of_T119
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω t => e ω t) U P)
    (h119 : GateStatements.prop2_3_law_tagged.{u}) :
    ∀ᵐ ω ∂P,
      (taggedLampertiXi (e ω) (U ω) 0).toReal = 0 ∧
        Monotone (fun u : ℝ≥0 => (taggedLampertiXi (e ω) (U ω) u).toReal) ∧
        ∀ t : ℝ≥0,
          ContinuousWithinAt
            (fun u : ℝ≥0 => (taggedLampertiXi (e ω) (U ω) u).toReal)
            (Set.Ici t) t := by
  have hsub := (h119 P e U he_meas he hU hU_ind).2.1
  filter_upwards [hsub.2.1] with ω hω
  exact hω
/-- If the T119 inverse-time Lamperti formula holds at a balanced-height
cutoff, then every marked jump before that operational cutoff has height at
most the selected balanced height. Regularity turns this into the rank bound. -/
theorem taggedMarkedJumpWindowSource_encard_le_nth_of_lamperti_cutoff
    (e : C(I, ℝ)) (s : ℕ → Sign)
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima e)
    (t : I) (ht : t ∈ Set.Ioo (0 : I) 1)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (u : ℝ≥0) {k : ℕ} (hk : 0 < k)
    {c : ℝ}
    (hthreshold : (c : EReal) = nthBalancedNegHeight e s r t k)
    (rho : ℝ≥0∞) (hrho : rho ≠ ⊤) (hcut : (u : ℝ≥0∞) ≤ rho)
    (hxiMono : Monotone fun v : ℝ≥0 => (taggedLampertiXi e t v).toReal)
    (hLamperti : taggedFragmentLength e t c =
      Real.exp (-(taggedLampertiXi e t rho.toNNReal).toReal)) :
    (taggedMarkedJumpWindowSource e s t r u).encard ≤ (k : ℕ∞) := by
  have hBalanced : ∀ x ∈ taggedMarkedJumpWindowSource e s t r u,
      x.1.1 ∈ balancedNegHeights e s r t := by
    intro x hx
    exact taggedMarkedJumpWindowSource_height_mem_balanced e s hf r t u x hx
  have hHeight : ∀ x ∈ taggedMarkedJumpWindowSource e s t r u,
      (x.1.1 : EReal) ≤ nthBalancedNegHeight e s r t k := by
    intro x hx
    have hle := taggedMarkedJumpWindowSource_height_le_of_lamperti_cutoff
      e s t ht r u x hx rho hrho hcut hxiMono hLamperti
    exact le_trans (EReal.coe_le_coe_iff.mpr hle) (le_of_eq hthreshold)
  exact taggedMarkedJumpWindowSource_encard_le_nth e s t r u hk hBalanced hHeight

/-- On a Lamperti small-cell event, the first-passage cutoff lies before the
inverse time, so the count of marked jumps through first passage is at most
the selected balanced-height rank. -/
theorem taggedMarkedJumpWindowSource_encard_le_nth_of_exp_at_inverse_time
    (e : C(I, ℝ)) (s : ℕ → Sign)
    (hf : LISPowerLaw.Proofs.Regularity.HasStrictDistinctInteriorLocalMinima e)
    (t : I) (ht : t ∈ Set.Ioo (0 : I) 1)
    (r : Set.Ioo (1 / 2 : ℝ) 1) {k : ℕ} (hk : 0 < k)
    {c : ℝ} (hthreshold : (c : EReal) = nthBalancedNegHeight e s r t k)
    (rho : ℝ≥0∞) (hrho : rho ≠ ⊤)
    (hxiMono : Monotone fun v : ℝ≥0 => (taggedLampertiXi e t v).toReal)
    (hxiZero : (taggedLampertiXi e t 0).toReal = 0)
    (hLamperti : taggedFragmentLength e t c =
      Real.exp (-(taggedLampertiXi e t rho.toNNReal).toReal))
    (ε : ℝ) (hε1 : ε < 1)
    (hsmall : taggedFragmentLength e t c < ε) :
    (taggedMarkedJumpWindowSource e s t r
      (firstPassageTime (fun u => (taggedLampertiXi e t u).toReal)
        (Real.log (1 / ε))).toNNReal).encard ≤ (k : ℕ∞) := by
  have hsmallXi : Real.exp (-(taggedLampertiXi e t rho.toNNReal).toReal) < ε := by
    rwa [← hLamperti]
  have hpass : firstPassageTime (fun u => (taggedLampertiXi e t u).toReal)
      (Real.log (1 / ε)) ≤ (rho.toNNReal : ℝ≥0∞) :=
    firstPassageTime_le_of_exp_neg_lt_of_zero
      (fun u => (taggedLampertiXi e t u).toReal) ε rho.toNNReal hxiZero hε1 hsmallXi
  have hpass' : firstPassageTime (fun u => (taggedLampertiXi e t u).toReal)
      (Real.log (1 / ε)) ≤ rho := by
    simpa only [ENNReal.coe_toNNReal hrho] using hpass
  have hcutNN : (firstPassageTime (fun u => (taggedLampertiXi e t u).toReal)
      (Real.log (1 / ε))).toNNReal ≤ rho.toNNReal :=
    ENNReal.toNNReal_mono hrho hpass'
  have hcut : ((firstPassageTime (fun u => (taggedLampertiXi e t u).toReal)
      (Real.log (1 / ε))).toNNReal : ℝ≥0∞) ≤ rho := by
    rw [← ENNReal.coe_toNNReal hrho]
    exact_mod_cast hcutNN
  exact taggedMarkedJumpWindowSource_encard_le_nth_of_lamperti_cutoff
    e s hf t ht r _ hk hthreshold rho hrho hcut hxiMono hLamperti

/-- Almost surely, a small balanced cell forces the first-passage marked-jump
window to contain at most its balanced-height rank. This is the geometric and
T119 part of the T134 reduction to a stopped-count estimate. -/
theorem ae_balancedCell_small_imp_firstPassage_count_le_of_T119_T132
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) U P)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (m : ℕ) (hm : 0 < m)
    (ε : ℝ) (hε1 : ε < 1)
    (h119 : GateStatements.prop2_3_law_tagged.{u})
    (h132 : GateStatements.nthBalancedNegHeight_lt_top.{u}) :
    ∀ᵐ ω ∂P,
      (volume (balancedCell (e ω) (s ω) r (U ω) m)).toReal < ε →
      firstPassageTime
          (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
          (Real.log (1 / ε)) ≠ ⊤ ∧
      (taggedMarkedJumpWindowSource (e ω) (s ω) (U ω) r
        (firstPassageTime
          (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
          (Real.log (1 / ε))).toNNReal).encard ≤ (m : ℕ∞) := by
  have hTop := ae_nthBalancedNegHeight_ne_top_of_T132 p hp0 hp1 P e s U
    he_meas he hs hes hU hU_ind r m h132
  have hStrict := LISPowerLaw.Proofs.Regularity.ae_localMin_strict_distinct
    he_meas he
  have hRegular := ae_regular_uniform_tag e s U he_meas he hs.aemeasurable hU hU_ind
  have hHeight := ae_nthBalancedNegHeight_toReal_bounds_of_T132 p hp0 hp1
    P e s U he_meas he hs hes hU hU_ind r hm h132
  have hPath := ae_taggedLampertiXi_path_regular_of_T119 P e U
    he_meas he hU (hU_ind.comp measurable_fst measurable_id) h119
  have hFormula := ae_taggedFragmentLength_lampertiTimeChange_of_T119
    P e U he_meas he hU (hU_ind.comp measurable_fst measurable_id) h119
  have hBot : ∀ᵐ ω ∂P,
      nthBalancedNegHeight (e ω) (s ω) r (U ω) m ≠ ⊥ :=
    Filter.Eventually.of_forall fun ω => nthBalancedNegHeight_ne_bot_of_pos
      (e ω) (s ω) r (U ω) hm
  filter_upwards [hTop, hStrict, hRegular, hHeight, hPath, hFormula, hBot]
    with ω htop hstrict hreg hheight hpath hformula hbot
  intro hsmall
  let c := (nthBalancedNegHeight (e ω) (s ω) r (U ω) m).toReal
  have hc : 0 ≤ c := hheight.1
  have hcmax : c < e ω (U ω) := hheight.2
  have hthreshold : (c : EReal) = nthBalancedNegHeight (e ω) (s ω) r (U ω) m :=
    EReal.coe_toReal htop hbot
  have ht : U ω ∈ Set.Ioo (0 : I) 1 := isRegularPoint_mem_Ioo hreg
  have hvol := balancedCell_volume_eq_taggedFragmentLength (e ω) (s ω) r (U ω) m
    htop hbot
  have hsmallF : taggedFragmentLength (e ω) (U ω) c < ε := by
    simpa [c, hvol] using hsmall
  have hformula' := hformula c hc hcmax
  have hrho :
      lampertiTimeChange
        (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal) ⟨c, hc⟩ ≠ ⊤ :=
    hformula'.1
  have hLamperti : taggedFragmentLength (e ω) (U ω) c =
      Real.exp (-(taggedLampertiXi (e ω) (U ω)
        (lampertiTimeChange
          (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
          ⟨c, hc⟩).toNNReal).toReal) := hformula'.2
  have hsmallXi : Real.exp (-(taggedLampertiXi (e ω) (U ω)
      (lampertiTimeChange
        (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
        ⟨c, hc⟩).toNNReal).toReal) < ε := by
    rwa [← hLamperti]
  have hpass := firstPassageTime_le_of_exp_neg_lt_of_zero
    (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal) ε
    (lampertiTimeChange
      (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal) ⟨c, hc⟩).toNNReal
    hpath.1 hε1 hsmallXi
  have hpass' : firstPassageTime
      (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal)
      (Real.log (1 / ε)) ≤ lampertiTimeChange
        (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal) ⟨c, hc⟩ := by
    simpa only [ENNReal.coe_toNNReal hrho] using hpass
  refine ⟨ne_top_of_le_ne_top hrho hpass', ?_⟩
  exact taggedMarkedJumpWindowSource_encard_le_nth_of_exp_at_inverse_time
    (e ω) (s ω) hstrict (U ω) ht r hm hthreshold
    (lampertiTimeChange
      (fun u => (taggedLampertiXi (e ω) (U ω) u).toReal) ⟨c, hc⟩)
    hrho hpath.2.1 hpath.1 hLamperti ε hε1 hsmallF

end LISPowerLaw.Proofs.BalancedPoisson

end
