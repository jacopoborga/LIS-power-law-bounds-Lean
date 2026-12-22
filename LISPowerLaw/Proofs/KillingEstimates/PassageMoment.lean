module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Proofs.GateStatements.INT
public import LISPowerLaw.Proofs.GateStatements.W2
public import LISPowerLaw.Proofs.KillingEstimates.SelectedMeasureIntegral

/-! The selected Lamperti subordinator inherits the passage moment bounds of T127. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.KillingEstimates

universe u
theorem weighted_cut_integral_independent_exponential_ennreal
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X W T : Ω → ℝ≥0∞) (rate : ℝ)
    (hX : AEMeasurable X P) (hW : AEMeasurable W P) (hT : AEMeasurable T P)
    (hXfinite : ∀ᵐ ω ∂P, X ω ≠ ⊤)
    (hInd : IndepFun (fun ω => (X ω, W ω)) T P)
    (hTail : ∀ t : ℝ≥0,
      P {ω | (t : ℝ≥0∞) < T ω} = ENNReal.ofReal (Real.exp (-rate * (t : ℝ)))) :
    ∫⁻ ω, (if X ω < T ω then W ω else 0) ∂P =
      ∫⁻ ω, W ω * ENNReal.ofReal (Real.exp (-rate * (X ω).toReal)) ∂P := by
  let A : Ω → ℝ≥0∞ × ℝ≥0∞ := fun ω => (X ω, W ω)
  let μA : Measure (ℝ≥0∞ × ℝ≥0∞) := P.map A
  let μT : Measure ℝ≥0∞ := P.map T
  let g : (ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ → ℝ≥0∞ := fun z =>
    if z.1.1 < z.2 then z.1.2 else 0
  have hA : AEMeasurable A P := hX.prodMk hW
  have hPair : AEMeasurable (fun ω => (A ω, T ω)) P := hA.prodMk hT
  have hg : Measurable g := by
    apply Measurable.ite
    · exact measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd
    · exact measurable_snd.comp measurable_fst
    · exact measurable_const
  have htailNN (t : ℝ≥0) : μT (Set.Ioi (t : ℝ≥0∞)) =
      ENNReal.ofReal (Real.exp (-rate * (t : ℝ))) := by
    change (P.map T) (Set.Ioi (t : ℝ≥0∞)) = _
    rw [Measure.map_apply_of_aemeasurable hT measurableSet_Ioi]
    change P {ω | T ω ∈ Set.Ioi (t : ℝ≥0∞)} = _
    simpa only [Set.mem_Ioi] using hTail t
  have htailX (x : ℝ≥0∞) (hx : x ≠ ⊤) :
      μT (Set.Ioi x) = ENNReal.ofReal (Real.exp (-rate * x.toReal)) := by
    have hcoe : ((x.toNNReal : ℝ≥0) : ℝ≥0∞) = x := ENNReal.coe_toNNReal hx
    rw [← hcoe]
    simpa using htailNN x.toNNReal
  have hfiniteMap : ∀ᵐ a ∂μA, a.1 ≠ ⊤ := by
    have hmeas : MeasurableSet {a : ℝ≥0∞ × ℝ≥0∞ | a.1 ≠ ⊤} :=
      (measurableSet_singleton ⊤).compl.preimage measurable_fst
    apply (ae_map_iff hA hmeas).2
    filter_upwards [hXfinite] with ω hω
    exact hω
  have hinner (a : ℝ≥0∞ × ℝ≥0∞) (ha : a.1 ≠ ⊤) :
      ∫⁻ t, g (a, t) ∂μT = a.2 * ENNReal.ofReal (Real.exp (-rate * a.1.toReal)) := by
    have hfun : (fun t : ℝ≥0∞ => g (a, t)) =
        (Set.Ioi a.1).indicator (fun _ => a.2) := by
      funext t
      by_cases h : a.1 < t <;> simp [g, h, Set.indicator]
    rw [hfun, lintegral_indicator_const measurableSet_Ioi]
    rw [htailX a.1 ha]
  calc
    _ = ∫⁻ z, g z ∂P.map (fun ω => (A ω, T ω)) := by
      rw [lintegral_map' hg.aemeasurable hPair]
    _ = ∫⁻ z, g z ∂μA.prod μT := by
      congr 1
      exact hInd.map_prod_eq_prod_map_map hA hT
    _ = ∫⁻ a, a.2 * ENNReal.ofReal (Real.exp (-rate * a.1.toReal)) ∂μA := by
      rw [lintegral_prod g hg.aemeasurable]
      apply lintegral_congr_ae
      filter_upwards [hfiniteMap] with a ha
      exact hinner a ha
    _ = ∫⁻ ω, W ω * ENNReal.ofReal (Real.exp (-rate * (X ω).toReal)) ∂P := by
      have hRMeas : Measurable (fun a : ℝ≥0∞ × ℝ≥0∞ =>
          a.2 * ENNReal.ofReal (Real.exp (-rate * a.1.toReal))) := by
        fun_prop
      rw [lintegral_map' hRMeas.aemeasurable hA]

theorem tagged_hitting_fragment_power_eq_clock
    (e : C(I, ℝ)) (t : I) (ε : Set.Ioi (0 : ℝ)) (ζ : ℝ)
    (hHit0 : 0 ≤ taggedHittingTime e t ε)
    (hHitEnd : taggedHittingTime e t ε < e t)
    (hFragment : ∀ h (hh0 : 0 ≤ h), h < e t →
      taggedFragmentLength e t h = Real.exp (-(taggedLampertiXi e t
        (lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal) ⟨h, hh0⟩).toNNReal).toReal)) :
    taggedFragmentLength e t (taggedHittingTime e t ε) ^ ζ =
      Real.exp (-ζ * (taggedLampertiXi e t
        (lampertiTimeChange (fun u => (taggedLampertiXi e t u).toReal)
          ⟨taggedHittingTime e t ε, hHit0⟩).toNNReal).toReal) := by
  have hval := hFragment (taggedHittingTime e t ε) hHit0 hHitEnd
  rw [hval]
  exact exp_neg_rpow_eq_exp_neg_mul _ ζ

/-- Rewrite the exponential rate at the passage level `-log ε` as a power of `ε`. -/
theorem passage_exponential_eq_threshold_rpow
    (ε : ℝ) (hε : 0 < ε) (rate : ℝ) :
    Real.exp (-rate * (-Real.log ε)) = ε ^ rate := by
  rw [Real.rpow_def_of_pos hε]
  congr 1
  ring
theorem selected_passage_moment_bounds_of_gates
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t)
    (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU : HasLaw U (volume : Measure I) P)
    (hUind : IndepFun U (fun ω => ((fun t => e ω t), s ω)) P)
    (h121 : GateStatements.taggedXi_selected_killing.{u})
    (h127 : GateStatements.lem2_5_asymptotics_subordinator.{u}) :
    let eta : ℝ≥0 → Ω → ℝ := fun u ω =>
      (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
        {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal
    let lam : ℝ := 2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)
    let lamStar : ℝ := lambdaLower ⟨p, hp0, hp1⟩
    (∀ b : ℝ, 0 ≤ b → ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 < x →
      c * Real.exp (-(lamStar + b) * x) ≤
        ∫ ω, Real.exp (-lam * (firstPassageTime (fun u => eta u ω) x).toReal -
          b * eta (firstPassageTime (fun u => eta u ω) x).toNNReal ω) ∂P) ∧
    (∀ b : ℝ, -lamStar < b → ∀ x : ℝ, 0 < x →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-lam *
        (firstPassageTime (fun u => eta u ω) x).toReal -
        b * eta (firstPassageTime (fun u => eta u ω) x).toNNReal ω)) ∂P ≤
        ENNReal.ofReal (Real.exp (-(lamStar + b) * x))) := by
  let p' : Set.Ioo (0 : ℝ) 1 := ⟨p, hp0, hp1⟩
  let eta : ℝ≥0 → Ω → ℝ := fun u ω =>
    (markedJumpSum (taggedMarkedJumpMeasure (e ω) (s ω) (U ω))
      {y | (y.1 : ℝ) ≤ Real.log 2 ∨ y.2 = Sign.plus} u).toReal
  let nu : Measure (Set.Ioi (0 : ℝ)) := levyMeasureSelected p'
  let lam : ℝ := 2 * (1 - (p : ℝ)) * Real.sqrt (2 / Real.pi)
  let lamStar : ℝ := lambdaLower p'
  have h121out := h121 P p hp0 hp1 e s U he_meas he hs hes hU hUind.symm
  have hSub : IsSubordinatorWithLevyMeasure eta P nu := by
    simpa [eta, nu] using h121out.1
  obtain ⟨hnu, hval, hderiv⟩ := selected_subordinator_T127_data p'
  have hext := selected_levy_exponential_moment_integrable p'
  have hlam : 0 ≤ lam := by dsimp [lam]; positivity
  have hlamStar : 0 < lamStar := by
    dsimp [lamStar]
    exact (lambdaLower_spec p').choose.1
  have hmom := h127 P eta nu hSub hnu lam lamStar hlam hlamStar hext hval hderiv
  simpa [eta, nu, lam, lamStar, p'] using hmom

end LISPowerLaw.Proofs.KillingEstimates

end
