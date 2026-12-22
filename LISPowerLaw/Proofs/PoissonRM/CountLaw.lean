module

public import LISPowerLaw.Proofs.PoissonRM.Core

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {N : Ω → Measure α} {P : Measure Ω} {μ : Measure α} [SigmaFinite μ]

theorem IsLaplacePRM.hasLaw_count (hN : IsLaplacePRM N P μ)
    {B : Set α} (hB : MeasurableSet B) (hμB : μ B ≠ ⊤) :
    HasLaw (fun ω => N ω B) ((poissonMeasure (μ B).toNNReal).map
      (fun n : ℕ => (n : ℝ≥0∞))) P := by
  let T : ℝ≥0∞ → ℝ := fun x => Real.exp (-x.toReal)
  let U : ℝ → ℝ≥0∞ := fun y => if y = 0 then ∞ else ENNReal.ofReal (-Real.log y)
  let X : Ω → ℝ≥0∞ := fun ω => N ω B
  let Y : Ω → ℝ := T ∘ X
  let Q : Measure ℝ≥0∞ := (poissonMeasure (μ B).toNNReal).map fun n : ℕ => (n : ℝ≥0∞)
  have hμBfinite : μ B < ∞ := lt_top_iff_ne_top.mpr hμB
  let g : α → ℝ := B.indicator (fun _ => (1 : ℝ))
  have hgm : Measurable g := measurable_const.indicator hB
  have hg0 : ∀ x, 0 ≤ g x := by
    intro x
    by_cases hx : x ∈ B <;> simp [g, hx]
  have hgi : Integrable g μ := by
    rw [integrable_indicator_iff hB, integrableOn_const_iff]
    exact Or.inr hμBfinite
  rcases hN.2 g hgm hg0 hgi with ⟨hI, hA, hE⟩
  have hYeq : Y = fun ω => Real.exp (-∫ x, g x ∂N ω) := by
    funext ω
    dsimp [Y, T, X, g]
    rw [integral_indicator_const 1 hB, Measure.real_def]
    simp [smul_eq_mul]
  have hYm : AEMeasurable Y P := hA.congr
    (Filter.Eventually.of_forall fun ω => congrFun hYeq.symm ω)
  have hTm : Measurable T := Real.continuous_exp.measurable.comp
    (measurable_neg.comp ENNReal.measurable_toReal)
  have hUm : Measurable U := by
    apply Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const
    exact ENNReal.measurable_ofReal.comp (measurable_neg.comp Real.measurable_log)
  have hYbounds (ω : Ω) : Y ω ∈ Set.Icc 0 1 := by
    constructor
    · exact Real.exp_nonneg _
    · apply Real.exp_le_one_iff.mpr
      exact neg_nonpos.mpr (ENNReal.toReal_nonneg)
  have hQYbounds (x : ℝ≥0∞) : T x ∈ Set.Icc 0 1 := by
    constructor
    · exact Real.exp_nonneg _
    · apply Real.exp_le_one_iff.mpr
      exact neg_nonpos.mpr ENNReal.toReal_nonneg
  have hCastMeas : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := by fun_prop
  have hTmap : Q.map T = (poissonMeasure (μ B).toNNReal).map
      (fun n : ℕ => T (n : ℝ≥0∞)) := by
    dsimp [Q]
    exact AEMeasurable.map_map_of_aemeasurable hTm.aemeasurable hCastMeas.aemeasurable
  have hMom : ∀ k : ℕ, ∫ y, y ^ k ∂P.map Y = ∫ y, y ^ k ∂Q.map T := by
    intro k
    have hpow : Measurable (fun y : ℝ => y ^ k) := by fun_prop
    calc
      _ = ∫ ω, (Y ω) ^ k ∂P :=
        integral_map hYm hpow.aestronglyMeasurable
      _ = Real.exp (-(μ.real B) * (1 - Real.exp (-(k : ℝ)))) :=
        IsLaplacePRM.integral_pow_exp_neg_measure_apply hN hB hμBfinite k
      _ = ∫ n, (T (n : ℝ≥0∞)) ^ k ∂poissonMeasure (μ B).toNNReal := by
        symm
        calc
          _ = ∫ n, Real.exp (-((k : ℝ) * (n : ℝ))) ∂poissonMeasure (μ B).toNNReal := by
            apply integral_congr_ae
            filter_upwards with n
            simp only [T, ENNReal.toReal_natCast]
            rw [← Real.exp_natCast_mul]
            congr 1
            ring
          _ = _ := by
            have hcoef : (((μ B).toNNReal : ℝ)) = μ.real B := by
              rw [ENNReal.coe_toNNReal_eq_toReal, Measure.real_def]
            simpa only [neg_mul, hcoef] using integral_exp_neg_poissonMeasure ((μ B).toNNReal) k
      _ = ∫ y, y ^ k ∂Q.map T := by
        rw [hTmap]
        exact (integral_map (by fun_prop : Measurable (fun n : ℕ => T (n : ℝ≥0∞))).aemeasurable
          hpow.aestronglyMeasurable).symm
  have hsupportP : (P.map Y) (Set.Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hYm (MeasurableSet.compl measurableSet_Icc)]
    apply (measure_eq_zero_iff_ae_notMem).2
    filter_upwards with ω
    exact fun hmem => hmem (hYbounds ω)
  have hsupportQ : (Q.map T) (Set.Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hTm.aemeasurable
      (MeasurableSet.compl measurableSet_Icc)]
    apply (measure_eq_zero_iff_ae_notMem).2
    filter_upwards with x
    exact fun hmem => hmem (hQYbounds x)
  have hTrans := by
    letI : IsProbabilityMeasure P := hN.1
    letI : IsProbabilityMeasure Q := by
      dsimp [Q]
      infer_instance
    exact measure_eq_of_moments_eq hsupportP hsupportQ hMom
  have hXfinite : ∀ᵐ ω ∂P, X ω ≠ ∞ := by
    filter_upwards [hI] with ω hω
    have hOn : IntegrableOn (fun _ : α => (1 : ℝ)) B (N ω) :=
      (integrable_indicator_iff hB).mp hω
    have hfinite := (integrableOn_const_iff (μ := N ω) (s := B) (C := (1 : ℝ))).mp hOn
    have hnorm : ‖(1 : ℝ)‖ₑ ≠ 0 := by simp
    rcases hfinite with hzero | hfinite
    · exact (hnorm hzero).elim
    · have hne := (lt_top_iff_ne_top).mp hfinite
      simpa [X] using hne
  have hUinv (x : ℝ≥0∞) (hx : x ≠ ∞) : U (T x) = x := by
    have hxpos : Real.exp (-x.toReal) ≠ 0 := Real.exp_ne_zero _
    simp [U, T, hxpos, ENNReal.ofReal_toReal hx, Real.log_exp]
  have hAe : (U ∘ Y) =ᵐ[P] X := by
    filter_upwards [hXfinite] with ω hω
    exact hUinv (X ω) hω
  have hXm : AEMeasurable X P := (hUm.comp_aemeasurable hYm).congr hAe
  have hSourceMap : P.map X = (P.map Y).map U := by
    calc
      P.map X = P.map (U ∘ Y) := (Measure.map_congr hAe).symm
      _ = (P.map Y).map U :=
        (AEMeasurable.map_map_of_aemeasurable hUm.aemeasurable hYm).symm
  have hTargetMap : Q = (Q.map T).map U := by
    have hNat : (fun n : ℕ => U (T (n : ℝ≥0∞))) = fun n : ℕ => (n : ℝ≥0∞) := by
      funext n
      simp [U, T, ENNReal.toReal_natCast, Real.exp_ne_zero, Real.log_exp]
    have hNatMap : (poissonMeasure (μ B).toNNReal).map
        (fun n : ℕ => U (T (n : ℝ≥0∞))) =
        (poissonMeasure (μ B).toNNReal).map (fun n : ℕ => (n : ℝ≥0∞)) :=
      Measure.map_congr (Filter.Eventually.of_forall fun n => congrFun hNat n)
    have hInnerMap : ((poissonMeasure (μ B).toNNReal).map
        (fun n : ℕ => (n : ℝ≥0∞))).map T =
        (poissonMeasure (μ B).toNNReal).map (fun n : ℕ => T (n : ℝ≥0∞)) :=
      AEMeasurable.map_map_of_aemeasurable hTm.aemeasurable hCastMeas.aemeasurable
    have hOuterMap : ((poissonMeasure (μ B).toNNReal).map
        (fun n : ℕ => T (n : ℝ≥0∞))).map U =
        (poissonMeasure (μ B).toNNReal).map (fun n : ℕ => U (T (n : ℝ≥0∞))) :=
      AEMeasurable.map_map_of_aemeasurable hUm.aemeasurable
        (hTm.comp hCastMeas).aemeasurable
    calc
      Q = (poissonMeasure (μ B).toNNReal).map (fun n : ℕ => (n : ℝ≥0∞)) := rfl
      _ = (poissonMeasure (μ B).toNNReal).map
          (fun n : ℕ => U (T (n : ℝ≥0∞))) := hNatMap.symm
      _ = ((poissonMeasure (μ B).toNNReal).map
          (fun n : ℕ => T (n : ℝ≥0∞))).map U := hOuterMap.symm
      _ = (Q.map T).map U := by
        exact congrArg (fun m : Measure ℝ => m.map U) hInnerMap.symm
      _ = (Q.map T).map U := rfl
  have hLaw : P.map X = Q := by
    calc
      P.map X = (P.map Y).map U := hSourceMap
      _ = (Q.map T).map U := congrArg (fun m : Measure ℝ => m.map U) hTrans
      _ = Q := hTargetMap.symm
  exact ⟨hXm, hLaw⟩

theorem IsLaplacePRM.restrict (hN : IsLaplacePRM N P μ) {B : Set α}
    (hB : MeasurableSet B) :
    IsLaplacePRM (fun ω => (N ω).restrict B) P (μ.restrict B) := by
  rcases hN with ⟨hP, hLap⟩
  refine ⟨hP, ?_⟩
  intro f hf hf0 hfi
  let g : α → ℝ := B.indicator f
  have hgm : Measurable g := hf.indicator hB
  have hg0 : ∀ x, 0 ≤ g x := by
    intro x
    by_cases hx : x ∈ B <;> simp [g, hx, hf0]
  have hgi : Integrable g μ := by
    apply (integrable_indicator_iff hB).2
    simpa [IntegrableOn] using hfi
  rcases hLap g hgm hg0 hgi with ⟨hgiN, hA, hE⟩
  have hIntEq (ω : Ω) : ∫ x, g x ∂N ω = ∫ x, f x ∂(N ω).restrict B := by
    exact integral_indicator hB
  have hI : ∀ᵐ ω ∂P, Integrable f ((N ω).restrict B) := by
    filter_upwards [hgiN] with ω hω
    exact (integrable_indicator_iff hB).mp hω
  have hEq : (fun ω => Real.exp (-∫ x, f x ∂(N ω).restrict B)) =ᵐ[P]
      fun ω => Real.exp (-∫ x, g x ∂N ω) := by
    filter_upwards with ω
    rw [hIntEq]
  have hA' : AEMeasurable
      (fun ω => Real.exp (-∫ x, f x ∂(N ω).restrict B)) P := hA.congr hEq.symm
  have hdef : (fun x => 1 - Real.exp (-g x)) =
      B.indicator (fun x => 1 - Real.exp (-f x)) := by
    funext x
    by_cases hx : x ∈ B <;> simp [g, hx]
  have hE' : ∫ ω, Real.exp (-∫ x, f x ∂(N ω).restrict B) ∂P =
      Real.exp (-∫ x, 1 - Real.exp (-f x) ∂μ.restrict B) := by
    calc
      _ = ∫ ω, Real.exp (-∫ x, g x ∂N ω) ∂P := integral_congr_ae hEq
      _ = Real.exp (-∫ x, 1 - Real.exp (-g x) ∂μ) := hE
      _ = _ := by rw [hdef, integral_indicator hB]
  exact ⟨hI, hA', hE'⟩

theorem IsLaplacePRM.map (hN : IsLaplacePRM N P μ) {β : Type*} [MeasurableSpace β]
    {g : α → β} (hg : Measurable g) [SigmaFinite (μ.map g)] :
    IsLaplacePRM (fun ω => (N ω).map g) P (μ.map g) := by
  rcases hN with ⟨hP, hLap⟩
  refine ⟨hP, ?_⟩
  intro f hf hf0 hfi
  let q : α → ℝ := f ∘ g
  have hqmeas : Measurable q := hf.comp hg
  have hq0 : ∀ x, 0 ≤ q x := fun x => hf0 _
  have hqi : Integrable q μ := by
    have hcomp := integrable_map_measure (μ := μ) (f := g) (g := f)
      hf.aestronglyMeasurable hg.aemeasurable
    exact hcomp.mp hfi
  rcases hLap q hqmeas hq0 hqi with ⟨hqI, hqA, hqE⟩
  have hI : ∀ᵐ ω ∂P, Integrable f ((N ω).map g) := by
    filter_upwards [hqI] with ω hω
    exact (integrable_map_measure (μ := N ω) (f := g) (g := f)
      hf.aestronglyMeasurable hg.aemeasurable).mpr hω
  have hIntEq (ω : Ω) : ∫ x, f x ∂(N ω).map g = ∫ x, q x ∂N ω :=
    integral_map hg.aemeasurable hf.aestronglyMeasurable
  have hEq : (fun ω => Real.exp (-∫ x, f x ∂(N ω).map g)) =ᵐ[P]
      fun ω => Real.exp (-∫ x, q x ∂N ω) := by
    filter_upwards with ω
    rw [hIntEq]
  have hA : AEMeasurable
      (fun ω => Real.exp (-∫ x, f x ∂(N ω).map g)) P := hqA.congr hEq.symm
  have hE : ∫ ω, Real.exp (-∫ x, f x ∂(N ω).map g) ∂P =
      Real.exp (-∫ x, 1 - Real.exp (-f x) ∂μ.map g) := by
    calc
      _ = ∫ ω, Real.exp (-∫ x, q x ∂N ω) ∂P := integral_congr_ae hEq
      _ = Real.exp (-∫ x, 1 - Real.exp (-q x) ∂μ) := hqE
      _ = _ := by
        have hdef : (fun x => 1 - Real.exp (-q x)) =
            (fun x => 1 - Real.exp (-f x)) ∘ g := rfl
        have hdefm : Measurable (fun x : β => 1 - Real.exp (-f x)) := by fun_prop
        apply congrArg (fun x : ℝ => Real.exp (-x))
        rw [hdef]
        symm
        exact integral_map hg.aemeasurable hdefm.aestronglyMeasurable
  exact ⟨hI, hA, hE⟩
/-- The independent Poisson reference law has the same mixed exponential moments. -/
theorem integral_pow_exp_neg_poisson_prod (r q : ℝ≥0) (k l : ℕ) :
    ∫ z : ℕ × ℕ, (Real.exp (-(z.1 : ℝ))) ^ k *
        (Real.exp (-(z.2 : ℝ))) ^ l ∂(poissonMeasure r).prod (poissonMeasure q) =
      Real.exp (-(r : ℝ) * (1 - Real.exp (-(k : ℝ))) -
        (q : ℝ) * (1 - Real.exp (-(l : ℝ)))) := by
  have hpow (a : ℝ) (j : ℕ) : (Real.exp (-a)) ^ j = Real.exp (-(j : ℝ) * a) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  calc
    _ = ∫ z : ℕ × ℕ, Real.exp (-(k : ℝ) * (z.1 : ℝ)) *
        Real.exp (-(l : ℝ) * (z.2 : ℝ)) ∂(poissonMeasure r).prod (poissonMeasure q) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [hpow _ k, hpow _ l]
    _ = (∫ n : ℕ, Real.exp (-(k : ℝ) * (n : ℝ)) ∂poissonMeasure r) *
        (∫ n : ℕ, Real.exp (-(l : ℝ) * (n : ℝ)) ∂poissonMeasure q) := by
      exact integral_prod_mul (L := ℝ)
        (fun n : ℕ => Real.exp (-(k : ℝ) * (n : ℝ)))
        (fun n : ℕ => Real.exp (-(l : ℝ) * (n : ℝ)))
    _ = _ := by
      rw [integral_exp_neg_poissonMeasure, integral_exp_neg_poissonMeasure,
        ← Real.exp_add]
      congr 1
      ring
/-- Restricting a random measure to a fixed measurable set preserves almost-everywhere
measurability. This is the measurability input for the independence decomposition. -/
theorem IsLaplacePRM.aemeasurable_restrict (hNm : AEMeasurable N P)
    {B : Set α} (hB : MeasurableSet B) :
    AEMeasurable (fun ω => (N ω).restrict B) P := by
  apply (Measure.measurable_measure.mpr ?_).comp_aemeasurable hNm
  intro s hs
  change Measurable (fun m : Measure α => (m.restrict B) s)
  have heq : (fun m : Measure α => (m.restrict B) s) =
      fun m => m (s ∩ B) := by
    funext m
    exact Measure.restrict_apply hs
  rw [heq]
  exact Measure.measurable_coe (hs.inter hB)
end LISPowerLaw.Proofs.PoissonRM

end
