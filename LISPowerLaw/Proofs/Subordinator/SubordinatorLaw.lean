module

public import LISPowerLaw.Proofs.Subordinator.JumpMeasureMeasurability
public import LISPowerLaw.Proofs.PoissonRM.All

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- The one-time law of a subordinator is determined by its Lévy measure. -/
theorem IsSubordinatorLM.hasLaw_eval_of_same_levy
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    (hX : IsSubordinatorLM X P ν) (hY : IsSubordinatorLM Y P' ν)
    (t : ℝ≥0) : HasLaw (X t) (P'.map (Y t)) P := by
  let U : Ω → ℝ := fun ω => Real.exp (-X t ω)
  let V : Ω' → ℝ := fun ω => Real.exp (-Y t ω)
  have hXm : AEMeasurable (X t) P :=
    LISPowerLaw.Proofs.Subordinator.IsSubordinatorLM.aemeasurable_eval hX t
  have hYm : AEMeasurable (Y t) P' :=
    LISPowerLaw.Proofs.Subordinator.IsSubordinatorLM.aemeasurable_eval hY t
  have hUm : AEMeasurable U P := by
    exact (Real.continuous_exp.measurable.comp measurable_neg).comp_aemeasurable hXm
  have hVm : AEMeasurable V P' := by
    exact (Real.continuous_exp.measurable.comp measurable_neg).comp_aemeasurable hYm
  have hXnn : ∀ᵐ ω ∂P, 0 ≤ X t ω := by
    filter_upwards [hX.2.1] with ω hω
    simpa [hω.1] using hω.2.1 (show (0 : ℝ≥0) ≤ t by positivity)
  have hYnn : ∀ᵐ ω ∂P', 0 ≤ Y t ω := by
    filter_upwards [hY.2.1] with ω hω
    simpa [hω.1] using hω.2.1 (show (0 : ℝ≥0) ≤ t by positivity)
  have hUbounds : ∀ᵐ ω ∂P, U ω ∈ Set.Icc 0 1 := by
    filter_upwards [hXnn] with ω hω
    constructor
    · dsimp [U]
      positivity
    · dsimp [U]
      exact Real.exp_le_one_iff.mpr (by linarith)
  have hVbounds : ∀ᵐ ω ∂P', V ω ∈ Set.Icc 0 1 := by
    filter_upwards [hYnn] with ω hω
    constructor
    · dsimp [V]
      positivity
    · dsimp [V]
      exact Real.exp_le_one_iff.mpr (by linarith)
  have hFiniteU : IsFiniteMeasure (P.map U) := by
    refine ⟨?_⟩
    rw [Measure.map_apply_of_aemeasurable hUm MeasurableSet.univ]
    simp only [Set.preimage_univ, hX.1.measure_univ]
    norm_num
  have hFiniteV : IsFiniteMeasure (P'.map V) := by
    refine ⟨?_⟩
    rw [Measure.map_apply_of_aemeasurable hVm MeasurableSet.univ]
    simp only [Set.preimage_univ, hY.1.measure_univ]
    norm_num
  have hMom : ∀ k : ℕ, ∫ y, y ^ k ∂P.map U = ∫ y, y ^ k ∂P'.map V := by
    intro k
    have hpow : Measurable (fun y : ℝ => y ^ k) := by fun_prop
    have hLapX := hX.2.2.2.2 t (k : ℝ) (by positivity)
    have hLapY := hY.2.2.2.2 t (k : ℝ) (by positivity)
    have hIntegrableX : Integrable (fun ω => Real.exp (-(k : ℝ) * X t ω)) P := hLapX.1
    have hIntegrableY : Integrable (fun ω => Real.exp (-(k : ℝ) * Y t ω)) P' := hLapY.1
    calc
      _ = ∫ ω, U ω ^ k ∂P := integral_map hUm hpow.aestronglyMeasurable
      _ = ∫ ω, Real.exp (-(k : ℝ) * X t ω) ∂P := by
        apply integral_congr_ae
        filter_upwards with ω
        dsimp [U]
        rw [← Real.exp_natCast_mul]
        congr 1
        ring
      _ = Real.exp (-(t : ℝ) * ∫ x, 1 - Real.exp (-(k : ℝ) * (x : ℝ)) ∂ν) := hLapX.2.2
      _ = ∫ ω, Real.exp (-(k : ℝ) * Y t ω) ∂P' := hLapY.2.2.symm
      _ = ∫ ω, V ω ^ k ∂P' := by
        symm
        apply integral_congr_ae
        filter_upwards with ω
        dsimp [V]
        rw [← Real.exp_natCast_mul]
        congr 1
        ring
      _ = _ := (integral_map hVm hpow.aestronglyMeasurable).symm
  have hSupportU : (P.map U) (Set.Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hUm (MeasurableSet.compl measurableSet_Icc)]
    apply (measure_eq_zero_iff_ae_notMem).2
    filter_upwards [hUbounds] with ω hω
    exact fun hbad => hbad hω
  have hSupportV : (P'.map V) (Set.Icc 0 1)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hVm (MeasurableSet.compl measurableSet_Icc)]
    apply (measure_eq_zero_iff_ae_notMem).2
    filter_upwards [hVbounds] with ω hω
    exact fun hbad => hbad hω
  have hLawUV : P.map U = P'.map V :=
    @LISPowerLaw.Proofs.PoissonRM.measure_eq_of_moments_eq (P.map U) (P'.map V)
      hFiniteU hFiniteV hSupportU hSupportV hMom
  have hEmbedding : MeasurableEmbedding (fun x : ℝ => Real.exp (-x)) :=
    Real.isOpenEmbedding_exp.measurableEmbedding.comp measurableEmbedding_neg
  have hMapEq : (P.map (X t)).map (fun x : ℝ => Real.exp (-x)) =
      (P'.map (Y t)).map (fun x : ℝ => Real.exp (-x)) := by
    calc
      _ = P.map U := hEmbedding.measurable.aemeasurable.map_map_of_aemeasurable hXm
      _ = P'.map V := hLawUV
      _ = _ := (hEmbedding.measurable.aemeasurable.map_map_of_aemeasurable hYm).symm
  refine ⟨hXm, ?_⟩
  exact hEmbedding.map_injective hMapEq
/-- Independent increment vectors of two subordinators with the same Lévy measure have equal laws. -/
theorem IsSubordinatorLM.hasLaw_incrementVector_of_same_levy
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    {ν : Measure (Set.Ioi (0 : ℝ))} [SigmaFinite ν]
    (hX : IsSubordinatorLM X P ν) (hY : IsSubordinatorLM Y P' ν)
    (n : ℕ) (a b : Fin n → ℝ≥0) (hab : ∀ i, a i ≤ b i)
    (hsep : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    HasLaw (fun ω i => X (a i + (b i - a i)) ω - X (a i) ω)
      (P'.map (fun ω i => Y (a i + (b i - a i)) ω - Y (a i) ω)) P := by
  let FX : Fin n → Ω → ℝ := fun i ω =>
    X (a i + (b i - a i)) ω - X (a i) ω
  let FY : Fin n → Ω' → ℝ := fun i ω =>
    Y (a i + (b i - a i)) ω - Y (a i) ω
  have hXind : iIndepFun FX P := hX.2.2.2.1 n a (fun i => a i + (b i - a i))
    (fun i => le_add_of_nonneg_right (show 0 ≤ b i - a i by positivity))
    (by
      intro i j hij
      rcases hsep i j hij with h | h
      · exact Or.inl (by simpa [add_tsub_cancel_of_le (hab i)] using h)
      · exact Or.inr (by simpa [add_tsub_cancel_of_le (hab j)] using h))
  have hYind : iIndepFun FY P' := hY.2.2.2.1 n a (fun i => a i + (b i - a i))
    (fun i => le_add_of_nonneg_right (show 0 ≤ b i - a i by positivity))
    (by
      intro i j hij
      rcases hsep i j hij with h | h
      · exact Or.inl (by simpa [add_tsub_cancel_of_le (hab i)] using h)
      · exact Or.inr (by simpa [add_tsub_cancel_of_le (hab j)] using h))
  have hXlaw : ∀ i, HasLaw (FX i) (P.map (X (b i - a i))) P := by
    intro i
    let h := hX.2.2.1 (a i) (b i - a i)
    simpa [FX, add_tsub_cancel_of_le (hab i)] using h
  have hYlaw : ∀ i, HasLaw (FY i) (P'.map (Y (b i - a i))) P' := by
    intro i
    let h := hY.2.2.1 (a i) (b i - a i)
    simpa [FY, add_tsub_cancel_of_le (hab i)] using h
  have hcoord : ∀ i, P.map (FX i) = P'.map (FY i) := by
    intro i
    have htime := IsSubordinatorLM.hasLaw_eval_of_same_levy hX hY (b i - a i)
    calc
      P.map (FX i) = P.map (X (b i - a i)) := (hXlaw i).2
      _ = P'.map (Y (b i - a i)) := htime.2
      _ = P'.map (FY i) := (hYlaw i).2.symm
  have hXpi := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (hXlaw i).1)).mp hXind
  have hYpi := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (hYlaw i).1)).mp hYind
  have hvec : P.map (fun ω i => FX i ω) = P'.map (fun ω i => FY i ω) := by
    calc
      P.map (fun ω i => FX i ω) = Measure.pi (fun i => P.map (FX i)) := hXpi
      _ = Measure.pi (fun i => P'.map (FY i)) := congrArg Measure.pi (funext hcoord)
      _ = P'.map (fun ω i => FY i ω) := hYpi.symm
  refine ⟨aemeasurable_pi_iff.mpr (fun i => (hXlaw i).1), ?_⟩
  exact hvec
end LISPowerLaw.Proofs.Subordinator

end
