module

public import LISPowerLaw.Proofs.TwoTagBranching.T155Compensation

/-! Time-integrated Laplace bounds supplied by the T119 subordinator law. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TwoTagBranching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- The tagged Lévy measure has positive total mass, since its density is strictly positive
on the nonempty positive half-line. -/
theorem t155_levyMeasureTagged_univ_pos : 0 < levyMeasureTagged Set.univ := by
  let μ : Measure (Set.Ioi (0 : ℝ)) :=
    (volume : Measure ℝ).comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)
  let d : Set.Ioi (0 : ℝ) → ℝ := fun x =>
    2 * Real.exp (x : ℝ) /
      Real.sqrt (2 * Real.pi * (Real.exp (x : ℝ) - 1) ^ 3)
  have hbase : 0 < μ Set.univ := by
    change 0 < ((volume : Measure ℝ).comap
      ((↑) : Set.Ioi (0 : ℝ) → ℝ)) Set.univ
    rw [comap_subtypeVal_apply measurableSet_Ioi]
    have himage : ((↑) : Set.Ioi (0 : ℝ) → ℝ) '' Set.univ = Set.Ioi 0 := by
      ext x
      constructor
      · rintro ⟨y, _hy, rfl⟩
        exact y.property
      · intro hx
        exact ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩
    rw [himage, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  have hdmeas : Measurable fun x : Set.Ioi (0 : ℝ) => ENNReal.ofReal (d x) := by
    apply ENNReal.measurable_ofReal.comp
    dsimp [d]
    fun_prop
  have hdsupp : Function.support (fun x : Set.Ioi (0 : ℝ) => ENNReal.ofReal (d x)) = Set.univ := by
    ext x
    simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    have hx : 0 < (x : ℝ) := x.property
    have hex : 1 < Real.exp (x : ℝ) := by
      have hle := Real.add_one_le_exp (x : ℝ)
      linarith
    dsimp [d]
    positivity
  have hden : 0 < (∫⁻ x, ENNReal.ofReal (d x) ∂μ) := by
    rw [lintegral_pos_iff_support hdmeas]
    rw [hdsupp]
    exact hbase
  rw [show levyMeasureTagged = μ.withDensity (fun x => ENNReal.ofReal (d x)) by
      rfl,
    withDensity_apply _ MeasurableSet.univ]
  simpa using hden

/-- A positive Laplace rate has strictly positive exponent for the tagged excursion Lévy
measure. -/
theorem t155_tagged_laplace_exponent_pos
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : IsSubordinatorWithLevyMeasure X P levyMeasureTagged)
    (q : ℝ) (hq : 0 < q) :
    0 < ∫ x, 1 - Real.exp (-q * (x : ℝ)) ∂levyMeasureTagged := by
  let f : Set.Ioi (0 : ℝ) → ℝ := fun x => 1 - Real.exp (-q * (x : ℝ))
  have hInt := (hX.2.2.2.2 0 q hq.le).2.1
  have hnonneg : 0 ≤ f := by
    intro x
    have he : Real.exp (-q * (x : ℝ)) < 1 := by
      apply Real.exp_lt_one_iff.mpr
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hq) x.property
    dsimp [f]
    linarith
  have hsupp : Function.support f = Set.univ := by
    ext x
    simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]
    have he : Real.exp (-q * (x : ℝ)) < 1 := by
      apply Real.exp_lt_one_iff.mpr
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hq) x.property
    dsimp [f]
    linarith
  rw [integral_pos_iff_support_of_nonneg hnonneg hInt, hsupp]
  exact t155_levyMeasureTagged_univ_pos
/-- The separated random Laplace-time and jump-size compensation kernel equals the product of
the reciprocal Laplace exponent and the jump-weight integral. -/
theorem t155_random_laplace_compensation_kernel_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ)
    (hX : IsSubordinatorWithLevyMeasure X P levyMeasureTagged)
    (lam : ℝ) (hlamHalf : lam < 1 / 2) :
    (∫⁻ t : ℝ≥0,
      (∫⁻ ω, ENNReal.ofReal
        (Real.exp (-(1 - 2 * lam) * X t ω)) ∂P) *
        (∫⁻ x : Set.Ioi (0 : ℝ), ENNReal.ofReal
          (Real.exp (lam * (x : ℝ)) *
            (1 - Real.exp (-(x : ℝ))) ^ (1 - lam)) ∂levyMeasureTagged)
      ∂lebesgueNNReal) =
      ENNReal.ofReal (1 / ∫ x, 1 - Real.exp
        (-(1 - 2 * lam) * (x : ℝ)) ∂levyMeasureTagged) *
        (∫⁻ x : Set.Ioi (0 : ℝ), ENNReal.ofReal
          (Real.exp (lam * (x : ℝ)) *
            (1 - Real.exp (-(x : ℝ))) ^ (1 - lam)) ∂levyMeasureTagged) := by
  let q : ℝ := 1 - 2 * lam
  have hq : 0 < q := by dsimp [q]; linarith
  let ψ : ℝ := ∫ x, 1 - Real.exp (-q * (x : ℝ)) ∂levyMeasureTagged
  have hψ : 0 < ψ := by
    dsimp [ψ, q]
    exact t155_tagged_laplace_exponent_pos P X hX (1 - 2 * lam) hq
  let J : ℝ≥0∞ := ∫⁻ x : Set.Ioi (0 : ℝ), ENNReal.ofReal
    (Real.exp (lam * (x : ℝ)) *
      (1 - Real.exp (-(x : ℝ))) ^ (1 - lam)) ∂levyMeasureTagged
  have hA : Measurable fun t : ℝ≥0 => ENNReal.ofReal
      (Real.exp (-(t : ℝ) * ψ)) := by
    apply ENNReal.measurable_ofReal.comp
    fun_prop
  have hinner (t : ℝ≥0) :
      (∫⁻ ω, ENNReal.ofReal (Real.exp (-q * X t ω)) ∂P) =
        ENNReal.ofReal (Real.exp (-(t : ℝ) * ψ)) := by
    obtain ⟨hInt, _hνInt, hLaplace⟩ := hX.2.2.2.2 t q hq.le
    have hnonneg : 0 ≤ᵐ[P] (fun ω => Real.exp (-q * X t ω)) := by
      filter_upwards [] with ω
      exact le_of_lt (Real.exp_pos _)
    calc
      _ = ENNReal.ofReal (∫ ω, Real.exp (-q * X t ω) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hInt hnonneg).symm
      _ = ENNReal.ofReal (Real.exp (-(t : ℝ) * ψ)) := by
        rw [hLaplace]
  calc
    _ = ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(t : ℝ) * ψ)) * J
          ∂lebesgueNNReal := by
      apply lintegral_congr
      intro t
      rw [hinner t]
    _ = (∫⁻ t : ℝ≥0,
          ENNReal.ofReal (Real.exp (-(t : ℝ) * ψ)) ∂lebesgueNNReal) * J :=
      lintegral_mul_const J hA
    _ = ENNReal.ofReal (1 / ψ) * J := by
      have hEq : (fun t : ℝ≥0 => ENNReal.ofReal
          (Real.exp (-(t : ℝ) * ψ))) = fun t : ℝ≥0 => ENNReal.ofReal
          (Real.exp (-ψ * (t : ℝ))) := by
        funext t
        congr 2
        ring
      rw [hEq, t155_exponential_time_lintegral_eq ψ hψ]
    _ = _ := by simp [J, ψ, q]
/-- The expected Lamperti-time factor times the tagged jump weight is integrable. This is the
finite compensation kernel after the jump-size average is separated from the subordinator time
average. -/
theorem t155_random_laplace_compensation_kernel_lintegral_lt_top
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ)
    (hX : IsSubordinatorWithLevyMeasure X P levyMeasureTagged)
    (lam : ℝ) (hlam0 : 0 < lam) (hlamHalf : lam < 1 / 2) :
    (∫⁻ t : ℝ≥0,
      (∫⁻ ω, ENNReal.ofReal
        (Real.exp (-(1 - 2 * lam) * X t ω)) ∂P) *
        (∫⁻ x : Set.Ioi (0 : ℝ), ENNReal.ofReal
          (Real.exp (lam * (x : ℝ)) *
            (1 - Real.exp (-(x : ℝ))) ^ (1 - lam)) ∂levyMeasureTagged)
      ∂lebesgueNNReal) < ⊤ := by
  have hJ : (∫⁻ x : Set.Ioi (0 : ℝ), ENNReal.ofReal
      (Real.exp (lam * (x : ℝ)) *
        (1 - Real.exp (-(x : ℝ))) ^ (1 - lam)) ∂levyMeasureTagged) < ⊤ :=
    t155_levy_jump_weight_lintegral_lt_top lam hlam0 hlamHalf
  rw [t155_random_laplace_compensation_kernel_eq P X hX lam hlamHalf]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ

end LISPowerLaw.Proofs.TwoTagBranching

end
