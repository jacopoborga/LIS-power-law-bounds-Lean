module

public import LISPowerLaw.Proofs.PoissonRM.FiniteCounts

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  {N : Ω → Measure α} {P : Measure Ω} {μ : Measure α} [SigmaFinite μ]

/-- A set of infinite intensity has infinite random count almost surely. -/
theorem IsLaplacePRM.count_eq_top_ae_of_infinite (hN : IsLaplacePRM N P μ)
    (hNm : AEMeasurable N P) {A : Set α} (hA : MeasurableSet A)
    (hμA : μ A = ∞) : ∀ᵐ ω ∂P, N ω A = ∞ := by
  have hPfinite : IsFiniteMeasure P := ⟨by rw [hN.1.measure_univ]; exact ENNReal.one_lt_top⟩
  have hCount : AEMeasurable (fun ω => N ω A) P :=
    (Measure.measurable_coe hA).comp_aemeasurable hNm
  have hLevel (M : ℕ) : P {ω | N ω A ≤ M} = 0 := by
    by_contra hS
    have hSpos : 0 < (P.real {ω | N ω A ≤ M}) := by
      rw [Measure.real_def]
      exact ENNReal.toReal_pos (ne_of_gt (pos_iff_ne_zero.mpr hS))
        (ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _)) hPfinite.measure_univ_lt_top))
    let δ : ℝ := (P.real {ω | N ω A ≤ M}) * Real.exp (-(M : ℝ))
    have hδpos : 0 < δ := mul_pos hSpos (Real.exp_pos _)
    have hc : 0 < 1 - Real.exp (-(1 : ℝ)) := by
      rw [sub_pos, Real.exp_lt_one_iff]
      norm_num
    have hδle : δ ≤ 1 := by
      dsimp [δ]
      have hprob : P.real {ω | N ω A ≤ M} ≤ 1 := by
        calc
          _ ≤ P.real Set.univ := ENNReal.toReal_mono
            (ne_of_lt hPfinite.measure_univ_lt_top) (measure_mono (Set.subset_univ _))
          _ = 1 := by rw [Measure.real_def, hN.1.measure_univ]; simp
      have hM : Real.exp (-(M : ℝ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact neg_nonpos.mpr (Nat.cast_nonneg M)
      have hpnonneg : 0 ≤ P.real {ω | N ω A ≤ M} := ENNReal.toReal_nonneg
      have hexpnonneg : 0 ≤ Real.exp (-(M : ℝ)) := (Real.exp_pos _).le
      calc
        P.real {ω | N ω A ≤ M} * Real.exp (-(M : ℝ)) ≤
            1 * Real.exp (-(M : ℝ)) := by gcongr
        _ ≤ 1 := by simpa only [one_mul] using hM
    let r : ℝ≥0∞ := ENNReal.ofReal (-Real.log δ / (1 - Real.exp (-(1 : ℝ))))
    obtain ⟨E, hE, hEA, hrE, hEfin⟩ :=
      Measure.exists_subset_measure_lt_top hA (show r < μ A by
        rw [hμA]
        simp [r])
    have hEcount : AEMeasurable (fun ω => N ω E) P :=
      (Measure.measurable_coe hE).comp_aemeasurable hNm
    let qR : Ω → ℝ := fun ω => Real.exp (-(N ω E).toReal)
    let q : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (qR ω)
    have hq : AEMeasurable q P := by
      exact ENNReal.measurable_ofReal.comp_aemeasurable
        ((Real.continuous_exp.measurable.comp_aemeasurable
          (measurable_neg.comp_aemeasurable
            (ENNReal.measurable_toReal.comp_aemeasurable hEcount))))
    have hqReal : Integrable qR P := by
      change Integrable (fun ω => Real.exp (-(N ω E).toReal)) P
      apply Integrable.mono
        ((integrable_const_iff_isFiniteMeasure (by norm_num : (1 : ℝ) ≠ 0)).2 hPfinite)
        (Real.continuous_exp.measurable.comp_aemeasurable
          (measurable_neg.comp_aemeasurable
            (ENNReal.measurable_toReal.comp_aemeasurable hEcount))).aestronglyMeasurable
      filter_upwards with ω
      change ‖Real.exp (-(N ω E).toReal)‖ ≤ ‖(1 : ℝ)‖
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
    have hqNonneg : 0 ≤ᵐ[P] qR := Filter.Eventually.of_forall fun ω => Real.exp_nonneg _
    have hqIntegral : ∫⁻ ω, q ω ∂P = ENNReal.ofReal
        (Real.exp (-(μ.real E) * (1 - Real.exp (-(1 : ℝ))))) := by
      calc
        _ = ∫⁻ ω, ENNReal.ofReal (qR ω) ∂P := by rfl
        _ = ENNReal.ofReal (∫ ω, qR ω ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hqReal hqNonneg).symm
        _ = _ := by
          congr 1
          calc
        _ = ∫ ω, Real.exp (-1 * (N ω E).toReal) ∂P := by
              apply integral_congr_ae
              filter_upwards with ω
              change Real.exp (-(N ω E).toReal) = Real.exp (-1 * (N ω E).toReal)
              ring
            _ = _ := IsLaplacePRM.integral_exp_neg_measure_apply hN hE hEfin
              (by norm_num : 0 ≤ (1 : ℝ))
    have hSsub : {ω | N ω A ≤ M} ⊆ {ω | ENNReal.ofReal (Real.exp (-(M : ℝ))) ≤ q ω} := by
      intro ω hω
      change N ω A ≤ M at hω
      have hcountLE : N ω E ≤ N ω A := measure_mono hEA
      have hAfinite : N ω A < ∞ := lt_of_le_of_lt hω (by simp)
      have hEfinite : N ω E ≠ ∞ := (lt_of_le_of_lt hcountLE hAfinite).ne
      have htoReal : (N ω E).toReal ≤ (M : ℝ) := by
        calc
          (N ω E).toReal ≤ (M : ℝ≥0∞).toReal := ENNReal.toReal_mono (by simp) (le_trans hcountLE hω)
          _ = (M : ℝ) := by simp
      change ENNReal.ofReal (Real.exp (-(M : ℝ))) ≤ ENNReal.ofReal (qR ω)
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      linarith
    have hbound : P {ω | N ω A ≤ M} ≤
        ENNReal.ofReal (Real.exp (-(μ.real E) * (1 - Real.exp (-(1 : ℝ))))) /
          ENNReal.ofReal (Real.exp (-(M : ℝ))) := by
      calc
        _ ≤ P {ω | ENNReal.ofReal (Real.exp (-(M : ℝ))) ≤ q ω} := measure_mono hSsub
        _ ≤ (∫⁻ ω, q ω ∂P) / ENNReal.ofReal (Real.exp (-(M : ℝ))) :=
          meas_ge_le_lintegral_div hq
            (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))
            ENNReal.ofReal_ne_top
        _ = _ := by rw [hqIntegral]
    have hrReal : r.toReal < μ.real E := by
      have hrTop : r ≠ ∞ := by simp [r]
      exact (ENNReal.toReal_lt_toReal hrTop hEfin.ne).mpr hrE
    have hr : -Real.log δ < μ.real E * (1 - Real.exp (-(1 : ℝ))) := by
      dsimp [r] at hrReal
      have hlog : 0 ≤ -Real.log δ := neg_nonneg.mpr (Real.log_nonpos hδpos.le hδle)
      rw [ENNReal.toReal_ofReal (div_nonneg hlog hc.le)] at hrReal
      exact (div_lt_iff₀ hc).mp hrReal
    have hsmall : Real.exp (-(μ.real E) * (1 - Real.exp (-(1 : ℝ)))) < δ := by
      rw [← Real.exp_log hδpos]
      apply Real.exp_lt_exp.mpr
      linarith
    have hbound' : (P.real {ω | N ω A ≤ M}) * Real.exp (-(M : ℝ)) ≤
        Real.exp (-(μ.real E) * (1 - Real.exp (-(1 : ℝ)))) := by
      have hconv := hbound
      rw [Measure.real_def] at hSpos ⊢
      have hRHSfinite :
          ENNReal.ofReal (Real.exp (-(μ.real E) * (1 - Real.exp (-(1 : ℝ))))) /
            ENNReal.ofReal (Real.exp (-(M : ℝ))) ≠ ∞ :=
        ENNReal.div_ne_top ENNReal.ofReal_ne_top
        (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))
      have hreal := ENNReal.toReal_mono hRHSfinite hconv
      have hreal' : P.real {ω | N ω A ≤ M} ≤
          Real.exp (-(μ.real E) * (1 - Real.exp (-(1 : ℝ)))) / Real.exp (-(M : ℝ)) := by
        rw [Measure.real_def] at hreal ⊢
        rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (Real.exp_nonneg _),
          ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hreal
        exact hreal
      have hexp : Real.exp (-(M : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
      calc
        _ ≤ (Real.exp (-(μ.real E) * (1 - Real.exp (-(1 : ℝ)))) /
            Real.exp (-(M : ℝ))) * Real.exp (-(M : ℝ)) :=
          mul_le_mul_of_nonneg_right hreal' (Real.exp_pos _).le
        _ = Real.exp (-(μ.real E) * (1 - Real.exp (-(1 : ℝ)))) := by field_simp [hexp]
    have : δ < δ := by
      have hδbound : δ ≤ Real.exp (-(μ.real E) * (1 - Real.exp (-(1 : ℝ)))) := by
        simpa [δ] using hbound'
      exact lt_of_le_of_lt hδbound hsmall
    exact (lt_irrefl _ this).elim
  have hNull : P {ω | N ω A ≠ ∞} = 0 := by
    rw [show {ω | N ω A ≠ ∞} = ⋃ M : ℕ, {ω | N ω A ≤ M} by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt h
        exact ⟨M, hM.le⟩
      · rintro ⟨M, hM⟩ htop
        rw [htop] at hM
        simp at hM]
    rw [measure_iUnion_null_iff]
    intro M
    exact hLevel M
  filter_upwards [(measure_eq_zero_iff_ae_notMem).1 hNull] with ω hω
  change ¬ (N ω A ≠ ∞) at hω
  exact not_not.mp hω
end LISPowerLaw.Proofs.PoissonRM

end
