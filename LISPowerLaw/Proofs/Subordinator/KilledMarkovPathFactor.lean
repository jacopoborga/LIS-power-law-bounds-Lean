module

public import LISPowerLaw.Proofs.P2Mirror.Defs
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem lintegral_event_factor_of_sets {β : Type*} [MeasurableSpace β]
    (Y Y' : Ω → β) (hY : Measurable Y) (hY' : Measurable Y')
    (A : Set Ω) (hA : MeasurableSet A)
    (hfactor : ∀ B, MeasurableSet B →
      P (A ∩ Y' ⁻¹' B) = P A * P (Y ⁻¹' B))
    (g : β → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω, A.indicator (fun _ => 1) ω * g (Y' ω) ∂P =
      P A * ∫⁻ ω, g (Y ω) ∂P := by
  classical
  let motive : (β → ℝ≥0∞) → Prop := fun g =>
    ∫⁻ ω, A.indicator (fun _ => 1) ω * g (Y' ω) ∂P =
      P A * ∫⁻ ω, g (Y ω) ∂P
  have hmain : motive g := by
    refine @Measurable.ennreal_induction β _ motive ?_ ?_ ?_ g hg
    · intro c B hB
      have hC : MeasurableSet (A ∩ Y' ⁻¹' B) := hA.inter (hB.preimage hY')
      have hleft : (fun ω => A.indicator (fun _ => 1) ω *
          B.indicator (fun _ => c) (Y' ω)) =
          (A ∩ Y' ⁻¹' B).indicator (fun _ => c) := by
        funext ω
        by_cases hωA : ω ∈ A <;> by_cases hωB : Y' ω ∈ B <;> simp [hωA, hωB]
      simp only [motive]
      rw [hleft, lintegral_indicator hC]
      have hYB : MeasurableSet (Y ⁻¹' B) := hB.preimage hY
      have hright : (fun ω => B.indicator (fun _ => c) (Y ω)) =
          (Y ⁻¹' B).indicator (fun _ => c) := by
        funext ω
        simp [Set.indicator, Set.mem_preimage]
      rw [hright, lintegral_indicator hYB]
      have hleftInt : ∫⁻ a in A ∩ Y' ⁻¹' B, c ∂P = c * P (A ∩ Y' ⁻¹' B) := by
        simp
      have hrightInt : ∫⁻ a in Y ⁻¹' B, c ∂P = c * P (Y ⁻¹' B) := by
        simp
      rw [hleftInt, hrightInt, hfactor B hB]
      ring
    · intro g₁ g₂ hdisj hg₁ hg₂ h₁ h₂
      simp only [motive] at h₁ h₂ ⊢
      have hmeas : Measurable (fun ω => A.indicator (fun _ => 1) ω * g₁ (Y' ω)) :=
        (measurable_const.indicator hA).mul (hg₁.comp hY')
      have hsum : ∫⁻ ω, g₁ (Y ω) + g₂ (Y ω) ∂P =
          (∫⁻ ω, g₁ (Y ω) ∂P) + ∫⁻ ω, g₂ (Y ω) ∂P :=
        lintegral_add_left (hg₁.comp hY) _
      simp_rw [Pi.add_apply, mul_add]
      rw [lintegral_add_left hmeas, hsum, h₁, h₂, mul_add]
    · intro gs hgs hgs_mono hgs_ind
      simp only [motive] at hgs_ind ⊢
      have hmeasLeft (n : ℕ) : Measurable
          (fun ω => A.indicator (fun _ => 1) ω * gs n (Y' ω)) :=
        (measurable_const.indicator hA).mul ((hgs n).comp hY')
      have hmeasRight (n : ℕ) : Measurable (fun ω => gs n (Y ω)) :=
        (hgs n).comp hY
      have hmonoLeft : Monotone fun n ω =>
          A.indicator (fun _ => 1) ω * gs n (Y' ω) := by
        intro n m hnm ω
        exact mul_le_mul_of_nonneg_left (hgs_mono hnm (Y' ω)) (by positivity)
      have hmonoRight : Monotone fun n ω => gs n (Y ω) := by
        intro n m hnm ω
        exact hgs_mono hnm (Y ω)
      have hleftSup : (fun ω => A.indicator (fun _ => 1) ω *
          (⨆ n, gs n (Y' ω))) = fun ω => ⨆ n,
            A.indicator (fun _ => 1) ω * gs n (Y' ω) := by
        funext ω
        by_cases hω : ω ∈ A <;> simp [hω]
      rw [hleftSup, lintegral_iSup hmeasLeft hmonoLeft,
        lintegral_iSup hmeasRight hmonoRight]
      simp_rw [ENNReal.mul_iSup, hgs_ind]
  exact hmain

theorem lintegral_weighted_future_path_factor {β : Type*} [MeasurableSpace β]
    (Z : Ω → ℝ≥0∞) (Y Y' : Ω → β)
    (hZ : Measurable Z) (hY : Measurable Y) (hY' : Measurable Y')
    (hfactor : ∀ S : Set ℝ≥0∞, MeasurableSet S →
      Z ⁻¹' S ⊆ {ω | Z ω ≠ ⊤} →
      ∀ B, MeasurableSet B →
        P ((Z ⁻¹' S) ∩ Y' ⁻¹' B) = P (Z ⁻¹' S) * P (Y ⁻¹' B))
    (f : ℝ≥0∞ → ℝ≥0∞) (hf : Measurable f) (hftop : f ⊤ = 0)
    (g : β → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω, f (Z ω) * g (Y' ω) ∂P =
      (∫⁻ ω, f (Z ω) ∂P) * ∫⁻ ω, g (Y ω) ∂P := by
  classical
  let cap : (ℝ≥0∞ → ℝ≥0∞) → (ℝ≥0∞ → ℝ≥0∞) :=
    fun φ x => if x = ⊤ then 0 else φ x
  let motive : (ℝ≥0∞ → ℝ≥0∞) → Prop := fun φ =>
    ∫⁻ ω, cap φ (Z ω) * g (Y' ω) ∂P =
      (∫⁻ ω, cap φ (Z ω) ∂P) * ∫⁻ ω, g (Y ω) ∂P
  have hmain : motive f := by
    refine @Measurable.ennreal_induction ℝ≥0∞ _ motive ?_ ?_ ?_ f hf
    · intro c S hS
      let C : Set ℝ≥0∞ := S ∩ {x | x ≠ ⊤}
      let A : Set Ω := Z ⁻¹' C
      have hC : MeasurableSet C := hS.inter (measurableSet_singleton ⊤).compl
      have hA : MeasurableSet A :=
        hC.preimage hZ
      have hAF : A ⊆ {ω | Z ω ≠ ⊤} := by
        intro ω hω
        exact hω.2
      have hleft : (fun ω => cap (S.indicator (fun _ => c)) (Z ω) * g (Y' ω)) =
          fun ω => A.indicator (fun _ => c) ω * g (Y' ω) := by
        funext ω
        by_cases hz : Z ω = ⊤
        · simp [cap, hz, A, C]
        · by_cases hs : Z ω ∈ S <;> simp [cap, hz, hs, A, C]
      have hweight : (fun ω => cap (S.indicator (fun _ => c)) (Z ω)) =
          A.indicator (fun _ => c) := by
        funext ω
        by_cases hz : Z ω = ⊤
        · simp [cap, hz, A, C]
        · by_cases hs : Z ω ∈ S <;> simp [cap, hz, hs, A, C]
      have hAfac := lintegral_event_factor_of_sets Y Y' hY hY' A hA
        (by simpa only [A, C, Set.preimage_inter] using hfactor C hC hAF)
        (fun y => c * g y) (measurable_const.mul hg)
      simp only [motive]
      rw [hleft, hweight]
      have hpoint : (fun ω => A.indicator (fun _ => c) ω * g (Y' ω)) =
          fun ω => A.indicator (fun _ => 1) ω * (c * g (Y' ω)) := by
        funext ω
        by_cases hω : ω ∈ A <;> simp [hω]
      calc
        ∫⁻ ω, A.indicator (fun _ => c) ω * g (Y' ω) ∂P =
            P A * (c * ∫⁻ ω, g (Y ω) ∂P) := by
              rw [show (fun ω => A.indicator (fun _ => c) ω * g (Y' ω)) =
                fun ω => A.indicator (fun _ => 1) ω * (c * g (Y' ω)) from hpoint]
              have hlin : ∫⁻ ω, c * g (Y ω) ∂P =
                  c * ∫⁻ ω, g (Y ω) ∂P :=
                lintegral_const_mul c (hg.comp hY)
              rw [hAfac]
              exact congrArg (fun z => P A * z) hlin
        _ = (∫⁻ ω, A.indicator (fun _ => c) ω ∂P) *
            ∫⁻ ω, g (Y ω) ∂P := by
              rw [lintegral_indicator hA]
              simp only [lintegral_const]
              have hmeasure : (P.restrict A) Set.univ = P A :=
                Measure.restrict_apply_univ A
              rw [hmeasure]
              ring
    · intro f₁ f₂ hdisj hf₁ hf₂ h₁ h₂
      have hcapAdd : cap (fun x => f₁ x + f₂ x) = fun x => cap f₁ x + cap f₂ x := by
        funext x
        by_cases hx : x = ⊤ <;> simp [cap, hx]
      simp only [motive]
      change ∫⁻ ω, cap (fun x => f₁ x + f₂ x) (Z ω) * g (Y' ω) ∂P =
        (∫⁻ ω, cap (fun x => f₁ x + f₂ x) (Z ω) ∂P) * ∫⁻ ω, g (Y ω) ∂P
      rw [hcapAdd]
      have hmeas : Measurable (fun ω => cap f₁ (Z ω) * g (Y' ω)) :=
        (Measurable.ite (measurableSet_singleton ⊤) measurable_const hf₁).comp hZ |>.mul
          (hg.comp hY')
      rw [show (fun ω => (cap f₁ (Z ω) + cap f₂ (Z ω)) * g (Y' ω)) =
          fun ω => cap f₁ (Z ω) * g (Y' ω) + cap f₂ (Z ω) * g (Y' ω) by
          funext ω
          exact add_mul _ _ _]
      rw [lintegral_add_left hmeas]
      have hmeasWeight : Measurable (fun ω => cap f₁ (Z ω)) :=
        (Measurable.ite (measurableSet_singleton ⊤) measurable_const hf₁).comp hZ
      rw [lintegral_add_left hmeasWeight, h₁, h₂, add_mul]
    · intro fs hfs hfsMono hfsInd
      have hcapSup : cap (fun x => ⨆ n, fs n x) = fun x => ⨆ n, cap (fs n) x := by
        funext x
        by_cases hx : x = ⊤ <;> simp [cap, hx]
      have hmeasWeight (n : ℕ) : Measurable (fun ω => cap (fs n) (Z ω)) :=
        (Measurable.ite (measurableSet_singleton ⊤) measurable_const (hfs n)).comp hZ
      have hmonoWeight : Monotone fun n ω => cap (fs n) (Z ω) := by
        intro n m hnm ω
        by_cases hx : Z ω = ⊤ <;> simp [cap, hx, hfsMono hnm (Z ω)]
      have hmeasG : Measurable (fun ω => g (Y' ω)) := hg.comp hY'
      have hleftSup : (fun ω => cap (fun x => ⨆ n, fs n x) (Z ω) * g (Y' ω)) =
          fun ω => ⨆ n, cap (fs n) (Z ω) * g (Y' ω) := by
        funext ω
        calc
          _ = g (Y' ω) * (⨆ n, cap (fs n) (Z ω)) := by rw [hcapSup]; exact mul_comm _ _
          _ = ⨆ n, g (Y' ω) * cap (fs n) (Z ω) := ENNReal.mul_iSup _ _
          _ = _ := by congr 1; funext n; exact mul_comm _ _
      have hlinLeft : ∫⁻ ω, (⨆ n, cap (fs n) (Z ω) * g (Y' ω)) ∂P =
          ⨆ n, ∫⁻ ω, cap (fs n) (Z ω) * g (Y' ω) ∂P :=
        lintegral_iSup (fun n => (hmeasWeight n).mul hmeasG) (by
          intro n m hnm ω
          exact mul_le_mul_of_nonneg_right (hmonoWeight hnm ω) (by positivity))
      simp only [motive]
      rw [hleftSup, hlinLeft]
      rw [hcapSup, lintegral_iSup hmeasWeight hmonoWeight]
      have hprod : (⨆ n, ∫⁻ ω, cap (fs n) (Z ω) ∂P) *
          ∫⁻ ω, g (Y ω) ∂P =
            ⨆ n, (∫⁻ ω, cap (fs n) (Z ω) ∂P) * ∫⁻ ω, g (Y ω) ∂P := by
        calc
          _ = (∫⁻ ω, g (Y ω) ∂P) *
              (⨆ n, ∫⁻ ω, cap (fs n) (Z ω) ∂P) := mul_comm _ _
          _ = ⨆ n, (∫⁻ ω, g (Y ω) ∂P) *
              (∫⁻ ω, cap (fs n) (Z ω) ∂P) := ENNReal.mul_iSup _ _
          _ = _ := by
            congr 1
            funext n
            exact mul_comm _ _
      rw [hprod]
      have hterm (n : ℕ) : ∫⁻ ω, cap (fs n) (Z ω) * g (Y' ω) ∂P =
          (∫⁻ ω, cap (fs n) (Z ω) ∂P) * ∫⁻ ω, g (Y ω) ∂P := by
        simpa only [motive] using hfsInd n
      simp_rw [hterm]
  have hcapf : cap f = f := by
    funext x
    change (if x = ⊤ then 0 else f x) = f x
    by_cases hx : x = ⊤ <;> simp [hx, hftop]
  dsimp only [motive] at hmain
  rw [hcapf] at hmain
  exact hmain
theorem lintegral_exp_mul_Ioi_ofReal {a c : ℝ} (ha : a < 0) :
    ∫⁻ x in Set.Ioi c, ENNReal.ofReal (Real.exp (a * x)) ∂(volume : Measure ℝ) =
      ENNReal.ofReal (-Real.exp (a * c) / a) := by
  have hi : Integrable (fun x : ℝ => Real.exp (a * x))
      ((volume : Measure ℝ).restrict (Set.Ioi c)) :=
    integrableOn_exp_mul_Ioi ha c
  have hnonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioi c)]
      (fun x : ℝ => Real.exp (a * x)) := by
    filter_upwards [] with x
    exact le_of_lt (Real.exp_pos _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnonneg, integral_exp_mul_Ioi ha c]

theorem measurableEmbedding_nnreal_toReal :
    MeasurableEmbedding (NNReal.toReal : ℝ≥0 → ℝ) := by
  have hrange : Set.range (NNReal.toReal : ℝ≥0 → ℝ) = Set.Ici 0 := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.val_nonneg
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  exact MeasurableEmbedding.of_measurable_inverse
    measurable_coe_nnreal_real (by rw [hrange]; exact measurableSet_Ici)
    measurable_real_toNNReal (by intro x; simp)

theorem lintegral_exp_mul_lebesgueNNReal {a : ℝ} (ha : a < 0) :
    ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (a * (s : ℝ))) ∂lebesgueNNRealM =
      ENNReal.ofReal (-1 / a) := by
  have he : MeasurableEmbedding (NNReal.toReal : ℝ≥0 → ℝ) :=
    measurableEmbedding_nnreal_toReal
  have hmap : lebesgueNNRealM.map NNReal.toReal =
      (volume : Measure ℝ).restrict (Set.Ici 0) := by
    rw [lebesgueNNRealM, he.map_comap]
    congr 1
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact s.val_nonneg
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hnonneg : (Set.Ici (0 : ℝ)) =ᵐ[volume] Set.Ioi 0 := by
    exact (Ioi_ae_eq_Ici (μ := (volume : Measure ℝ)) (a := 0)).symm
  have hf : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (a * x))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  calc
    ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (a * (s : ℝ))) ∂lebesgueNNRealM =
        ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (a * x)) ∂lebesgueNNRealM.map NNReal.toReal :=
          (lintegral_map hf he.measurable).symm
    _ = ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (a * x))
          ∂(volume : Measure ℝ).restrict (Set.Ici 0) := by rw [hmap]
    _ = ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (a * x))
          ∂(volume : Measure ℝ).restrict (Set.Ioi 0) := by
            rw [Measure.restrict_congr_set hnonneg]
    _ = ENNReal.ofReal (-1 / a) := by
          simpa using lintegral_exp_mul_Ioi_ofReal (a := a) (c := 0) ha

theorem lintegral_ennreal_rpow_lebesgueNNReal {x : ℝ≥0∞}
    (hx0 : 0 < x) (hxtop : x ≠ ⊤) (hx1 : x < 1) :
    ∫⁻ s : ℝ≥0, x ^ (s : ℝ) ∂lebesgueNNRealM =
      ENNReal.ofReal (-1 / Real.log x.toReal) := by
  have hxReal : 0 < x.toReal := ENNReal.toReal_pos hx0.ne' hxtop
  have hrate : Real.log x.toReal < 0 := by
    apply Real.log_neg hxReal
    exact (ENNReal.toReal_lt_toReal hxtop ENNReal.one_ne_top).2 hx1
  have hpoint (s : ℝ≥0) : x ^ (s : ℝ) =
      ENNReal.ofReal (Real.exp (Real.log x.toReal * (s : ℝ))) := by
    have htop : x ^ (s : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero hx0.ne' hxtop
    apply (ENNReal.toReal_eq_toReal_iff' htop ENNReal.ofReal_ne_top).1
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _)),
      Real.rpow_def_of_pos hxReal]
  rw [lintegral_congr fun s => hpoint s]
  simpa only [neg_div, one_mul] using
    lintegral_exp_mul_lebesgueNNReal (a := Real.log x.toReal) hrate

theorem lintegral_ennreal_rpow_lebesgueNNReal_of_le_one {x : ℝ≥0∞}
    (hx0 : 0 < x) (hxtop : x ≠ ⊤) (hxle : x ≤ 1) :
    ∫⁻ s : ℝ≥0, x ^ (s : ℝ) ∂lebesgueNNRealM =
      1 / ENNReal.ofReal (-Real.log x.toReal) := by
  by_cases hxlt : x < 1
  · rw [lintegral_ennreal_rpow_lebesgueNNReal hx0 hxtop hxlt]
    have hlog : 0 < -Real.log x.toReal := neg_pos.mpr (Real.log_neg
      (ENNReal.toReal_pos hx0.ne' hxtop)
      ((ENNReal.toReal_lt_toReal hxtop ENNReal.one_ne_top).2 hxlt))
    rw [show -1 / Real.log x.toReal = (-Real.log x.toReal)⁻¹ by field_simp,
      ENNReal.ofReal_inv_of_pos hlog]
    simp [one_div]
  · have hxone : x = 1 := le_antisymm hxle (le_of_not_gt hxlt)
    subst x
    have hmass : lebesgueNNRealM Set.univ = ⊤ := by
      have he := measurableEmbedding_nnreal_toReal
      have hmap : lebesgueNNRealM.map NNReal.toReal =
          (volume : Measure ℝ).restrict (Set.Ici 0) := by
        rw [lebesgueNNRealM, he.map_comap]
        congr 1
        ext y
        constructor
        · rintro ⟨s, rfl⟩
          exact s.val_nonneg
        · intro hy
          exact ⟨⟨y, hy⟩, rfl⟩
      have htotal := congrArg (fun μ : Measure ℝ => μ Set.univ) hmap
      simpa [he.map_apply, Real.volume_Ici] using htotal
    simp [lintegral_const, hmass]

end LISPowerLaw.Proofs.Subordinator

end
