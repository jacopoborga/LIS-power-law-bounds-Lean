module

public import LISPowerLaw.Proofs.P2Mirror.Defs
public import LISPowerLaw.Proofs.Subordinator.KilledMarkovPathFactor
public import LISPowerLaw.Proofs.Subordinator.KilledMarkovPathMeasurable
public import LISPowerLaw.Proofs.Subordinator.KilledMarkovFirstMoment
public import LISPowerLaw.Proofs.Subordinator.KilledMarkovHigherMoment
public import LISPowerLaw.Proofs.Subordinator.KilledMarkovPowerIdentity

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem killedMarkov_moment_antitone
    (X : ℝ≥0 → Ω → ℝ≥0∞)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0 ∧ Monotone fun t => X t ω)
    (j : ℕ) :
    Antitone (fun t : ℝ≥0 => ∫⁻ ω, halfExp (X t ω) ^ j ∂P) := by
  intro s t hst
  apply lintegral_mono_ae
  filter_upwards [hX0] with ω hω
  exact pow_le_pow_left (halfExp_antitone (hω.2 hst)) j

theorem killedMarkov_moment_at_zero [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ≥0∞)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0 ∧ Monotone fun t => X t ω)
    (j : ℕ) : ∫⁻ ω, halfExp (X 0 ω) ^ j ∂P = 1 := by
  calc
    ∫⁻ ω, halfExp (X 0 ω) ^ j ∂P = ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hX0] with ω hω
      simp [hω.1, halfExp]
    _ = 1 := by simp
theorem killedMarkov_moment_le_one [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ≥0∞) (t : ℝ≥0) (j : ℕ) :
    ∫⁻ ω, halfExp (X t ω) ^ j ∂P ≤ 1 := by
  calc
    ∫⁻ ω, halfExp (X t ω) ^ j ∂P ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := by
      apply lintegral_mono
      intro ω
      exact pow_le_one₀ (by positivity : 0 ≤ halfExp (X t ω)) (halfExp_le_one _)
    _ = 1 := by simp
theorem halfExp_increment_ae_of_monotone {X X' : ℝ≥0 → Ω → ℝ≥0∞}
    (u v : ℝ≥0)
    (hmono : ∀ᵐ ω ∂P, Monotone fun t => X t ω)
    (hpath : ∀ᵐ ω ∂P, X u ω ≠ ⊤ → ∀ v, X (u + v) ω = X u ω + X' v ω) :
    ∀ᵐ ω ∂P,
      halfExp (X (u + v) ω) = halfExp (X u ω) * halfExp (X' v ω) := by
  filter_upwards [hmono, hpath] with ω hωm hωp
  by_cases hu : X u ω = ⊤
  · have huv : X (u + v) ω = ⊤ := by
      have huvle : u ≤ u + v := le_add_of_nonneg_right (by positivity : 0 ≤ v)
      have hle : (⊤ : ℝ≥0∞) ≤ X (u + v) ω := by
        simpa [hu] using hωm huvle
      exact top_unique hle
    simp [halfExp, hu, huv]
  · rw [hωp hu v, halfExp_add]

theorem halfExp_pow_increment_ae_of_monotone {X X' : ℝ≥0 → Ω → ℝ≥0∞}
    (u v : ℝ≥0) (j : ℕ)
    (hmono : ∀ᵐ ω ∂P, Monotone fun t => X t ω)
    (hpath : ∀ᵐ ω ∂P, X u ω ≠ ⊤ → ∀ v, X (u + v) ω = X u ω + X' v ω) :
    ∀ᵐ ω ∂P,
      halfExp (X (u + v) ω) ^ j = halfExp (X u ω) ^ j * halfExp (X' v ω) ^ j := by
  filter_upwards [halfExp_increment_ae_of_monotone u v hmono hpath] with ω hω
  rw [hω, mul_pow]
theorem markov_future_event_factor {X X' : ℝ≥0 → Ω → ℝ≥0∞}
    (u v : ℝ≥0)
    (hfactor : ∀ A : Set Ω,
      MeasurableSet[MeasurableSpace.comap (fun ω (r : Set.Iic u) => X r ω) inferInstance] A →
      A ⊆ {ω | X u ω ≠ ⊤} → ∀ B : Set (ℝ≥0 → ℝ≥0∞), MeasurableSet B →
        P (A ∩ (fun ω t => X' t ω) ⁻¹' B) =
          P A * P ((fun ω t => X t ω) ⁻¹' B))
    (A : Set Ω)
    (hA : MeasurableSet[MeasurableSpace.comap (fun ω (r : Set.Iic u) => X r ω) inferInstance] A)
    (hAF : A ⊆ {ω | X u ω ≠ ⊤})
    (S : Set ℝ≥0∞) (hS : MeasurableSet S) :
    P (A ∩ {ω | X' v ω ∈ S}) = P A * P {ω | X v ω ∈ S} := by
  let ev : (ℝ≥0 → ℝ≥0∞) → ℝ≥0∞ := fun x => x v
  let B : Set (ℝ≥0 → ℝ≥0∞) := ev ⁻¹' S
  have hev : Measurable ev := measurable_pi_apply v
  have hB : MeasurableSet B := hS.preimage hev
  have hraw := hfactor A hA hAF B hB
  exact hraw

theorem lintegral_future_factor_of_event_factor {β : Type*} [MeasurableSpace β]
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
          (B.indicator (fun _ => c) (Y' ω))) =
          (A ∩ Y' ⁻¹' B).indicator (fun _ => c) := by
        funext ω
        by_cases hωA : ω ∈ A <;> by_cases hωB : Y' ω ∈ B <;>
          simp [hωA, hωB]
      simp only [motive]
      rw [show (fun ω => A.indicator (fun _ => 1) ω *
          (Set.indicator B (fun _ => c) (Y' ω))) =
            (A ∩ Y' ⁻¹' B).indicator (fun _ => c) from hleft]
      have hCint : ∫⁻ ω, (A ∩ Y' ⁻¹' B).indicator (fun _ => c) ω ∂P =
          c * P (A ∩ Y' ⁻¹' B) := by
        rw [lintegral_indicator hC]
        simp
      have hYB : MeasurableSet (Y ⁻¹' B) := hB.preimage hY
      have hR : ∫⁻ ω, B.indicator (fun _ => c) (Y ω) ∂P =
          c * P (Y ⁻¹' B) := by
        have hpoint : (fun ω => B.indicator (fun _ => c) (Y ω)) =
            (Y ⁻¹' B).indicator (fun _ => c) := by
          funext ω
          simp [Set.indicator, Set.mem_preimage]
        rw [hpoint, lintegral_indicator hYB]
        simp
      rw [hCint, hfactor B hB, hR]
      ring
    · intro g₁ g₂ hdisj hg₁ hg₂ h₁ h₂
      have hleft₁ : ∫⁻ ω, A.indicator (fun _ => 1) ω * g₁ (Y' ω) ∂P =
          P A * ∫⁻ ω, g₁ (Y ω) ∂P := h₁
      have hleft₂ : ∫⁻ ω, A.indicator (fun _ => 1) ω * g₂ (Y' ω) ∂P =
          P A * ∫⁻ ω, g₂ (Y ω) ∂P := h₂
      have hmeas₁ : Measurable (fun ω => A.indicator (fun _ => 1) ω * g₁ (Y' ω)) :=
        (measurable_const.indicator hA).mul (hg₁.comp hY')
      simp only [motive]
      simp_rw [Pi.add_apply, mul_add]
      rw [lintegral_add_left hmeas₁]
      have hsum : ∫⁻ ω, g₁ (Y ω) + g₂ (Y ω) ∂P =
          (∫⁻ ω, g₁ (Y ω) ∂P) + ∫⁻ ω, g₂ (Y ω) ∂P :=
        lintegral_add_left (hg₁.comp hY) _
      rw [hsum, mul_add, hleft₁, hleft₂]
    · intro gs hgs hgs_mono hgs_ind
      have hmeas_left (n : ℕ) : Measurable
          (fun ω => A.indicator (fun _ => 1) ω * gs n (Y' ω)) :=
        (measurable_const.indicator hA).mul ((hgs n).comp hY')
      have hmeas_right (n : ℕ) : Measurable (fun ω => gs n (Y ω)) :=
        (hgs n).comp hY
      have hmono_left : Monotone fun n ω =>
          A.indicator (fun _ => 1) ω * gs n (Y' ω) := by
        intro n m hnm ω
        exact mul_le_mul_of_nonneg_left (hgs_mono hnm (Y' ω)) (by positivity)
      have hmono_right : Monotone fun n ω => gs n (Y ω) := by
        intro n m hnm ω
        exact hgs_mono hnm (Y ω)
      simp only [motive]
      simp_rw [ENNReal.mul_iSup]
      rw [lintegral_iSup hmeas_left hmono_left,
        lintegral_iSup hmeas_right hmono_right]
      rw [ENNReal.mul_iSup]
      simp only [motive] at hgs_ind
      simp_rw [hgs_ind]
  exact hmain

theorem killedMarkov_event_moment_factor {X X' : ℝ≥0 → Ω → ℝ≥0∞}
    (u v : ℝ≥0) (j : ℕ)
    (hXm : ∀ t, Measurable (X t)) (hX'm : ∀ t, Measurable (X' t))
    (hfactor : ∀ A : Set Ω,
      MeasurableSet[MeasurableSpace.comap (fun ω (r : Set.Iic u) => X r ω) inferInstance] A →
      A ⊆ {ω | X u ω ≠ ⊤} → ∀ B : Set (ℝ≥0 → ℝ≥0∞), MeasurableSet B →
        P (A ∩ (fun ω t => X' t ω) ⁻¹' B) =
          P A * P ((fun ω t => X t ω) ⁻¹' B))
    (A : Set Ω)
    (hA : MeasurableSet[MeasurableSpace.comap (fun ω (r : Set.Iic u) => X r ω) inferInstance] A)
    (hAF : A ⊆ {ω | X u ω ≠ ⊤}) :
    ∫⁻ ω, A.indicator (fun _ => 1) ω * halfExp (X' v ω) ^ j ∂P =
      P A * ∫⁻ ω, halfExp (X v ω) ^ j ∂P := by
  have hPast : Measurable (fun ω (r : Set.Iic u) => X r ω) :=
    measurable_pi_iff.2 fun r => hXm r.1
  have hA' : MeasurableSet A := by
    rcases (MeasurableSpace.measurableSet_comap).1 hA with ⟨C, hC, hEq⟩
    rw [← hEq]
    exact hC.preimage hPast
  apply lintegral_future_factor_of_event_factor (X v) (X' v) (hXm v) (hX'm v) A
    hA' (markov_future_event_factor u v hfactor A hA hAF)
    (fun x => halfExp x ^ j) ((halfExp_measurable.pow_const j))

theorem killedMarkov_weighted_future_factor {X X' : ℝ≥0 → Ω → ℝ≥0∞}
    (u v : ℝ≥0) (j : ℕ)
    (hXm : ∀ t, Measurable (X t)) (hX'm : ∀ t, Measurable (X' t))
    (hfactor : ∀ A : Set Ω,
      MeasurableSet[MeasurableSpace.comap (fun ω (r : Set.Iic u) => X r ω) inferInstance] A →
      A ⊆ {ω | X u ω ≠ ⊤} → ∀ B : Set (ℝ≥0 → ℝ≥0∞), MeasurableSet B →
        P (A ∩ (fun ω t => X' t ω) ⁻¹' B) =
          P A * P ((fun ω t => X t ω) ⁻¹' B))
    (f : ℝ≥0∞ → ℝ≥0∞) (hf : Measurable f) (hftop : f ⊤ = 0) :
    ∫⁻ ω, f (X u ω) * halfExp (X' v ω) ^ j ∂P =
      (∫⁻ ω, f (X u ω) ∂P) * ∫⁻ ω, halfExp (X v ω) ^ j ∂P := by
  let cap : (ℝ≥0∞ → ℝ≥0∞) → (ℝ≥0∞ → ℝ≥0∞) := fun g x => if x = ⊤ then 0 else g x
  let motive : (ℝ≥0∞ → ℝ≥0∞) → Prop := fun g =>
    ∫⁻ ω, cap g (X u ω) * halfExp (X' v ω) ^ j ∂P =
      (∫⁻ ω, cap g (X u ω) ∂P) * ∫⁻ ω, halfExp (X v ω) ^ j ∂P
  have hmain : motive f := by
    refine @Measurable.ennreal_induction ℝ≥0∞ _ motive ?_ ?_ ?_ f hf
    · intro c S hS
      let C : Set ℝ≥0∞ := S ∩ {x | x ≠ ⊤}
      let A : Set Ω := {ω | X u ω ∈ C}
      have hC : MeasurableSet C := hS.inter (measurableSet_singleton ⊤).compl
      have hCyl : MeasurableSet {p : Set.Iic u → ℝ≥0∞ |
          p ⟨u, le_rfl⟩ ∈ C} :=
        hC.preimage (measurable_pi_apply (⟨u, le_rfl⟩ : Set.Iic u))
      have hA : MeasurableSet[MeasurableSpace.comap
          (fun ω (r : Set.Iic u) => X r ω)
          (inferInstance : MeasurableSpace (Set.Iic u → ℝ≥0∞))] A := by
        change ∃ D : Set (Set.Iic u → ℝ≥0∞), MeasurableSet D ∧
          (fun ω (r : Set.Iic u) => X r ω) ⁻¹' D = A
        exact ⟨{p : Set.Iic u → ℝ≥0∞ | p ⟨u, le_rfl⟩ ∈ C}, hCyl, by
          ext ω
          rfl⟩
      have hAF : A ⊆ {ω | X u ω ≠ ⊤} := by
        intro ω hω
        exact hω.2
      have hPast : Measurable (fun ω (r : Set.Iic u) => X r ω) :=
        measurable_pi_iff.2 fun r => hXm r.1
      have hAmeas : MeasurableSet A := by
        rcases (MeasurableSpace.measurableSet_comap).1 hA with ⟨D, hD, hEq⟩
        rw [← hEq]
        exact hD.preimage hPast
      have hEv : ∫⁻ ω, A.indicator (fun _ => 1) ω *
          halfExp (X' v ω) ^ j ∂P =
          P A * ∫⁻ ω, halfExp (X v ω) ^ j ∂P :=
        killedMarkov_event_moment_factor u v j hXm hX'm hfactor A hA hAF
      have hweight : (fun ω => cap (S.indicator (fun _ => c)) (X u ω)) =
          A.indicator (fun _ => c) := by
        funext ω
        by_cases hSω : X u ω ∈ S <;> by_cases htop : X u ω = ⊤ <;>
          simp [cap, A, C, Set.indicator, hSω, htop]
      have hbaseleft : (fun ω => A.indicator (fun _ => c) ω *
          halfExp (X' v ω) ^ j) = fun ω =>
            c * (A.indicator (fun _ => 1) ω * halfExp (X' v ω) ^ j) := by
        funext ω
        by_cases hω : ω ∈ A <;> simp [hω, Set.indicator]
      have hbaseint : ∫⁻ ω, A.indicator (fun _ => c) ω *
          halfExp (X' v ω) ^ j ∂P = c * (P A *
            ∫⁻ ω, halfExp (X v ω) ^ j ∂P) := by
        rw [hbaseleft, lintegral_const_mul c]
        · rw [hEv]
        · exact ((measurable_const.indicator hAmeas).mul
            ((halfExp_measurable.pow_const j).comp (hX'm v)))
      have hbaseweight : ∫⁻ ω, A.indicator (fun _ => c) ω ∂P = c * P A := by
        rw [lintegral_indicator hAmeas]
        simp
      simp only [motive]
      have hpoint : (fun ω => cap (S.indicator (fun _ => c)) (X u ω) *
          halfExp (X' v ω) ^ j) = fun ω => A.indicator (fun _ => c) ω *
            halfExp (X' v ω) ^ j := by
          funext ω
          exact congrArg (fun z => z * halfExp (X' v ω) ^ j) (congrFun hweight ω)
      rw [hpoint, hweight, hbaseint, hbaseweight]
      ring
    · intro f₁ f₂ _hfdisj hf₁ hf₂ h₁ h₂
      have hcap_add : cap (fun x => f₁ x + f₂ x) = fun x => cap f₁ x + cap f₂ x := by
        funext x
        by_cases hx : x = ⊤ <;> simp [cap, hx]
      simp only [motive]
      change ∫⁻ ω, cap (fun x => f₁ x + f₂ x) (X u ω) * halfExp (X' v ω) ^ j ∂P =
        (∫⁻ ω, cap (fun x => f₁ x + f₂ x) (X u ω) ∂P) *
          ∫⁻ ω, halfExp (X v ω) ^ j ∂P
      rw [hcap_add]
      have hm₁ : Measurable (fun ω => cap f₁ (X u ω) * halfExp (X' v ω) ^ j) :=
        ((Measurable.ite (measurableSet_singleton ⊤) measurable_const hf₁).comp (hXm u)).mul
          ((halfExp_measurable.pow_const j).comp (hX'm v))
      rw [show (fun ω => (cap f₁ (X u ω) + cap f₂ (X u ω)) *
          halfExp (X' v ω) ^ j) = fun ω => cap f₁ (X u ω) * halfExp (X' v ω) ^ j +
            cap f₂ (X u ω) * halfExp (X' v ω) ^ j by
          funext ω
          exact add_mul _ _ _]
      rw [lintegral_add_left hm₁]
      have hmweight₁ : Measurable (fun ω => cap f₁ (X u ω)) :=
        (Measurable.ite (measurableSet_singleton ⊤) measurable_const hf₁).comp (hXm u)
      rw [lintegral_add_left hmweight₁, h₁, h₂, add_mul]
    · intro fs hfs hmono hfs_ind
      have hcap_iSup : cap (fun x => ⨆ n, fs n x) = fun x => ⨆ n, cap (fs n) x := by
        funext x
        by_cases hx : x = ⊤ <;> simp [cap, hx]
      have hmeas_weight (n : ℕ) : Measurable (fun ω => cap (fs n) (X u ω)) :=
        (Measurable.ite (measurableSet_singleton ⊤) measurable_const (hfs n)).comp (hXm u)
      have hmono_weight : Monotone fun n ω => cap (fs n) (X u ω) := by
        intro n m hnm ω
        by_cases hx : X u ω = ⊤ <;> simp [cap, hx, hmono hnm (X u ω)]
      have hQ : Measurable (fun ω => halfExp (X' v ω) ^ j) :=
        (halfExp_measurable.pow_const j).comp (hX'm v)
      have hleft_comm : (fun ω => (⨆ n, cap (fs n) (X u ω)) *
          halfExp (X' v ω) ^ j) = fun ω =>
            halfExp (X' v ω) ^ j * (⨆ n, cap (fs n) (X u ω)) := by
        funext ω
        exact mul_comm _ _
      have hleft_iSup : (fun ω => halfExp (X' v ω) ^ j *
          (⨆ n, cap (fs n) (X u ω))) = fun ω =>
            ⨆ n, halfExp (X' v ω) ^ j * cap (fs n) (X u ω) := by
        funext ω
        exact ENNReal.mul_iSup _ _
      have hlin_left : ∫⁻ ω, (⨆ n, halfExp (X' v ω) ^ j *
          cap (fs n) (X u ω)) ∂P = ⨆ n, ∫⁻ ω,
            halfExp (X' v ω) ^ j * cap (fs n) (X u ω) ∂P :=
        lintegral_iSup (fun n => hQ.mul (hmeas_weight n))
          (by
            intro n m hnm ω
            apply mul_le_mul_of_nonneg_left
            · exact hmono_weight hnm ω
            · positivity)
      have hlin_weight : ∫⁻ ω, (⨆ n, cap (fs n) (X u ω)) ∂P =
          ⨆ n, ∫⁻ ω, cap (fs n) (X u ω) ∂P :=
        lintegral_iSup hmeas_weight hmono_weight
      simp only [motive]
      change ∫⁻ ω, cap (fun x => ⨆ n, fs n x) (X u ω) * halfExp (X' v ω) ^ j ∂P =
        (∫⁻ ω, cap (fun x => ⨆ n, fs n x) (X u ω) ∂P) *
          ∫⁻ ω, halfExp (X v ω) ^ j ∂P
      rw [hcap_iSup, hleft_comm, hleft_iSup, hlin_left, hlin_weight]
      have hprod : (⨆ n, ∫⁻ ω, cap (fs n) (X u ω) ∂P) *
          ∫⁻ ω, halfExp (X v ω) ^ j ∂P =
            ⨆ n, (∫⁻ ω, cap (fs n) (X u ω) ∂P) *
              ∫⁻ ω, halfExp (X v ω) ^ j ∂P := by
        calc
          _ = (∫⁻ ω, halfExp (X v ω) ^ j ∂P) *
              (⨆ n, ∫⁻ ω, cap (fs n) (X u ω) ∂P) := mul_comm _ _
          _ = ⨆ n, (∫⁻ ω, halfExp (X v ω) ^ j ∂P) *
              (∫⁻ ω, cap (fs n) (X u ω) ∂P) := ENNReal.mul_iSup _ _
          _ = ⨆ n, (∫⁻ ω, cap (fs n) (X u ω) ∂P) *
              ∫⁻ ω, halfExp (X v ω) ^ j ∂P := by
            congr 1
            funext n
            exact mul_comm _ _
      rw [hprod]
      have hterm (n : ℕ) : ∫⁻ ω, halfExp (X' v ω) ^ j *
          cap (fs n) (X u ω) ∂P =
            (∫⁻ ω, cap (fs n) (X u ω) ∂P) *
              ∫⁻ ω, halfExp (X v ω) ^ j ∂P := by
        calc
          _ = ∫⁻ ω, cap (fs n) (X u ω) * halfExp (X' v ω) ^ j ∂P := by
            congr 1
            funext ω
            exact mul_comm _ _
          _ = _ := by simpa only [motive] using hfs_ind n
      simp_rw [hterm]
  have hcapf : cap f = f := by
    funext x
    change (if x = ⊤ then 0 else f x) = f x
    by_cases hx : x = ⊤ <;> simp [hx, hftop]
  dsimp only [motive] at hmain
  rw [hcapf] at hmain
  exact hmain

theorem killedMarkov_moment_mul [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ≥0∞) (hXm : ∀ t, Measurable (X t))
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0 ∧ Monotone fun t => X t ω)
    (hmarkov : ∀ u : ℝ≥0, ∃ X' : ℝ≥0 → Ω → ℝ≥0∞, (∀ t, Measurable (X' t)) ∧
      (∀ A : Set Ω,
        MeasurableSet[MeasurableSpace.comap (fun ω (r : Set.Iic u) => X r ω) inferInstance] A →
        A ⊆ {ω | X u ω ≠ ⊤} → ∀ B : Set (ℝ≥0 → ℝ≥0∞), MeasurableSet B →
          P (A ∩ (fun ω t => X' t ω) ⁻¹' B) = P A * P ((fun ω t => X t ω) ⁻¹' B)) ∧
      ∀ᵐ ω ∂P, X u ω ≠ ⊤ → ∀ v, X (u + v) ω = X u ω + X' v ω)
    (j : ℕ) (u v : ℝ≥0) :
    ∫⁻ ω, halfExp (X (u + v) ω) ^ j ∂P =
      (∫⁻ ω, halfExp (X u ω) ^ j ∂P) *
        ∫⁻ ω, halfExp (X v ω) ^ j ∂P := by
  cases j with
  | zero => simp
  | succ j =>
    obtain ⟨X', hX'm, hfactor, hinc⟩ := hmarkov u
    have hmono : ∀ᵐ ω ∂P, Monotone fun t => X t ω := by
      filter_upwards [hX0] with ω hω
      exact hω.2
    have hpower := halfExp_pow_increment_ae_of_monotone u v (j + 1) hmono hinc
    calc
      ∫⁻ ω, halfExp (X (u + v) ω) ^ (j + 1) ∂P =
          ∫⁻ ω, halfExp (X u ω) ^ (j + 1) * halfExp (X' v ω) ^ (j + 1) ∂P := by
        apply lintegral_congr_ae
        exact hpower
      _ = (∫⁻ ω, halfExp (X u ω) ^ (j + 1) ∂P) *
          ∫⁻ ω, halfExp (X v ω) ^ (j + 1) ∂P :=
        killedMarkov_weighted_future_factor u v (j + 1) hXm hX'm hfactor
          (fun x => halfExp x ^ (j + 1))
          (halfExp_measurable.pow_const (j + 1)) (by simp [halfExp])

theorem killedMarkov_moment_nat [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ≥0∞) (hXm : ∀ t, Measurable (X t))
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0 ∧ Monotone fun t => X t ω)
    (hmarkov : ∀ u : ℝ≥0, ∃ X' : ℝ≥0 → Ω → ℝ≥0∞, (∀ t, Measurable (X' t)) ∧
      (∀ A : Set Ω,
        MeasurableSet[MeasurableSpace.comap (fun ω (r : Set.Iic u) => X r ω) inferInstance] A →
        A ⊆ {ω | X u ω ≠ ⊤} → ∀ B : Set (ℝ≥0 → ℝ≥0∞), MeasurableSet B →
          P (A ∩ (fun ω t => X' t ω) ⁻¹' B) = P A * P ((fun ω t => X t ω) ⁻¹' B)) ∧
      ∀ᵐ ω ∂P, X u ω ≠ ⊤ → ∀ v, X (u + v) ω = X u ω + X' v ω)
    (j n : ℕ) :
    ∫⁻ ω, halfExp (X (n : ℝ≥0) ω) ^ j ∂P =
      (∫⁻ ω, halfExp (X 1 ω) ^ j ∂P) ^ n := by
  let m : ℝ≥0 → ℝ≥0∞ := fun t => ∫⁻ ω, halfExp (X t ω) ^ j ∂P
  have hm0 : m 0 = 1 := killedMarkov_moment_at_zero X hX0 j
  have hmmul : ∀ u v, m (u + v) = m u * m v := by
    intro u v
    exact killedMarkov_moment_mul X hXm hX0 hmarkov j u v
  induction n with
  | zero => simpa [m] using hm0
  | succ n ih =>
    have hcast : ((n + 1 : ℕ) : ℝ≥0) = (n : ℝ≥0) + 1 := by norm_num
    calc
      m ((n + 1 : ℕ) : ℝ≥0) = m ((n : ℝ≥0) + 1) := by rw [hcast]
      _ = m (n : ℝ≥0) * m 1 := hmmul _ _
      _ = (m 1) ^ n * m 1 := by simpa [m] using congrArg (fun z => z * m 1) ih
      _ = (m 1) ^ (n + 1) := by rw [pow_succ]

theorem killedMarkov_moment_pos [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ≥0∞) (hXm : ∀ t, Measurable (X t))
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0 ∧ Monotone fun t => X t ω)
    (hmarkov : ∀ u : ℝ≥0, ∃ X' : ℝ≥0 → Ω → ℝ≥0∞, (∀ t, Measurable (X' t)) ∧
      (∀ A : Set Ω,
        MeasurableSet[MeasurableSpace.comap (fun ω (r : Set.Iic u) => X r ω) inferInstance] A →
        A ⊆ {ω | X u ω ≠ ⊤} → ∀ B : Set (ℝ≥0 → ℝ≥0∞), MeasurableSet B →
          P (A ∩ (fun ω t => X' t ω) ⁻¹' B) = P A * P ((fun ω t => X t ω) ⁻¹' B)) ∧
      ∀ᵐ ω ∂P, X u ω ≠ ⊤ → ∀ v, X (u + v) ω = X u ω + X' v ω)
    (j : ℕ) (hpos : 0 < ∫⁻ ω, halfExp (X 1 ω) ^ j ∂P) (t : ℝ≥0) :
    0 < ∫⁻ ω, halfExp (X t ω) ^ j ∂P := by
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have hanti := killedMarkov_moment_antitone X hX0 j
  have hle : ∫⁻ ω, halfExp (X (n : ℝ≥0) ω) ^ j ∂P ≤
      ∫⁻ ω, halfExp (X t ω) ^ j ∂P := hanti hn
  rw [killedMarkov_moment_nat X hXm hX0 hmarkov j n] at hle
  exact lt_of_lt_of_le (ENNReal.pow_pos hpos n) hle

theorem killedMarkov_negLog_moment_add [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ≥0∞) (hXm : ∀ t, Measurable (X t))
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0 ∧ Monotone fun t => X t ω)
    (hmarkov : ∀ u : ℝ≥0, ∃ X' : ℝ≥0 → Ω → ℝ≥0∞, (∀ t, Measurable (X' t)) ∧
      (∀ A : Set Ω,
        MeasurableSet[MeasurableSpace.comap (fun ω (r : Set.Iic u) => X r ω) inferInstance] A →
        A ⊆ {ω | X u ω ≠ ⊤} → ∀ B : Set (ℝ≥0 → ℝ≥0∞), MeasurableSet B →
          P (A ∩ (fun ω t => X' t ω) ⁻¹' B) = P A * P ((fun ω t => X t ω) ⁻¹' B)) ∧
      ∀ᵐ ω ∂P, X u ω ≠ ⊤ → ∀ v, X (u + v) ω = X u ω + X' v ω)
    (j : ℕ) (hpos : 0 < ∫⁻ ω, halfExp (X 1 ω) ^ j ∂P) (u v : ℝ≥0) :
    -Real.log (∫⁻ ω, halfExp (X (u + v) ω) ^ j ∂P).toReal =
      -Real.log (∫⁻ ω, halfExp (X u ω) ^ j ∂P).toReal +
        -Real.log (∫⁻ ω, halfExp (X v ω) ^ j ∂P).toReal := by
  have hu : 0 < ∫⁻ ω, halfExp (X u ω) ^ j ∂P :=
    killedMarkov_moment_pos X hXm hX0 hmarkov j hpos u
  have hv : 0 < ∫⁻ ω, halfExp (X v ω) ^ j ∂P :=
    killedMarkov_moment_pos X hXm hX0 hmarkov j hpos v
  have hmul := killedMarkov_moment_mul X hXm hX0 hmarkov j u v
  have hmulReal : (∫⁻ ω, halfExp (X (u + v) ω) ^ j ∂P).toReal =
      (∫⁻ ω, halfExp (X u ω) ^ j ∂P).toReal *
        (∫⁻ ω, halfExp (X v ω) ^ j ∂P).toReal := by
    rw [hmul, ENNReal.toReal_mul]
  have huTop : (∫⁻ ω, halfExp (X u ω) ^ j ∂P) ≠ ⊤ := by
    have hle := killedMarkov_moment_le_one (P := P) X u j
    exact ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)
  have hvTop : (∫⁻ ω, halfExp (X v ω) ^ j ∂P) ≠ ⊤ := by
    have hle := killedMarkov_moment_le_one (P := P) X v j
    exact ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)
  have huReal : 0 < (∫⁻ ω, halfExp (X u ω) ^ j ∂P).toReal := ENNReal.toReal_pos hu.ne' huTop
  have hvReal : 0 < (∫⁻ ω, halfExp (X v ω) ^ j ∂P).toReal := ENNReal.toReal_pos hv.ne' hvTop
  have hlog := Real.log_mul huReal.ne' hvReal.ne'
  rw [hmulReal, hlog]
  ring

theorem killedMarkov_negLog_moment_mono [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ≥0∞) (hXm : ∀ t, Measurable (X t))
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0 ∧ Monotone fun t => X t ω)
    (hmarkov : ∀ u : ℝ≥0, ∃ X' : ℝ≥0 → Ω → ℝ≥0∞, (∀ t, Measurable (X' t)) ∧
      (∀ A : Set Ω,
        MeasurableSet[MeasurableSpace.comap (fun ω (r : Set.Iic u) => X r ω) inferInstance] A →
        A ⊆ {ω | X u ω ≠ ⊤} → ∀ B : Set (ℝ≥0 → ℝ≥0∞), MeasurableSet B →
          P (A ∩ (fun ω t => X' t ω) ⁻¹' B) = P A * P ((fun ω t => X t ω) ⁻¹' B)) ∧
      ∀ᵐ ω ∂P, X u ω ≠ ⊤ → ∀ v, X (u + v) ω = X u ω + X' v ω)
    (j : ℕ) (hpos : 0 < ∫⁻ ω, halfExp (X 1 ω) ^ j ∂P) :
    Monotone fun t : ℝ≥0 =>
      -Real.log (∫⁻ ω, halfExp (X t ω) ^ j ∂P).toReal := by
  intro s t hst
  have hs := killedMarkov_moment_pos X hXm hX0 hmarkov j hpos s
  have ht := killedMarkov_moment_pos X hXm hX0 hmarkov j hpos t
  have hstMom := killedMarkov_moment_antitone X hX0 j hst
  have hsTop : (∫⁻ ω, halfExp (X s ω) ^ j ∂P) ≠ ⊤ := by
    have hle := killedMarkov_moment_le_one (P := P) X s j
    exact ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)
  have htTop : (∫⁻ ω, halfExp (X t ω) ^ j ∂P) ≠ ⊤ := by
    have hle := killedMarkov_moment_le_one (P := P) X t j
    exact ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)
  have htReal : 0 < (∫⁻ ω, halfExp (X t ω) ^ j ∂P).toReal := ENNReal.toReal_pos ht.ne' htTop
  have hReal := ENNReal.toReal_mono hsTop hstMom
  have hlog := Real.log_le_log htReal hReal
  linarith
theorem monotoneAdditive_nnreal_rat (g : ℝ≥0 → ℝ)
    (hzero : g 0 = 0) (hadd : ∀ x y, g (x + y) = g x + g y)
    (a b : ℕ) (hb : b ≠ 0) :
    g ((a : ℝ≥0) / (b : ℝ≥0)) = (a : ℝ) / (b : ℝ) * g 1 := by
  have hscale : ∀ (x : ℝ≥0) (n : ℕ), g (n • x) = n • g x := by
    intro x n
    induction n with
    | zero => simp [hzero]
    | succ n ih => rw [succ_nsmul, hadd, ih, succ_nsmul]
  have hnat : ∀ (n : ℕ), g (n : ℝ≥0) = n • g 1 := by
    intro n
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
        rw [Nat.cast_succ, hadd, ih, succ_nsmul]
  have hbNN : (b : ℝ≥0) ≠ 0 := by exact_mod_cast hb
  have hmul : b • ((a : ℝ≥0) / (b : ℝ≥0)) = (a : ℝ≥0) := by
    rw [nsmul_eq_mul]
    exact mul_div_cancel₀ _ hbNN
  have h := hscale ((a : ℝ≥0) / (b : ℝ≥0)) b
  rw [hmul, hnat] at h
  rw [nsmul_eq_mul] at h
  rw [nsmul_eq_mul] at h
  have hcast : (b : ℝ) * ((g ((a : ℝ≥0) / (b : ℝ≥0))) : ℝ) =
      (a : ℝ) * g 1 := by exact_mod_cast h.symm
  field_simp [hbNN] at hcast ⊢
  nlinarith [hcast]

theorem additive_nnreal_ratCast (g : ℝ≥0 → ℝ)
    (hzero : g 0 = 0) (hadd : ∀ x y, g (x + y) = g x + g y)
    (q : ℚ) (hq : 0 ≤ q) :
    g (Real.toNNReal q) = (q : ℝ) * g 1 := by
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hnumCast : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hnum
  have hnumRat : (q.num.toNat : ℚ) = q.num := by exact_mod_cast hnumCast
  have hqreprQ : (q.num.toNat : ℚ) / (q.den : ℚ) = q := by
    rw [hnumRat]
    exact Rat.num_div_den q
  have hqrepr : (q : ℝ) =
      (q.num.toNat : ℝ) / (q.den : ℝ) := by
    simpa using congrArg (fun r : ℚ => (r : ℝ)) hqreprQ.symm
  have hden : q.den ≠ 0 := (Rat.den_pos q).ne'
  have hreprNN : Real.toNNReal q =
      (q.num.toNat : ℝ≥0) / (q.den : ℝ≥0) := by
    rw [NNReal.eq_iff]
    rw [Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hq), NNReal.coe_div]
    exact hqrepr
  rw [hreprNN]
  rw [monotoneAdditive_nnreal_rat g hzero hadd q.num.toNat q.den hden]
  exact congrArg (fun x : ℝ => x * g 1) hqrepr.symm

theorem monotone_additive_nnreal_linear (g : ℝ≥0 → ℝ)
    (hzero : g 0 = 0) (hadd : ∀ x y, g (x + y) = g x + g y)
    (hmono : Monotone g) (x : ℝ≥0) :
    g x = (x : ℝ) * g 1 := by
  have hnonneg (y : ℝ≥0) : 0 ≤ g y := by
    simpa [hzero] using hmono (show (0 : ℝ≥0) ≤ y from zero_le)
  have hc : 0 ≤ g 1 := hnonneg 1
  by_cases hc0 : g 1 = 0
  · obtain ⟨n, hn⟩ := exists_nat_ge x
    have hnat : ∀ n : ℕ, g (n : ℝ≥0) = (n : ℝ) * g 1 := by
      intro n
      induction n with
      | zero => simp [hzero]
      | succ n ih =>
          rw [Nat.cast_succ, hadd, ih]
          push_cast
          ring
    have hupper := hmono hn
    have hlower := hnonneg x
    rw [hnat n, hc0] at hupper
    have hupper' : g x ≤ 0 := by simpa using hupper
    have hxzero : g x = 0 := le_antisymm hupper' hlower
    simpa [hc0] using hxzero
  · have hcpos : 0 < g 1 := lt_of_le_of_ne hc (Ne.symm hc0)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hy0 : 0 ≤ g x / g 1 := div_nonneg (hnonneg x) hc
      have hyltx : g x / g 1 < (x : ℝ) := (div_lt_iff₀ hcpos).2 hlt
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hyltx
      have hq0R : (0 : ℝ) ≤ (q : ℝ) := le_trans hy0 hq₁.le
      have hq0 : 0 ≤ q := Rat.cast_nonneg.mp hq0R
      let qn : ℝ≥0 := Real.toNNReal q
      have hqnlt : qn < x := by
        apply NNReal.coe_lt_coe.mp
        simpa [qn, Real.coe_toNNReal (q : ℝ) hq0R] using hq₂
      have hqformula := additive_nnreal_ratCast g hzero hadd q hq0
      have hqbound : g qn ≤ g x := hmono hqnlt.le
      have hmul : g x < (q : ℝ) * g 1 := (div_lt_iff₀ hcpos).1 hq₁
      rw [← hqformula] at hmul
      exact (not_lt_of_ge hqbound) hmul
    · have hy0 : 0 ≤ (x : ℝ) := NNReal.coe_nonneg x
      have hxltgy : (x : ℝ) < g x / g 1 := (lt_div_iff₀ hcpos).2 hgt
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hxltgy
      have hq0R : (0 : ℝ) ≤ (q : ℝ) := le_trans hy0 hq₁.le
      have hq0 : 0 ≤ q := Rat.cast_nonneg.mp hq0R
      let qn : ℝ≥0 := Real.toNNReal q
      have hxltqn : x < qn := by
        apply NNReal.coe_lt_coe.mp
        simpa [qn, Real.coe_toNNReal (q : ℝ) hq0R] using hq₁
      have hqformula := additive_nnreal_ratCast g hzero hadd q hq0
      have hqbound : g x ≤ g qn := hmono hxltqn.le
      have hmul : (q : ℝ) * g 1 < g x := (lt_div_iff₀ hcpos).1 hq₂
      rw [← hqformula] at hmul
      exact (not_lt_of_ge hqbound) hmul
theorem killedMarkov_moment_eq_rpow [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ≥0∞) (hXm : ∀ t, Measurable (X t))
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0 ∧ Monotone fun t => X t ω)
    (hmarkov : ∀ u : ℝ≥0, ∃ X' : ℝ≥0 → Ω → ℝ≥0∞, (∀ t, Measurable (X' t)) ∧
      (∀ A : Set Ω,
        MeasurableSet[MeasurableSpace.comap (fun ω (r : Set.Iic u) => X r ω) inferInstance] A →
        A ⊆ {ω | X u ω ≠ ⊤} → ∀ B : Set (ℝ≥0 → ℝ≥0∞), MeasurableSet B →
          P (A ∩ (fun ω t => X' t ω) ⁻¹' B) = P A * P ((fun ω t => X t ω) ⁻¹' B)) ∧
      ∀ᵐ ω ∂P, X u ω ≠ ⊤ → ∀ v, X (u + v) ω = X u ω + X' v ω)
    (j : ℕ) (t : ℝ≥0) :
    ∫⁻ ω, halfExp (X t ω) ^ j ∂P =
      (∫⁻ ω, halfExp (X 1 ω) ^ j ∂P) ^ (t : ℝ) := by
  let m : ℝ≥0 → ℝ≥0∞ := fun s => ∫⁻ ω, halfExp (X s ω) ^ j ∂P
  change m t = m 1 ^ (t : ℝ)
  have hm0 : m 0 = 1 := killedMarkov_moment_at_zero X hX0 j
  have hmmul : ∀ u v, m (u + v) = m u * m v := by
    intro u v
    exact killedMarkov_moment_mul X hXm hX0 hmarkov j u v
  by_cases hunit : m 1 = 0
  · by_cases ht : t = 0
    · subst t
      simp [hm0]
    · have htpos : 0 < t := lt_of_le_of_ne (zero_le) (Ne.symm ht)
      obtain ⟨n, hn⟩ := exists_nat_gt (t⁻¹)
      have hprod : 1 < (n : ℝ≥0) * t :=
        (div_lt_iff₀ htpos).1 (by simpa [one_div] using hn)
      have hmulnat : ∀ n : ℕ, m (n • t) = (m t) ^ n := by
        intro n
        induction n with
        | zero => simp [hm0]
        | succ n ih => rw [succ_nsmul, hmmul, ih, pow_succ]
      have htime : 1 ≤ n • t := by
        rw [nsmul_eq_mul]
        exact hprod.le
      have hanti : Antitone m := by
        intro s r hsr
        exact killedMarkov_moment_antitone X hX0 j hsr
      have hle := hanti htime
      rw [hunit] at hle
      have hpowle : (m t) ^ n ≤ 0 := by simpa only [hmulnat n] using hle
      have hpowzero : (m t) ^ n = 0 := le_antisymm hpowle bot_le
      have htzero : m t = 0 := eq_zero_of_pow_eq_zero hpowzero
      simp [htzero, hunit, htpos]
  · have hunitpos : 0 < m 1 := lt_of_le_of_ne bot_le (Ne.symm hunit)
    let g : ℝ≥0 → ℝ := fun s => -Real.log (m s).toReal
    have hg0 : g 0 = 0 := by simp [g, hm0]
    have hgmul : ∀ u v, g (u + v) = g u + g v := by
      intro u v
      exact killedMarkov_negLog_moment_add X hXm hX0 hmarkov j hunitpos u v
    have hgm : Monotone g :=
      killedMarkov_negLog_moment_mono X hXm hX0 hmarkov j hunitpos
    have hlinear := monotone_additive_nnreal_linear g hg0 hgmul hgm t
    have hmtpos : 0 < m t := killedMarkov_moment_pos X hXm hX0 hmarkov j hunitpos t
    have hmtTop : m t ≠ ⊤ := by
      have hle := killedMarkov_moment_le_one (P := P) X t j
      exact ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)
    have hunitTop : m 1 ≠ ⊤ := by
      have hle := killedMarkov_moment_le_one (P := P) X 1 j
      exact ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)
    have hmtReal : 0 < (m t).toReal := ENNReal.toReal_pos hmtpos.ne' hmtTop
    have hunitReal : 0 < (m 1).toReal := ENNReal.toReal_pos hunitpos.ne' hunitTop
    have hlog : Real.log (m t).toReal = (t : ℝ) * Real.log (m 1).toReal := by
      dsimp [g] at hlinear
      linarith
    have hrealpow : (m t).toReal = (m 1).toReal ^ (t : ℝ) := by
      calc
        (m t).toReal = Real.exp (Real.log (m t).toReal) := (Real.exp_log hmtReal).symm
        _ = Real.exp (Real.log (m 1).toReal * (t : ℝ)) := by rw [hlog, mul_comm]
        _ = (m 1).toReal ^ (t : ℝ) := (Real.rpow_def_of_pos hunitReal _).symm
    have hpowTop : (m 1) ^ (t : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_ne_zero hunitpos.ne' hunitTop
    apply (ENNReal.toReal_eq_toReal_iff' hmtTop hpowTop).1
    rw [← ENNReal.toReal_rpow]
    exact hrealpow

theorem killedMarkov_moments [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ≥0∞) (hXm : ∀ t, Measurable (X t))
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0 ∧ Monotone fun t => X t ω)
    (hmarkov : ∀ u : ℝ≥0, ∃ X' : ℝ≥0 → Ω → ℝ≥0∞, (∀ t, Measurable (X' t)) ∧
      (∀ A : Set Ω,
        MeasurableSet[MeasurableSpace.comap (fun ω (r : Set.Iic u) => X r ω) inferInstance] A →
        A ⊆ {ω | X u ω ≠ ⊤} → ∀ B : Set (ℝ≥0 → ℝ≥0∞), MeasurableSet B →
          P (A ∩ (fun ω t => X' t ω) ⁻¹' B) = P A * P ((fun ω t => X t ω) ⁻¹' B)) ∧
      ∀ᵐ ω ∂P, X u ω ≠ ⊤ → ∀ v, X (u + v) ω = X u ω + X' v ω) :
    (∀ (j : ℕ) (t : ℝ≥0), ∫⁻ ω, halfExp (X t ω) ^ j ∂P =
      (∫⁻ ω, halfExp (X 1 ω) ^ j ∂P) ^ (t : ℝ)) ∧
    ∀ k : ℕ, (∀ j ∈ Finset.Icc 1 k, 0 < ∫⁻ ω, halfExp (X 1 ω) ^ j ∂P) →
      ∫⁻ ω, (∫⁻ s, halfExp (X s ω) ∂lebesgueNNRealM) ^ k ∂P =
        (k.factorial : ℝ≥0∞) / ∏ j ∈ Finset.Icc 1 k,
          ENNReal.ofReal (-Real.log (∫⁻ ω, halfExp (X 1 ω) ^ j ∂P).toReal) := by
  constructor
  · intro j t
    exact killedMarkov_moment_eq_rpow X hXm hX0 hmarkov j t
  · intro k hk
    have hmom : ∀ (j : ℕ) (t : ℝ≥0),
        ∫⁻ ω, halfExp (X t ω) ^ j ∂P =
          (∫⁻ ω, halfExp (X 1 ω) ^ j ∂P) ^ (t : ℝ) := by
      intro j t
      exact killedMarkov_moment_eq_rpow X hXm hX0 hmarkov j t
    have hmle : ∀ j : ℕ, ∫⁻ ω, halfExp (X 1 ω) ^ j ∂P ≤ 1 := by
      intro j
      exact killedMarkov_moment_le_one X 1 j
    exact killedMarkov_integral_moment_formula X hXm hX0 hmarkov hmom hmle k hk

end LISPowerLaw.Proofs.Subordinator

end
