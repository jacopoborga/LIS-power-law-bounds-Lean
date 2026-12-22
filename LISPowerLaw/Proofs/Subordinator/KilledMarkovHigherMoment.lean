module

public import LISPowerLaw.Proofs.Subordinator.KilledMarkovPathIntegral

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal
/-- Moment continuity rules out a fixed-time jump: the rational right-limit
version agrees with the process at each deterministic time almost surely. -/
theorem rationalRightSup_eq_process_ae_of_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℝ≥0 → Ω → ℝ≥0∞) (hYm : ∀ t, Measurable (Y t))
    (hYanti : ∀ᵐ ω ∂P, Antitone fun t => Y t ω)
    (m : ℝ≥0∞) (hmom : ∀ t, ∫⁻ ω, Y t ω ∂P = m ^ (t : ℝ))
    (hmle : m ≤ 1) (hmpos : 0 < m) (hmtop : m ≠ ⊤) (s : ℝ≥0) :
    (fun ω => rationalRightSup (fun t => Y t ω) s) =ᵐ[P] fun ω => Y s ω := by
  have hle : (fun ω => rationalRightSup (fun t => Y t ω) s) ≤ᵐ[P] fun ω => Y s ω := by
    filter_upwards [hYanti] with ω hω
    rw [rationalRightSup_eq_rightLim hω s]
    apply sSup_le
    rintro z ⟨t, ht, rfl⟩
    exact hω (le_of_lt ht)
  have hR : ∫⁻ ω, rationalRightSup (fun t => Y t ω) s ∂P = m ^ (s : ℝ) :=
    lintegral_rationalRightSup_moment_ae Y hYm hYanti m hmom hmle hmpos hmtop s
  have hY : ∫⁻ ω, Y s ω ∂P = m ^ (s : ℝ) := hmom s
  have hRtop : (∫⁻ ω, rationalRightSup (fun t => Y t ω) s ∂P) ≠ ⊤ := by
    rw [hR]
    exact ENNReal.rpow_ne_top_of_ne_zero hmpos.ne' hmtop
  exact (lintegral_eq_iff_ae_eq_of_ae_le hRtop (hYm s).aemeasurable hle).1 (hR.trans hY.symm)
/-- Translation by a nonnegative time sends Lebesgue measure on `ℝ≥0` to
Lebesgue measure restricted to the translated half-line. -/
theorem lebesgueNNRealM_map_add (s : ℝ≥0) :
    Measure.map (fun t : ℝ≥0 => s + t) lebesgueNNRealM =
      lebesgueNNRealM.restrict (Set.Ici s) := by
  let e : ℝ≥0 → ℝ := NNReal.toReal
  let c : ℝ := s
  let T : ℝ → ℝ := fun x => c + x
  have he : MeasurableEmbedding e := measurableEmbedding_nnreal_toReal
  have hbase : Measure.map e lebesgueNNRealM =
      (volume : Measure ℝ).restrict (Set.Ici 0) := by
    rw [lebesgueNNRealM, he.map_comap]
    congr 1
    have hrange : Set.range e = Set.Ici (0 : ℝ) := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact y.2
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
    exact hrange
  have hT : Measurable T := measurable_const.add measurable_id
  have hTpre : T ⁻¹' Set.Ici c = Set.Ici 0 := by
    ext x
    simp [T, c]
  have hreal : Measure.map T ((volume : Measure ℝ).restrict (Set.Ici 0)) =
      (volume : Measure ℝ).restrict (Set.Ici c) := by
    calc
      Measure.map T ((volume : Measure ℝ).restrict (Set.Ici 0)) =
          ((volume : Measure ℝ).map T).restrict (Set.Ici c) := by
            rw [Measure.restrict_map hT measurableSet_Ici, hTpre]
      _ = (volume : Measure ℝ).restrict (Set.Ici c) := by
            rw [map_add_left_eq_self]
  have hshift : ∀ t : ℝ≥0, e (s + t) = T (e t) := by
    intro t
    simp [e, T, c, add_comm]
  have hleft : (Measure.map (fun t : ℝ≥0 => s + t) lebesgueNNRealM).map e =
      (volume : Measure ℝ).restrict (Set.Ici c) := by
    calc
      (Measure.map (fun t : ℝ≥0 => s + t) lebesgueNNRealM).map e =
          Measure.map (e ∘ fun t : ℝ≥0 => s + t) lebesgueNNRealM :=
            Measure.map_map measurable_coe_nnreal_real (by fun_prop)
      _ = Measure.map (T ∘ e) lebesgueNNRealM := by
            congr 1
      _ = Measure.map T (Measure.map e lebesgueNNRealM) :=
            (Measure.map_map hT measurable_coe_nnreal_real).symm
      _ = (volume : Measure ℝ).restrict (Set.Ici c) := by rw [hbase, hreal]
  have hpre : e ⁻¹' Set.Ici c = Set.Ici s := by
    ext t
    simp [e, c]
  have hright : (lebesgueNNRealM.restrict (Set.Ici s)).map e =
      (volume : Measure ℝ).restrict (Set.Ici c) := by
    rw [← hpre, ← Measure.restrict_map measurable_coe_nnreal_real measurableSet_Ici, hbase]
    have hcs : Set.Ici c ⊆ Set.Ici (0 : ℝ) := by
      intro x hx
      exact le_trans (by positivity : (0 : ℝ) ≤ c) hx
    rw [Measure.restrict_restrict_of_subset hcs]
  exact he.map_injective (hleft.trans hright.symm)

/-- Shifted integration on `ℝ≥0` is integration over the corresponding
future half-line. -/
theorem lintegral_add_eq_Ioi (s : ℝ≥0) (f : ℝ≥0 → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ v, f (s + v) ∂lebesgueNNRealM =
      ∫⁻ t in Set.Ioi s, f t ∂lebesgueNNRealM := by
  have hsingle : lebesgueNNRealM {s} = 0 := by
    rw [lebesgueNNRealM, measurableEmbedding_nnreal_toReal.comap_apply]
    simp
  have hIciIoi : Set.Ici s =ᵐ[lebesgueNNRealM] Set.Ioi s := by
    change ∀ᵐ t ∂lebesgueNNRealM, (t ∈ Set.Ici s ↔ t ∈ Set.Ioi s)
    rw [ae_iff]
    have hsub : {t : ℝ≥0 | ¬(t ∈ Set.Ici s ↔ t ∈ Set.Ioi s)} ⊆ {s} := by
      intro t ht
      change ¬(s ≤ t ↔ s < t) at ht
      have hnequiv := not_iff.mp ht
      by_cases hsle : s ≤ t
      · have hnlt : ¬s < t := by
          intro hlt
          exact ht ⟨fun _ => hlt, fun _ => hsle⟩
        exact (le_antisymm hsle (le_of_not_gt hnlt)).symm
      · have hlt : s < t := hnequiv.mp hsle
        exact (hsle hlt.le).elim
    exact measure_mono_null hsub hsingle
  calc
    ∫⁻ v, f (s + v) ∂lebesgueNNRealM =
        ∫⁻ t, f t ∂Measure.map (fun v : ℝ≥0 => s + v) lebesgueNNRealM :=
          (lintegral_map hf (by fun_prop)).symm
    _ = ∫⁻ t, f t ∂lebesgueNNRealM.restrict (Set.Ici s) := by
          rw [lebesgueNNRealM_map_add]
    _ = ∫⁻ t in Set.Ioi s, f t ∂lebesgueNNRealM := by
          rw [Measure.restrict_congr_set hIciIoi]

/-- On a path with additive increments, the future integral is the present
weight times the integral of the increment path. -/
theorem halfExp_future_tail_eq
    (X X' : ℝ≥0 → ℝ≥0∞) (u : ℝ≥0)
    (hXm : Measurable (fun t => halfExp (X t)))
    (hX'm : Measurable (fun t => halfExp (X' t)))
    (hinc : ∀ v, X (u + v) = X u + X' v) :
    ∫⁻ t in Set.Ioi u, halfExp (X t) ∂lebesgueNNRealM =
      halfExp (X u) * ∫⁻ v, halfExp (X' v) ∂lebesgueNNRealM := by
  calc
    ∫⁻ t in Set.Ioi u, halfExp (X t) ∂lebesgueNNRealM =
        ∫⁻ v, halfExp (X (u + v)) ∂lebesgueNNRealM :=
          (lintegral_add_eq_Ioi u (fun t => halfExp (X t)) hXm).symm
    _ = ∫⁻ v, halfExp (X u) * halfExp (X' v) ∂lebesgueNNRealM := by
          apply lintegral_congr
          intro v
          rw [hinc v, halfExp_add]
    _ = halfExp (X u) * ∫⁻ v, halfExp (X' v) ∂lebesgueNNRealM :=
          lintegral_const_mul (halfExp (X u)) hX'm

/-- On survival at time `u`, the increment path inherits monotonicity from the
original path. -/
theorem halfExp_increment_antitone
    (X X' : ℝ≥0 → ℝ≥0∞) (hXmono : Monotone X) (u : ℝ≥0)
    (hfinite : X u ≠ ⊤) (hinc : ∀ v, X (u + v) = X u + X' v) :
    Antitone (fun v => halfExp (X' v)) := by
  intro v w hvw
  have hbasePos : 0 < (halfExp (X u)).toReal := by
    apply ENNReal.toReal_pos
    · exact (halfExp_pos_of_ne_top hfinite).ne'
    · exact ne_of_lt (lt_of_le_of_lt (halfExp_le_one _) ENNReal.one_lt_top)
  have hbaseTop : halfExp (X u) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (halfExp_le_one _) ENNReal.one_lt_top)
  have hvTop : halfExp (X' v) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (halfExp_le_one _) ENNReal.one_lt_top)
  have hwTop : halfExp (X' w) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (halfExp_le_one _) ENNReal.one_lt_top)
  have hpath : X (u + v) ≤ X (u + w) := by
    simpa [add_comm] using hXmono (add_le_add_left hvw u)
  have hY : halfExp (X (u + w)) ≤ halfExp (X (u + v)) := halfExp_antitone hpath
  rw [hinc v, hinc w, halfExp_add, halfExp_add] at hY
  have hprodTop : halfExp (X u) * halfExp (X' v) ≠ ⊤ :=
    ENNReal.mul_ne_top hbaseTop hvTop
  have hreal : (halfExp (X u)).toReal * (halfExp (X' w)).toReal ≤
      (halfExp (X u)).toReal * (halfExp (X' v)).toReal := by
    simpa [ENNReal.toReal_mul, hbaseTop, hwTop, hvTop] using
      (ENNReal.toReal_mono hprodTop hY)
  have hcancel : (halfExp (X' w)).toReal ≤ (halfExp (X' v)).toReal :=
    le_of_mul_le_mul_left hreal hbasePos
  exact (ENNReal.toReal_le_toReal hwTop hvTop).1 hcancel
/-- Tonelli may be applied to an almost-surely antitone process after
rational right-limit regularization. -/
theorem lintegral_time_process_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℝ≥0 → Ω → ℝ≥0∞) (hYm : ∀ t, Measurable (Y t))
    (hYanti : ∀ᵐ ω ∂P, Antitone fun t => Y t ω)
    (m : ℝ≥0∞) (hmom : ∀ t, ∫⁻ ω, Y t ω ∂P = m ^ (t : ℝ))
    (hmle : m ≤ 1) (hmpos : 0 < m) (hmtop : m ≠ ⊤) :
    ∫⁻ s, (∫⁻ ω, Y s ω ∂P) ∂lebesgueNNRealM =
      1 / ENNReal.ofReal (-Real.log m.toReal) := by
  let Ypath : Ω → ℝ≥0 → ℝ≥0∞ := fun ω t => Y t ω
  let Z : Ω × ℝ≥0 → ℝ≥0∞ := fun p => rationalRightSup (Ypath p.1) p.2
  have hYpath : Measurable Ypath := measurable_pi_iff.2 hYm
  have hZmeas : Measurable Z := measurable_rationalRightSup.comp <|
    Measurable.prodMk measurable_snd (hYpath.comp measurable_fst)
  have hswap := lintegral_swap_probLebesgueNNReal (P := P) Z hZmeas
  have hpathEq : (fun ω : Ω => ∫⁻ s, Z (ω, s) ∂lebesgueNNRealM) =ᵐ[P]
      fun ω => ∫⁻ s, Y s ω ∂lebesgueNNRealM := by
    filter_upwards [hYanti] with ω hω
    exact lintegral_congr_ae (rationalRightSup_ae_eq hω)
  have hfixed (s : ℝ≥0) : ∫⁻ ω, Z (ω, s) ∂P = m ^ (s : ℝ) := by
    exact lintegral_rationalRightSup_moment_ae Y hYm hYanti m hmom hmle hmpos hmtop s
  calc
    ∫⁻ s, (∫⁻ ω, Y s ω ∂P) ∂lebesgueNNRealM =
        ∫⁻ s, (∫⁻ ω, Z (ω, s) ∂P) ∂lebesgueNNRealM := by
          apply lintegral_congr
          intro s
          exact lintegral_congr_ae (rationalRightSup_eq_process_ae_of_moment
            Y hYm hYanti m hmom hmle hmpos hmtop s).symm
    _ = ∫⁻ ω, (∫⁻ s, Z (ω, s) ∂lebesgueNNRealM) ∂P := hswap.symm
    _ = ∫⁻ ω, (∫⁻ s, Y s ω ∂lebesgueNNRealM) ∂P := lintegral_congr_ae hpathEq
    _ = 1 / ENNReal.ofReal (-Real.log m.toReal) :=
      lintegral_path_integral_of_moments Y hYm hYanti m hmom hmle hmpos hmtop

/-- Markov factorization for an explicitly chosen increment path and a
general measurable future-path functional. -/
theorem killedMarkov_explicit_futurePath_factor
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X X' : ℝ≥0 → Ω → ℝ≥0∞)
    (hXm : ∀ t, Measurable (X t)) (hX'm : ∀ t, Measurable (X' t))
    (u : ℝ≥0)
    (hfactor : ∀ A : Set Ω,
      MeasurableSet[MeasurableSpace.comap (fun ω (r : Set.Iic u) => X r ω) inferInstance] A →
      A ⊆ {ω | X u ω ≠ ⊤} → ∀ B : Set (ℝ≥0 → ℝ≥0∞), MeasurableSet B →
        P (A ∩ (fun ω t => X' t ω) ⁻¹' B) =
          P A * P ((fun ω t => X t ω) ⁻¹' B))
    (f : ℝ≥0∞ → ℝ≥0∞) (hf : Measurable f) (hftop : f ⊤ = 0)
    (g : (ℝ≥0 → ℝ≥0∞) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω, f (X u ω) * g (fun t => X' t ω) ∂P =
      (∫⁻ ω, f (X u ω) ∂P) * ∫⁻ ω, g (fun t => X t ω) ∂P := by
  let Y : Ω → (ℝ≥0 → ℝ≥0∞) := fun ω t => X t ω
  let Y' : Ω → (ℝ≥0 → ℝ≥0∞) := fun ω t => X' t ω
  have hY : Measurable Y := measurable_pi_iff.2 hXm
  have hY' : Measurable Y' := measurable_pi_iff.2 hX'm
  have hfactorLevel : ∀ S : Set ℝ≥0∞, MeasurableSet S →
      (fun ω => X u ω) ⁻¹' S ⊆ {ω | X u ω ≠ ⊤} →
      ∀ B : Set (ℝ≥0 → ℝ≥0∞), MeasurableSet B →
        P (((fun ω => X u ω) ⁻¹' S) ∩ Y' ⁻¹' B) =
          P ((fun ω => X u ω) ⁻¹' S) * P (Y ⁻¹' B) := by
    intro S hS hsurv B hB
    let A : Set Ω := (fun ω => X u ω) ⁻¹' S
    have hA : MeasurableSet[MeasurableSpace.comap
        (fun ω (r : Set.Iic u) => X r ω) inferInstance] A := by
      apply (MeasurableSpace.measurableSet_comap).2
      let C : Set (Set.Iic u → ℝ≥0∞) := {p | p ⟨u, le_rfl⟩ ∈ S}
      have hC : MeasurableSet C := hS.preimage (measurable_pi_apply _)
      refine ⟨C, hC, ?_⟩
      ext ω
      rfl
    exact hfactor A hA hsurv B hB
  exact lintegral_weighted_future_path_factor (X u) Y Y'
    (hXm u) hY hY' hfactorLevel f hf hftop g hg

/-- Fixed-time Markov factorization for every power of the future tail. -/
theorem killedMarkov_fixedTime_tail_factor_pow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ≥0∞) (hXm : ∀ t, Measurable (X t))
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0 ∧ Monotone fun t => X t ω)
    (hmarkov : ∀ u : ℝ≥0, ∃ X' : ℝ≥0 → Ω → ℝ≥0∞,
      (∀ t, Measurable (X' t)) ∧
      (∀ A : Set Ω,
        MeasurableSet[MeasurableSpace.comap (fun ω (r : Set.Iic u) => X r ω) inferInstance] A →
        A ⊆ {ω | X u ω ≠ ⊤} → ∀ B : Set (ℝ≥0 → ℝ≥0∞), MeasurableSet B →
          P (A ∩ (fun ω t => X' t ω) ⁻¹' B) =
            P A * P ((fun ω t => X t ω) ⁻¹' B)) ∧
      ∀ᵐ ω ∂P, X u ω ≠ ⊤ → ∀ v, X (u + v) ω = X u ω + X' v ω)
    (u : ℝ≥0) (n : ℕ) :
    ∫⁻ ω, halfExp (X u ω) *
        (∫⁻ t in Set.Ioi u, halfExp (X t ω) ∂lebesgueNNRealM) ^ n ∂P =
      (∫⁻ ω, halfExp (X u ω) ^ (n + 1) ∂P) *
        ∫⁻ ω, (∫⁻ t, halfExp (X t ω) ∂lebesgueNNRealM) ^ n ∂P := by
  obtain ⟨X', hX'm, hfactor, hinc⟩ := hmarkov u
  let Y : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω => halfExp (X t ω)
  let ζ' : Ω → ℝ≥0∞ := fun ω => ∫⁻ v, halfExp (X' v ω) ∂lebesgueNNRealM
  let ζr' : Ω → ℝ≥0∞ := fun ω =>
    ∫⁻ s, rationalRightSup (fun t => halfExp (X' t ω)) s ∂lebesgueNNRealM
  have hpathwise : (fun ω => halfExp (X u ω) *
      (∫⁻ t in Set.Ioi u, Y t ω ∂lebesgueNNRealM) ^ n) =ᵐ[P]
      fun ω => halfExp (X u ω) ^ (n + 1) * (ζ' ω) ^ n := by
    filter_upwards [hX0, hinc] with ω hω hωinc
    by_cases hfinite : X u ω ≠ ⊤
    · have hanti : Antitone (fun t => halfExp (X t ω)) := by
        intro s t hst
        exact halfExp_antitone (hω.2 hst)
      have hanti' : Antitone (fun t => halfExp (X' t ω)) :=
        halfExp_increment_antitone (fun t => X t ω) (fun t => X' t ω)
          hω.2 u hfinite (fun v => hωinc hfinite v)
      have htail := halfExp_future_tail_eq (fun t => X t ω) (fun t => X' t ω) u
        (Antitone.measurable hanti) (Antitone.measurable hanti')
        (fun v => hωinc hfinite v)
      dsimp [Y, ζ']
      rw [htail]
      rw [mul_pow, pow_succ]
      ac_rfl
    · have hzero : halfExp (X u ω) = 0 := by simp [halfExp, hfinite]
      simp [hzero, ζ', Y]
  have hmon : ∀ᵐ ω ∂P, Monotone fun t => X t ω := by
    filter_upwards [hX0] with ω hω
    exact hω.2
  have hreplacePow : (fun ω => halfExp (X u ω) ^ (n + 1) * (ζ' ω) ^ n) =ᵐ[P]
      fun ω => halfExp (X u ω) ^ (n + 1) * (ζr' ω) ^ n := by
    filter_upwards [hmon, hinc] with ω hω hωinc
    by_cases hfinite : X u ω ≠ ⊤
    · have hanti' : Antitone (fun t => halfExp (X' t ω)) :=
        halfExp_increment_antitone (fun t => X t ω) (fun t => X' t ω)
          hω u hfinite (fun v => hωinc hfinite v)
      have hζ : ζr' ω = ζ' ω := by
        dsimp [ζr', ζ']
        exact lintegral_congr_ae (rationalRightSup_ae_eq hanti')
      rw [hζ]
    · have hzero : halfExp (X u ω) = 0 := by simp [halfExp, hfinite]
      simp [hzero]
  have hXpath : Measurable (fun p : ℝ≥0 → ℝ≥0∞ =>
      fun t => halfExp (p t)) :=
    measurable_pi_iff.2 fun t => halfExp_measurable.comp (measurable_pi_apply t)
  let g : (ℝ≥0 → ℝ≥0∞) → ℝ≥0∞ := fun p =>
    (∫⁻ s, rationalRightSup (fun t => halfExp (p t)) s ∂lebesgueNNRealM) ^ n
  have hg : Measurable g := by
    exact (measurable_rationalRightSup_integral (f := id) measurable_id).comp hXpath |>.pow_const n
  have hfac := killedMarkov_explicit_futurePath_factor X X' hXm hX'm u hfactor
    (fun x => halfExp x ^ (n + 1)) (halfExp_measurable.pow_const (n + 1))
    (by simp [halfExp]) g hg
  calc
    ∫⁻ ω, halfExp (X u ω) *
        (∫⁻ t in Set.Ioi u, Y t ω ∂lebesgueNNRealM) ^ n ∂P =
        ∫⁻ ω, halfExp (X u ω) ^ (n + 1) * (ζ' ω) ^ n ∂P :=
          lintegral_congr_ae hpathwise
    _ = ∫⁻ ω, halfExp (X u ω) ^ (n + 1) * (ζr' ω) ^ n ∂P :=
          lintegral_congr_ae hreplacePow
    _ = (∫⁻ ω, halfExp (X u ω) ^ (n + 1) ∂P) *
        ∫⁻ ω, (∫⁻ s, rationalRightSup (fun t => halfExp (X t ω)) s
          ∂lebesgueNNRealM) ^ n ∂P := by
          simpa only [g] using hfac
    _ = (∫⁻ ω, halfExp (X u ω) ^ (n + 1) ∂P) *
        ∫⁻ ω, (∫⁻ t, halfExp (X t ω) ∂lebesgueNNRealM) ^ n ∂P := by
          congr 1
          have hpath : (fun ω =>
              ∫⁻ s, rationalRightSup (fun t => halfExp (X t ω)) s ∂lebesgueNNRealM) =ᵐ[P]
              fun ω => ∫⁻ t, halfExp (X t ω) ∂lebesgueNNRealM := by
            filter_upwards [hX0] with ω hω
            have hanti : Antitone (fun t => halfExp (X t ω)) := by
              intro s t hst
              exact halfExp_antitone (hω.2 hst)
            exact lintegral_congr_ae (rationalRightSup_ae_eq hanti)
          have hpow : (fun ω =>
              (∫⁻ s, rationalRightSup (fun t => halfExp (X t ω)) s
                ∂lebesgueNNRealM) ^ n) =ᵐ[P]
              fun ω => (∫⁻ t, halfExp (X t ω) ∂lebesgueNNRealM) ^ n := by
            filter_upwards [hpath] with ω hω
            rw [hω]
          exact lintegral_congr_ae hpow
end LISPowerLaw.Proofs.Subordinator

end
