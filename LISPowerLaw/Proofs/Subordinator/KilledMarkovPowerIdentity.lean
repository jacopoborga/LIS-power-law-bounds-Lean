module

public import LISPowerLaw.Proofs.Subordinator.KilledMarkovHigherMoment

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- Every positive power of a nonnegative path integral is its power-weighted
future-tail integral. -/
theorem lintegral_pow_succ_eq_mul_futureTail
    (k : ℕ) : ∀ (f : ℝ≥0 → ℝ≥0∞), Measurable f →
      (∫⁻ s, f s ∂lebesgueNNRealM) ^ (k + 1) =
        (k + 1 : ℝ≥0∞) * ∫⁻ s, f s *
          (∫⁻ t in Set.Ioi s, f t ∂lebesgueNNRealM) ^ k
            ∂lebesgueNNRealM := by
  induction k with
  | zero =>
      intro f hf
      simp
  | succ k ih =>
      intro f hf
      let tail : ℝ≥0 → ℝ≥0∞ := fun s =>
        ∫⁻ t in Set.Ioi s, f t ∂lebesgueNNRealM
      let pref : ℝ≥0 → ℝ≥0∞ := fun t =>
        ∫⁻ s in Set.Iio t, f s ∂lebesgueNNRealM
      let g : ℝ≥0 → ℝ≥0∞ := fun s => f s * tail s ^ k
      have htailAnti : Antitone tail := by
        intro s t hst
        apply lintegral_mono_set
        intro x hx
        exact lt_of_le_of_lt hst hx
      have htailMeas : Measurable tail := Antitone.measurable htailAnti
      have hprefMono : Monotone pref := by
        intro s t hst
        apply lintegral_mono_set
        intro x hx
        exact lt_of_lt_of_le hx hst
      have hprefMeas : Measurable pref := Monotone.measurable hprefMono
      have hg : Measurable g := hf.mul (htailMeas.pow_const k)
      let gTail : ℝ≥0 → ℝ≥0∞ := fun s =>
        ∫⁻ t in Set.Ioi s, g t ∂lebesgueNNRealM
      have hgTailAnti : Antitone gTail := by
        intro s t hst
        apply lintegral_mono_set
        intro x hx
        exact lt_of_le_of_lt hst hx
      have hgTailMeas : Measurable gTail := Antitone.measurable hgTailAnti
      have htailPower (s : ℝ≥0) : tail s ^ (k + 1) =
          (k + 1 : ℝ≥0∞) * ∫⁻ t in Set.Ioi s,
            f t * tail t ^ k ∂lebesgueNNRealM := by
        let fs : ℝ≥0 → ℝ≥0∞ := (Set.Ioi s).indicator f
        have hfs : Measurable fs := hf.indicator measurableSet_Ioi
        have htotal : ∫⁻ t, fs t ∂lebesgueNNRealM = tail s := by
          change ∫⁻ t, (Set.Ioi s).indicator f t ∂lebesgueNNRealM = _
          rw [lintegral_indicator measurableSet_Ioi]
        have htailEq (t : ℝ≥0) (hst : s < t) :
            ∫⁻ u in Set.Ioi t, fs u ∂lebesgueNNRealM = tail t := by
          change ∫⁻ u in Set.Ioi t, fs u ∂lebesgueNNRealM =
            ∫⁻ u in Set.Ioi t, f u ∂lebesgueNNRealM
          rw [← lintegral_indicator measurableSet_Ioi,
            ← lintegral_indicator measurableSet_Ioi]
          apply lintegral_congr
          intro u
          by_cases htu : t < u
          · simp [fs, htu, lt_trans hst htu]
          · simp [htu]
        have hpoint : (fun t => fs t *
            (∫⁻ u in Set.Ioi t, fs u ∂lebesgueNNRealM) ^ k) =
            (Set.Ioi s).indicator (fun t => f t * tail t ^ k) := by
          funext t
          by_cases hst : s < t
          · rw [htailEq t hst]
            simp [fs, hst, tail]
          · simp [fs, hst]
        have hIH := ih fs hfs
        rw [htotal] at hIH
        calc
          tail s ^ (k + 1) =
              (k + 1 : ℝ≥0∞) * ∫⁻ t, fs t *
                (∫⁻ u in Set.Ioi t, fs u ∂lebesgueNNRealM) ^ k
                  ∂lebesgueNNRealM := by
                    simpa [Nat.succ_eq_add_one, Nat.cast_succ] using hIH
          _ = (k + 1 : ℝ≥0∞) * ∫⁻ t in Set.Ioi s,
                f t * tail t ^ k ∂lebesgueNNRealM := by
                  rw [show (fun t => fs t *
                    (∫⁻ u in Set.Ioi t, fs u ∂lebesgueNNRealM) ^ k) =
                    (Set.Ioi s).indicator (fun t => f t * tail t ^ k) from hpoint,
                    lintegral_indicator measurableSet_Ioi]
      have hJ : ∫⁻ s, f s * tail s ^ (k + 1) ∂lebesgueNNRealM =
          (k + 1 : ℝ≥0∞) * ∫⁻ t, f t * tail t ^ k * pref t
            ∂lebesgueNNRealM := by
        calc
          ∫⁻ s, f s * tail s ^ (k + 1) ∂lebesgueNNRealM =
              ∫⁻ s, f s * ((k + 1 : ℝ≥0∞) *
                ∫⁻ t in Set.Ioi s, f t * tail t ^ k
                  ∂lebesgueNNRealM) ∂lebesgueNNRealM := by
                    apply lintegral_congr
                    intro s
                    rw [htailPower s]
          _ = (k + 1 : ℝ≥0∞) * ∫⁻ s, f s *
                (∫⁻ t in Set.Ioi s, g t ∂lebesgueNNRealM)
                  ∂lebesgueNNRealM := by
                    have hpoint : (fun s => f s * ((k + 1 : ℝ≥0∞) *
                        ∫⁻ t in Set.Ioi s, f t * tail t ^ k ∂lebesgueNNRealM)) =
                        fun s => (k + 1 : ℝ≥0∞) *
                          (f s * ∫⁻ t in Set.Ioi s, g t ∂lebesgueNNRealM) := by
                      funext s
                      simp [g, mul_left_comm]
                    rw [show (fun s => f s * ((k + 1 : ℝ≥0∞) *
                      ∫⁻ t in Set.Ioi s, f t * tail t ^ k ∂lebesgueNNRealM)) =
                      (fun s => (k + 1 : ℝ≥0∞) *
                        (f s * ∫⁻ t in Set.Ioi s, g t ∂lebesgueNNRealM)) from hpoint]
                    exact lintegral_const_mul _ (hf.mul hgTailMeas)
          _ = (k + 1 : ℝ≥0∞) * ∫⁻ t, g t * pref t ∂lebesgueNNRealM := by
                congr 1
                calc
                  ∫⁻ s, f s * (∫⁻ t in Set.Ioi s, g t ∂lebesgueNNRealM)
                      ∂lebesgueNNRealM =
                    ∫⁻ p in {p : ℝ≥0 × ℝ≥0 | p.1 < p.2}, f p.1 * g p.2
                      ∂lebesgueNNRealM.prod lebesgueNNRealM :=
                        (lintegral_strictOrder_eq_lintegral_tail_of f g hf hg).symm
                  _ = ∫⁻ t, g t * pref t ∂lebesgueNNRealM :=
                        lintegral_strictOrder_eq_prefix_of f g hf hg
          _ = _ := by simp [g]
      have hpow := ih f hf
      have hsplit (t : ℝ≥0) := lintegral_eq_prefix_add_tail f hf t
      have hsplitIntegrand : (fun s => g s *
          (∫⁻ t, f t ∂lebesgueNNRealM)) = fun s =>
            g s * (pref s + tail s) := by
        funext s
        rw [← hsplit s]
      have hdecomp : (∫⁻ s, g s ∂lebesgueNNRealM) *
          (∫⁻ t, f t ∂lebesgueNNRealM) =
          (∫⁻ s, g s * pref s ∂lebesgueNNRealM) +
            ∫⁻ s, f s * tail s ^ (k + 1) ∂lebesgueNNRealM := by
        calc
          (∫⁻ s, g s ∂lebesgueNNRealM) *
              (∫⁻ t, f t ∂lebesgueNNRealM) =
              ∫⁻ s, g s * (∫⁻ t, f t ∂lebesgueNNRealM)
                ∂lebesgueNNRealM := (lintegral_mul_const _ hg).symm
          _ = ∫⁻ s, g s * (pref s + tail s) ∂lebesgueNNRealM := by
                rw [hsplitIntegrand]
          _ = (∫⁻ s, g s * pref s ∂lebesgueNNRealM) +
                ∫⁻ s, g s * tail s ∂lebesgueNNRealM := by
                have hfun : (fun s => g s * (pref s + tail s)) =
                    fun s => g s * pref s + g s * tail s := by
                  funext s
                  exact mul_add _ _ _
                rw [show (fun s => g s * (pref s + tail s)) =
                  (fun s => g s * pref s + g s * tail s) from hfun]
                exact lintegral_add_left (hg.mul hprefMeas) (fun s => g s * tail s)
          _ = _ := by
                simp [g, tail, pow_succ, mul_assoc]
      calc
        (∫⁻ s, f s ∂lebesgueNNRealM) ^ (k + 2) =
            (∫⁻ s, f s ∂lebesgueNNRealM) ^ (k + 1) *
              ∫⁻ t, f t ∂lebesgueNNRealM := by
                rw [pow_succ]
        _ = (k + 1 : ℝ≥0∞) *
              ((∫⁻ s, g s ∂lebesgueNNRealM) *
                ∫⁻ t, f t ∂lebesgueNNRealM) := by
                rw [hpow]
                simp only [g]
                ac_rfl
        _ = (k + 1 : ℝ≥0∞) *
              ((∫⁻ s, g s * pref s ∂lebesgueNNRealM) +
                ∫⁻ s, f s * tail s ^ (k + 1) ∂lebesgueNNRealM) := by rw [hdecomp]
        _ = ((Nat.succ k : ℝ≥0∞) + 1) *
              ∫⁻ s, f s * tail s ^ (k + 1) ∂lebesgueNNRealM := by
                have hJ' : (k + 1 : ℝ≥0∞) *
                    ∫⁻ s, g s * pref s ∂lebesgueNNRealM =
                    ∫⁻ s, f s * tail s ^ (k + 1) ∂lebesgueNNRealM := by
                  simpa [g] using hJ.symm
                rw [mul_add, hJ']
                simp only [Nat.cast_succ]
                ring

/-- The arbitrary-power path identity with jointly measurable rational path
and tail versions, integrated over sample paths. -/
theorem lintegral_process_pow_succ_eq_rationalTail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Y : ℝ≥0 → Ω → ℝ≥0∞)
    (hYanti : ∀ᵐ ω ∂P, Antitone fun t => Y t ω) (k : ℕ) :
    ∫⁻ ω, (∫⁻ s, Y s ω ∂lebesgueNNRealM) ^ (k + 1) ∂P =
      (k + 1 : ℝ≥0∞) * ∫⁻ ω,
        (∫⁻ s, rationalRightSup (fun t => Y t ω) s *
          (rationalRightSupTail (fun t => Y t ω) s) ^ k
            ∂lebesgueNNRealM) ∂P := by
  have hEq : (fun ω => (∫⁻ s, Y s ω ∂lebesgueNNRealM) ^ (k + 1)) =ᵐ[P]
      fun ω => (k + 1 : ℝ≥0∞) *
        (∫⁻ s, rationalRightSup (fun t => Y t ω) s *
          (rationalRightSupTail (fun t => Y t ω) s) ^ k
            ∂lebesgueNNRealM) := by
    filter_upwards [hYanti] with ω hω
    have hYmeas : Measurable (fun t => Y t ω) := hω.measurable
    have htail : ∀ s, rationalRightSupTail (fun t => Y t ω) s =
        ∫⁻ t in Set.Ioi s, Y t ω ∂lebesgueNNRealM :=
      fun s => rationalRightSupTail_eq_antitone_tail (fun t => Y t ω) hω s
    have hIntegrand : (fun s => Y s ω *
        (∫⁻ t in Set.Ioi s, Y t ω ∂lebesgueNNRealM) ^ k) =ᵐ[
          lebesgueNNRealM] fun s =>
            rationalRightSup (fun t => Y t ω) s *
              (rationalRightSupTail (fun t => Y t ω) s) ^ k := by
      filter_upwards [rationalRightSup_ae_eq hω] with s hs
      rw [hs, (htail s).symm]
    calc
      (∫⁻ s, Y s ω ∂lebesgueNNRealM) ^ (k + 1) =
          (k + 1 : ℝ≥0∞) * ∫⁻ s, Y s ω *
            (∫⁻ t in Set.Ioi s, Y t ω ∂lebesgueNNRealM) ^ k
              ∂lebesgueNNRealM := lintegral_pow_succ_eq_mul_futureTail k
                (fun t => Y t ω) hYmeas
      _ = (k + 1 : ℝ≥0∞) * ∫⁻ s,
            rationalRightSup (fun t => Y t ω) s *
              (rationalRightSupTail (fun t => Y t ω) s) ^ k
                ∂lebesgueNNRealM := by rw [lintegral_congr_ae hIntegrand]
  rw [lintegral_congr_ae hEq]
  rw [lintegral_const_mul' (k + 1 : ℝ≥0∞) _ (by simp)]

/-- One factorial moment recurrence in `ENNReal`; finite denominator factors
may be zero. -/
theorem ennreal_factorial_step (k : ℕ) (p a : ℝ≥0∞)
    (hp : p ≠ ⊤) (ha : a ≠ ⊤) :
    (k + 1 : ℝ≥0∞) * ((Nat.factorial k : ℝ≥0∞) / p) * (1 / a) =
      (Nat.factorial (k + 1) : ℝ≥0∞) / (p * a) := by
  calc
    (k + 1 : ℝ≥0∞) * ((Nat.factorial k : ℝ≥0∞) / p) * (1 / a) =
        (k + 1 : ℝ≥0∞) *
          ((Nat.factorial k : ℝ≥0∞) * p⁻¹) * (a⁻¹ * 1) := by
            simp only [ENNReal.div_eq_inv_mul, one_div]
            ring
    _ = (p * a)⁻¹ *
          ((k + 1 : ℝ≥0∞) * (Nat.factorial k : ℝ≥0∞)) := by
            rw [ENNReal.mul_inv (Or.inr ha) (Or.inl hp)]
            ac_rfl
    _ = (Nat.factorial (k + 1) : ℝ≥0∞) / (p * a) := by
          rw [ENNReal.div_eq_inv_mul]
          simp only [Nat.factorial_succ, Nat.cast_mul]
          simp only [Nat.cast_add, Nat.cast_one]

/-- The fixed-time Markov factorization integrated over the path identity for
an arbitrary positive power. -/
theorem killedMarkov_power_moment_decomposition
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
    (m : ℝ≥0∞)
    (hmom : ∀ t, ∫⁻ ω, halfExp (X t ω) ∂P = m ^ (t : ℝ))
    (hmle : m ≤ 1) (hmpos : 0 < m) (hmtop : m ≠ ⊤) (k : ℕ) :
    ∫⁻ ω, (∫⁻ s, halfExp (X s ω) ∂lebesgueNNRealM) ^ (k + 1) ∂P =
      (k + 1 : ℝ≥0∞) * ∫⁻ s,
        (∫⁻ ω, halfExp (X s ω) ^ (k + 1) ∂P) *
          (∫⁻ ω, (∫⁻ t, halfExp (X t ω) ∂lebesgueNNRealM) ^ k ∂P)
            ∂lebesgueNNRealM := by
  let Y : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω => halfExp (X t ω)
  have hYm : ∀ t, Measurable (Y t) := fun t => halfExp_measurable.comp (hXm t)
  have hYanti : ∀ᵐ ω ∂P, Antitone fun t => Y t ω := by
    filter_upwards [hX0] with ω hω
    intro s t hst
    exact halfExp_antitone (hω.2 hst)
  have hpathIdentity := lintegral_process_pow_succ_eq_rationalTail
    (P := P) Y hYanti k
  have hYpath : Measurable (fun ω : Ω => fun t => Y t ω) := measurable_pi_iff.2 hYm
  have hRmeas : Measurable (fun p : Ω × ℝ≥0 =>
      rationalRightSup (fun t => Y t p.1) p.2) := by
    exact measurable_rationalRightSup.comp <| Measurable.prodMk
      measurable_snd (hYpath.comp measurable_fst)
  have hTailMeas : Measurable (fun p : Ω × ℝ≥0 =>
      rationalRightSupTail (fun t => Y t p.1) p.2) :=
    measurable_process_rationalRightSupTail Y hYm
  have hFmeas : Measurable (fun p : Ω × ℝ≥0 =>
      rationalRightSup (fun t => Y t p.1) p.2 *
        (rationalRightSupTail (fun t => Y t p.1) p.2) ^ k) :=
    hRmeas.mul (hTailMeas.pow_const k)
  have hswap := lintegral_swap_probLebesgueNNReal (P := P)
    (fun p : Ω × ℝ≥0 => rationalRightSup (fun t => Y t p.1) p.2 *
      (rationalRightSupTail (fun t => Y t p.1) p.2) ^ k) hFmeas
  have hfixed (s : ℝ≥0) :
      ∫⁻ ω, rationalRightSup (fun t => Y t ω) s *
        (rationalRightSupTail (fun t => Y t ω) s) ^ k ∂P =
      (∫⁻ ω, Y s ω ^ (k + 1) ∂P) *
        (∫⁻ ω, (∫⁻ t, Y t ω ∂lebesgueNNRealM) ^ k ∂P) := by
    have hpoint := rationalRightSup_eq_process_ae_of_moment Y hYm hYanti
      m (by simpa only [Y] using hmom) hmle hmpos hmtop s
    have htail : (fun ω => rationalRightSupTail (fun t => Y t ω) s) =ᵐ[P]
        fun ω => ∫⁻ t in Set.Ioi s, Y t ω ∂lebesgueNNRealM := by
      filter_upwards [hYanti] with ω hω
      exact rationalRightSupTail_eq_antitone_tail (fun t => Y t ω) hω s
    have htailPow : (fun ω =>
        (rationalRightSupTail (fun t => Y t ω) s) ^ k) =ᵐ[P]
        fun ω => (∫⁻ t in Set.Ioi s, Y t ω ∂lebesgueNNRealM) ^ k := by
      filter_upwards [htail] with ω hω
      rw [hω]
    have hfactor := killedMarkov_fixedTime_tail_factor_pow
      X hXm hX0 hmarkov s k
    calc
      ∫⁻ ω, rationalRightSup (fun t => Y t ω) s *
          (rationalRightSupTail (fun t => Y t ω) s) ^ k ∂P =
          ∫⁻ ω, Y s ω *
            (∫⁻ t in Set.Ioi s, Y t ω ∂lebesgueNNRealM) ^ k ∂P :=
              lintegral_congr_ae (hpoint.mul htailPow)
      _ = (∫⁻ ω, Y s ω ^ (k + 1) ∂P) *
          (∫⁻ ω, (∫⁻ t, Y t ω ∂lebesgueNNRealM) ^ k ∂P) := by
            simpa only [Y] using hfactor
  calc
    ∫⁻ ω, (∫⁻ s, Y s ω ∂lebesgueNNRealM) ^ (k + 1) ∂P =
        (k + 1 : ℝ≥0∞) * ∫⁻ ω,
          ∫⁻ s, rationalRightSup (fun t => Y t ω) s *
            (rationalRightSupTail (fun t => Y t ω) s) ^ k
              ∂lebesgueNNRealM ∂P := hpathIdentity
    _ = (k + 1 : ℝ≥0∞) * ∫⁻ s,
          ∫⁻ ω, rationalRightSup (fun t => Y t ω) s *
            (rationalRightSupTail (fun t => Y t ω) s) ^ k ∂P
              ∂lebesgueNNRealM := by rw [hswap]
    _ = (k + 1 : ℝ≥0∞) * ∫⁻ s,
          (∫⁻ ω, Y s ω ^ (k + 1) ∂P) *
            (∫⁻ ω, (∫⁻ t, Y t ω ∂lebesgueNNRealM) ^ k ∂P)
              ∂lebesgueNNRealM := by
            congr 1
            apply lintegral_congr
            exact hfixed
    _ = _ := by simp only [Y]

/-- The factorial/product moment formula follows by induction from the
arbitrary-power Markov decomposition and the process moment curves. -/
theorem killedMarkov_integral_moment_formula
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
    (hmom : ∀ (j : ℕ) (t : ℝ≥0),
      ∫⁻ ω, halfExp (X t ω) ^ j ∂P =
        (∫⁻ ω, halfExp (X 1 ω) ^ j ∂P) ^ (t : ℝ))
    (hmle : ∀ j : ℕ, ∫⁻ ω, halfExp (X 1 ω) ^ j ∂P ≤ 1)
    (k : ℕ)
    (hpos : ∀ j ∈ Finset.Icc 1 k,
      0 < ∫⁻ ω, halfExp (X 1 ω) ^ j ∂P) :
    ∫⁻ ω, (∫⁻ s, halfExp (X s ω) ∂lebesgueNNRealM) ^ k ∂P =
      (Nat.factorial k : ℝ≥0∞) / ∏ j ∈ Finset.Icc 1 k,
        ENNReal.ofReal (-Real.log
          (∫⁻ ω, halfExp (X 1 ω) ^ j ∂P).toReal) := by
  let M : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ ω, (∫⁻ s, halfExp (X s ω) ∂lebesgueNNRealM) ^ n ∂P
  let a : ℕ → ℝ≥0∞ := fun j =>
    ENNReal.ofReal (-Real.log
      (∫⁻ ω, halfExp (X 1 ω) ^ j ∂P).toReal)
  let D : ℕ → ℝ≥0∞ := fun n => ∏ j ∈ Finset.Icc 1 n, a j
  have hmom1 (t : ℝ≥0) :
      ∫⁻ ω, halfExp (X t ω) ∂P =
        (∫⁻ ω, halfExp (X 1 ω) ∂P) ^ (t : ℝ) := by
    simpa only [pow_one] using hmom 1 t
  induction k with
  | zero =>
      simp
  | succ k ih =>
      have hposPrev : ∀ j ∈ Finset.Icc 1 k,
          0 < ∫⁻ ω, halfExp (X 1 ω) ^ j ∂P := by
        intro j hj
        apply hpos j
        have hj' := Finset.mem_Icc.mp hj
        exact Finset.mem_Icc.mpr ⟨hj'.1, le_trans hj'.2 (Nat.le_succ k)⟩
      have hMprev := ih hposPrev
      have hMprev' : M k = (Nat.factorial k : ℝ≥0∞) / D k := by
        simpa [M, D, a] using hMprev
      let Y : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω => halfExp (X t ω)
      let m : ℝ≥0∞ := ∫⁻ ω, halfExp (X 1 ω) ∂P
      let mNext : ℝ≥0∞ := ∫⁻ ω, halfExp (X 1 ω) ^ (k + 1) ∂P
      let aNext : ℝ≥0∞ := a (k + 1)
      have hmpos : 0 < m := by
        simpa [m, pow_one] using hpos 1
          (Finset.mem_Icc.mpr ⟨by norm_num, Nat.one_le_iff_ne_zero.mpr (by omega)⟩)
      have hmle' : m ≤ 1 := by simpa [m] using hmle 1
      have hmtop : m ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hmle' ENNReal.one_lt_top)
      have hmNextPos : 0 < mNext := by
        apply hpos (k + 1)
        exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hmNextLe : mNext ≤ 1 := by simpa [mNext] using hmle (k + 1)
      have hmNextTop : mNext ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt hmNextLe ENNReal.one_lt_top)
      have hYmeas : ∀ t, Measurable (Y t) := by
        intro t
        exact halfExp_measurable.comp (hXm t)
      have hYanti : ∀ᵐ ω ∂P, Antitone fun t => Y t ω := by
        filter_upwards [hX0] with ω hω
        intro s t hst
        exact halfExp_antitone (hω.2 hst)
      have hmom1Y : ∀ t, ∫⁻ ω, Y t ω ∂P = m ^ (t : ℝ) := by
        intro t
        simpa only [Y, m] using hmom1 t
      have hYpowMeas : ∀ t, Measurable (fun ω => Y t ω ^ (k + 1)) := by
        intro t
        exact (hYmeas t).pow_const (k + 1)
      have hYpowAnti : ∀ᵐ ω ∂P, Antitone fun t => Y t ω ^ (k + 1) := by
        filter_upwards [hYanti] with ω hω
        intro s t hst
        exact pow_le_pow_left (hω hst) (k + 1)
      have hmomNextY : ∀ t, ∫⁻ ω, Y t ω ^ (k + 1) ∂P =
          mNext ^ (t : ℝ) := by
        intro t
        simpa only [Y, mNext] using hmom (k + 1) t
      have htime := lintegral_time_process_moment
        (fun t ω => Y t ω ^ (k + 1)) hYpowMeas hYpowAnti
        mNext hmomNextY hmNextLe hmNextPos hmNextTop
      have hcurveMeas : Measurable (fun t : ℝ≥0 =>
          ∫⁻ ω, Y t ω ^ (k + 1) ∂P) := by
        have hcurve : Measurable (fun t : ℝ≥0 => mNext ^ (t : ℝ)) := by
          have hreal : 0 < mNext.toReal := ENNReal.toReal_pos hmNextPos.ne' hmNextTop
          have hrealMeas : Measurable (fun t : ℝ≥0 => mNext.toReal ^ (t : ℝ)) :=
            (Real.continuous_const_rpow hreal.ne').measurable.comp measurable_coe_nnreal_real
          have heq : (fun t : ℝ≥0 => mNext ^ (t : ℝ)) =
              fun t : ℝ≥0 => ENNReal.ofReal (mNext.toReal ^ (t : ℝ)) := by
            funext t
            rw [← ENNReal.ofReal_toReal hmNextTop,
              ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
              ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
          rw [heq]
          exact ENNReal.measurable_ofReal.comp hrealMeas
        convert hcurve using 1
        funext t
        exact hmomNextY t
      have hdecomp := killedMarkov_power_moment_decomposition
        X hXm hX0 hmarkov m (by simpa only [Y] using hmom1Y) hmle' hmpos hmtop k
      have hrec : M (k + 1) =
          (k + 1 : ℝ≥0∞) * M k * (1 / aNext) := by
        calc
          M (k + 1) = (k + 1 : ℝ≥0∞) *
              ∫⁻ s, (∫⁻ ω, Y s ω ^ (k + 1) ∂P) * M k
                ∂lebesgueNNRealM := by
                  simpa only [M, Y, pow_one] using hdecomp
          _ = (k + 1 : ℝ≥0∞) *
                (∫⁻ s, (∫⁻ ω, Y s ω ^ (k + 1) ∂P)
                  ∂lebesgueNNRealM) * M k := by
                rw [lintegral_mul_const _ hcurveMeas]
                ac_rfl
          _ = (k + 1 : ℝ≥0∞) * M k * (1 / aNext) := by
                rw [htime]
                simp [aNext, a, mNext, mul_assoc, mul_left_comm, mul_comm]
      have hDtop : D k ≠ ⊤ := by
        apply ENNReal.prod_ne_top
        intro j hj
        exact ENNReal.ofReal_ne_top
      have hAnextTop : aNext ≠ ⊤ := ENNReal.ofReal_ne_top
      have hDstep : D (k + 1) = D k * aNext := by
        simp only [D, aNext]
        rw [Finset.prod_Icc_succ_top (by omega)]
      calc
        M (k + 1) = (k + 1 : ℝ≥0∞) * M k * (1 / aNext) := hrec
        _ = (k + 1 : ℝ≥0∞) *
            ((Nat.factorial k : ℝ≥0∞) / D k) * (1 / aNext) := by
              rw [hMprev']
        _ = (Nat.factorial (k + 1) : ℝ≥0∞) / (D k * aNext) :=
              ennreal_factorial_step k (D k) aNext hDtop hAnextTop
        _ = (Nat.factorial (k + 1) : ℝ≥0∞) / D (k + 1) := by rw [hDstep]

end LISPowerLaw.Proofs.Subordinator

end
