module

public import LISPowerLaw.Proofs.Subordinator.KilledMarkovFirstMoment

@[expose] public section

namespace LISPowerLaw.Proofs.Subordinator

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

/-- Future-tail integral of the rational right-supremum path version. -/
noncomputable def rationalRightSupTail (x : ℝ≥0 → ℝ≥0∞) (s : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ t, if s < t then rationalRightSup x t else 0 ∂lebesgueNNRealM

/-- Joint measurability in the start time and rational path of the future-tail
integral. -/
theorem measurable_rationalRightSupTail :
    Measurable (fun p : ℝ≥0 × (ℝ≥0 → ℝ≥0∞) =>
      rationalRightSupTail p.2 p.1) := by
  let H : (ℝ≥0 × (ℝ≥0 → ℝ≥0∞)) × ℝ≥0 → ℝ≥0∞ := fun q =>
    if q.1.1 < q.2 then rationalRightSup q.1.2 q.2 else 0
  have hcond : MeasurableSet {q :
      (ℝ≥0 × (ℝ≥0 → ℝ≥0∞)) × ℝ≥0 | q.1.1 < q.2} :=
    measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd
  have hpath : Measurable (fun q :
      (ℝ≥0 × (ℝ≥0 → ℝ≥0∞)) × ℝ≥0 => rationalRightSup q.1.2 q.2) :=
    measurable_rationalRightSup.comp <| Measurable.prodMk measurable_snd
      (measurable_snd.comp measurable_fst)
  have hH : Measurable H := Measurable.ite hcond hpath measurable_const
  unfold rationalRightSupTail
  change Measurable (fun p : ℝ≥0 × (ℝ≥0 → ℝ≥0∞) =>
    ∫⁻ t, H (p, t) ∂lebesgueNNRealM)
  exact Measurable.lintegral_prod_right' hH

theorem rationalRightSupTail_eq_setIntegral (x : ℝ≥0 → ℝ≥0∞) (s : ℝ≥0) :
    rationalRightSupTail x s =
      ∫⁻ t in Set.Ioi s, rationalRightSup x t ∂lebesgueNNRealM := by
  rw [rationalRightSupTail,
    show (fun t : ℝ≥0 => if s < t then rationalRightSup x t else 0) =
      (Set.Ioi s).indicator (fun t => rationalRightSup x t) by
        funext t
        by_cases ht : s < t <;> simp [ht]]
  exact lintegral_indicator measurableSet_Ioi _

/-- On an antitone path, the rationally regularized future tail equals the
ordinary future tail. -/
theorem rationalRightSupTail_eq_antitone_tail
    (x : ℝ≥0 → ℝ≥0∞) (hx : Antitone x) (s : ℝ≥0) :
    rationalRightSupTail x s =
      ∫⁻ t in Set.Ioi s, x t ∂lebesgueNNRealM := by
  rw [rationalRightSupTail_eq_setIntegral]
  apply lintegral_congr_ae
  exact ae_restrict_of_ae (rationalRightSup_ae_eq hx)

/-- Joint measurability of the rational future tail for a coordinatewise
measurable stochastic process. -/
theorem measurable_process_rationalRightSupTail
    {Ω : Type*} [MeasurableSpace Ω]
    (Y : ℝ≥0 → Ω → ℝ≥0∞) (hYm : ∀ t, Measurable (Y t)) :
    Measurable (fun p : Ω × ℝ≥0 =>
      rationalRightSupTail (fun t => Y t p.1) p.2) := by
  have hYpath : Measurable (fun ω : Ω => fun t => Y t ω) :=
    measurable_pi_iff.2 hYm
  exact (measurable_rationalRightSupTail).comp <| Measurable.prodMk
    measurable_snd (hYpath.comp measurable_fst)
/-- Tonelli's theorem with the two coordinates in either order when the
probability space is the first factor and Lebesgue time is the second. -/
theorem lintegral_swap_probLebesgueNNReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Ω × ℝ≥0 → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, ∫⁻ s, F (ω, s) ∂lebesgueNNRealM ∂P =
      ∫⁻ s, ∫⁻ ω, F (ω, s) ∂P ∂lebesgueNNRealM := by
  calc
    ∫⁻ ω, ∫⁻ s, F (ω, s) ∂lebesgueNNRealM ∂P =
        ∫⁻ p, F p ∂P.prod lebesgueNNRealM :=
          (lintegral_prod _ hF.aemeasurable).symm
    _ = ∫⁻ p : ℝ≥0 × Ω, F p.swap ∂lebesgueNNRealM.prod P := by
          rw [← Measure.prod_swap]
          exact lintegral_map hF measurable_swap
    _ = ∫⁻ s, ∫⁻ ω, F (ω, s) ∂P ∂lebesgueNNRealM :=
          lintegral_prod _ (hF.comp measurable_swap).aemeasurable
/-- Tonelli on a strict-order region with different functions in the two
coordinates. -/
theorem lintegral_strictOrder_eq_lintegral_tail_of
    (f g : ℝ≥0 → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ p in {p : ℝ≥0 × ℝ≥0 | p.1 < p.2}, f p.1 * g p.2
        ∂lebesgueNNRealM.prod lebesgueNNRealM =
      ∫⁻ s, f s * (∫⁻ t in Set.Ioi s, g t ∂lebesgueNNRealM)
        ∂lebesgueNNRealM := by
  let L : Set (ℝ≥0 × ℝ≥0) := {p | p.1 < p.2}
  let F : ℝ≥0 × ℝ≥0 → ℝ≥0∞ := fun p => f p.1 * g p.2
  have hL : MeasurableSet L := measurableSet_lt measurable_fst measurable_snd
  have hF : Measurable F := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hinner (s : ℝ≥0) :
      ∫⁻ t, L.indicator F (s, t) ∂lebesgueNNRealM =
        f s * (∫⁻ t in Set.Ioi s, g t ∂lebesgueNNRealM) := by
    have hpoint : (fun t => L.indicator F (s, t)) =
        fun t => (Set.Ioi s).indicator (fun t => f s * g t) t := by
      funext t
      by_cases hst : s < t <;> simp [L, F, hst]
    rw [hpoint]
    have hpoint' : (fun t => (Set.Ioi s).indicator (fun t => f s * g t) t) =
        fun t => f s * (Set.Ioi s).indicator g t := by
      funext t
      by_cases hst : s < t <;> simp [hst]
    rw [hpoint', lintegral_const_mul (f s) (hg.indicator measurableSet_Ioi),
      lintegral_indicator measurableSet_Ioi]
  calc
    ∫⁻ p in {p : ℝ≥0 × ℝ≥0 | p.1 < p.2}, f p.1 * g p.2
        ∂lebesgueNNRealM.prod lebesgueNNRealM =
      ∫⁻ p, L.indicator F p ∂lebesgueNNRealM.prod lebesgueNNRealM := by
        rw [show {p : ℝ≥0 × ℝ≥0 | p.1 < p.2} = L by rfl,
          lintegral_indicator hL F]
    _ = ∫⁻ s, ∫⁻ t, L.indicator F (s, t) ∂lebesgueNNRealM
        ∂lebesgueNNRealM := lintegral_prod _ (hF.indicator hL).aemeasurable
    _ = ∫⁻ s, f s * (∫⁻ t in Set.Ioi s, g t ∂lebesgueNNRealM)
        ∂lebesgueNNRealM := by
          apply lintegral_congr
          exact hinner

/-- The same ordered product integral, sliced by its later time. -/
theorem lintegral_strictOrder_eq_prefix_of
    (f g : ℝ≥0 → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ p in {p : ℝ≥0 × ℝ≥0 | p.1 < p.2}, f p.1 * g p.2
        ∂lebesgueNNRealM.prod lebesgueNNRealM =
      ∫⁻ t, g t * (∫⁻ s in Set.Iio t, f s ∂lebesgueNNRealM)
        ∂lebesgueNNRealM := by
  let L : Set (ℝ≥0 × ℝ≥0) := {p | p.1 < p.2}
  let U : Set (ℝ≥0 × ℝ≥0) := {p | p.2 < p.1}
  let F : ℝ≥0 × ℝ≥0 → ℝ≥0∞ := fun p => f p.1 * g p.2
  have hL : MeasurableSet L := measurableSet_lt measurable_fst measurable_snd
  have hU : MeasurableSet U := measurableSet_lt measurable_snd measurable_fst
  have hF : Measurable F := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hswap : Measure.map Prod.swap
      (lebesgueNNRealM.prod lebesgueNNRealM) =
        lebesgueNNRealM.prod lebesgueNNRealM := Measure.prod_swap
  have hswapInt : ∫⁻ p in L, F p ∂lebesgueNNRealM.prod lebesgueNNRealM =
      ∫⁻ p, U.indicator (fun q => f q.2 * g q.1) p
        ∂lebesgueNNRealM.prod lebesgueNNRealM := by
    rw [← lintegral_indicator hL F]
    calc
      ∫⁻ p, L.indicator F p ∂lebesgueNNRealM.prod lebesgueNNRealM =
          ∫⁻ p, L.indicator F p ∂Measure.map Prod.swap
            (lebesgueNNRealM.prod lebesgueNNRealM) := by rw [hswap]
      _ = ∫⁻ p, L.indicator F p.swap ∂lebesgueNNRealM.prod lebesgueNNRealM :=
            lintegral_map (hF.indicator hL) measurable_swap
      _ = ∫⁻ p, U.indicator (fun q => f q.2 * g q.1) p
            ∂lebesgueNNRealM.prod lebesgueNNRealM := by
              apply lintegral_congr
              intro p
              by_cases hp : p.2 < p.1 <;> simp [L, U, F, hp, Prod.swap]
  calc
    ∫⁻ p in {p : ℝ≥0 × ℝ≥0 | p.1 < p.2}, f p.1 * g p.2
        ∂lebesgueNNRealM.prod lebesgueNNRealM =
      ∫⁻ p, U.indicator (fun q => f q.2 * g q.1) p
        ∂lebesgueNNRealM.prod lebesgueNNRealM := by
          simpa only [L, F] using hswapInt
    _ = ∫⁻ t, ∫⁻ s, U.indicator (fun q => f q.2 * g q.1) (t, s)
        ∂lebesgueNNRealM ∂lebesgueNNRealM :=
          lintegral_prod _ ((hf.comp measurable_snd).mul (hg.comp measurable_fst)
            |>.indicator hU).aemeasurable
    _ = ∫⁻ t, g t * (∫⁻ s in Set.Iio t, f s ∂lebesgueNNRealM)
        ∂lebesgueNNRealM := by
          apply lintegral_congr
          intro t
          have hpoint : (fun s => U.indicator (fun q => f q.2 * g q.1) (t, s)) =
              fun s => (Set.Iio t).indicator (fun s => f s * g t) s := by
            funext s
            by_cases hst : s < t <;> simp [U, hst]
          rw [hpoint]
          have hpoint' : (fun s => (Set.Iio t).indicator (fun s => f s * g t) s) =
              fun s => g t * (Set.Iio t).indicator f s := by
            funext s
            by_cases hst : s < t <;> simp [hst, mul_comm]
          rw [hpoint', lintegral_const_mul (g t)
            (hf.indicator measurableSet_Iio), lintegral_indicator measurableSet_Iio]
/-- Splitting a Lebesgue integral at one point; the singleton boundary is
null. -/
theorem lintegral_eq_prefix_add_tail
    (f : ℝ≥0 → ℝ≥0∞) (hf : Measurable f) (t : ℝ≥0) :
    ∫⁻ s, f s ∂lebesgueNNRealM =
      (∫⁻ s in Set.Iio t, f s ∂lebesgueNNRealM) +
        ∫⁻ s in Set.Ioi t, f s ∂lebesgueNNRealM := by
  have hsingle : lebesgueNNRealM {t} = 0 := by
    rw [lebesgueNNRealM, measurableEmbedding_nnreal_toReal.comap_apply]
    simp
  have hIciIoi : Set.Ici t =ᵐ[lebesgueNNRealM] Set.Ioi t := by
    change ∀ᵐ s ∂lebesgueNNRealM, (s ∈ Set.Ici t ↔ s ∈ Set.Ioi t)
    rw [ae_iff]
    apply measure_mono_null _ hsingle
    intro s hs
    change ¬(t ≤ s ↔ t < s) at hs
    have hle := not_iff.mp hs
    by_cases hts : t ≤ s
    · have hnlt : ¬ t < s := by
        intro hlt
        exact hs ⟨fun _ => hlt, fun _ => hts⟩
      have heq : s = t := le_antisymm (le_of_not_gt hnlt) hts
      simp [heq]
    · have hlt : t < s := hle.mp hts
      exact (hts hlt.le).elim
  have hpoint : f = fun s => (Set.Iio t).indicator f s + (Set.Ici t).indicator f s := by
    funext s
    by_cases hst : s < t
    · simp [hst]
    · have hle : t ≤ s := le_of_not_gt hst
      simp [hst, hle]
  have hsplit : ∫⁻ s, f s ∂lebesgueNNRealM =
      (∫⁻ s in Set.Iio t, f s ∂lebesgueNNRealM) +
        ∫⁻ s in Set.Ici t, f s ∂lebesgueNNRealM := by
    calc
      ∫⁻ s, f s ∂lebesgueNNRealM =
          ∫⁻ s, (Set.Iio t).indicator f s + (Set.Ici t).indicator f s
            ∂lebesgueNNRealM := by
              exact congrArg (fun g => ∫⁻ s, g s ∂lebesgueNNRealM) hpoint
      _ = (∫⁻ s, (Set.Iio t).indicator f s ∂lebesgueNNRealM) +
          ∫⁻ s, (Set.Ici t).indicator f s ∂lebesgueNNRealM :=
            by rw [lintegral_add_left (hf.indicator measurableSet_Iio)]
      _ = _ := by
        rw [lintegral_indicator measurableSet_Iio,
          lintegral_indicator measurableSet_Ici]
  calc
    ∫⁻ s, f s ∂lebesgueNNRealM =
        (∫⁻ s in Set.Iio t, f s ∂lebesgueNNRealM) +
          ∫⁻ s in Set.Ici t, f s ∂lebesgueNNRealM := hsplit
    _ = (∫⁻ s in Set.Iio t, f s ∂lebesgueNNRealM) +
          ∫⁻ s in Set.Ioi t, f s ∂lebesgueNNRealM := by
          congr 1
          rw [Measure.restrict_congr_set hIciIoi]
end LISPowerLaw.Proofs.Subordinator

end
