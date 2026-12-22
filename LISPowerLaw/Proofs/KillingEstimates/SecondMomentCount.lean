module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Proofs.GateStatements.W2
public import LISPowerLaw.Proofs.GateLemmas.InfrastructureW2

/-!
T159 expands the square of the survival count into ordered coordinate pairs. The diagonal terms
are bounded by T157, the off-diagonal terms by T158, and `lambdaLower_spec` gives the exponent
comparison needed to absorb the first moment into the second-moment scale.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.KillingEstimates

universe u

open Classical in
private theorem integrable_square_count_and_integral {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (E : Fin n → Set Ω)
    (hE : ∀ i j : Fin n, NullMeasurableSet (E i ∩ E j) P) :
    Integrable (fun ω => (((Finset.univ : Finset (Fin n)).filter fun i => ω ∈ E i).card : ℝ) ^ 2) P ∧
      ∫ ω, (((Finset.univ : Finset (Fin n)).filter fun i => ω ∈ E i).card : ℝ) ^ 2 ∂P =
        ∑ i : Fin n, ∑ j : Fin n, (P (E i ∩ E j)).toReal := by
  classical
  let f : Fin n → Ω → ℝ := fun i => (E i).indicator fun _ => 1
  let g : Fin n → Fin n → Ω → ℝ := fun i j => (E i ∩ E j).indicator fun _ => 1
  have hf : ∀ i, Integrable (f i) P := by
    intro i
    have hi : NullMeasurableSet (E i) P := by
      have := hE i i
      simpa using this
    exact (integrable_indicator_iff₀ hi).2 (integrable_const 1).integrableOn
  have hg : ∀ i j, Integrable (g i j) P := by
    intro i j
    exact (integrable_indicator_iff₀ (hE i j)).2 (integrable_const 1).integrableOn
  have hcount : (fun ω => (((Finset.univ : Finset (Fin n)).filter fun i => ω ∈ E i).card : ℝ)) =
      fun ω => ∑ i : Fin n, f i ω := by
    funext ω
    simp only [f, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Set.indicator]
    norm_num
  have hprod : ∀ i j ω, f i ω * f j ω = g i j ω := by
    intro i j ω
    by_cases hi : ω ∈ E i <;> by_cases hj : ω ∈ E j <;> simp [f, g, hi, hj]
  have hsq : (fun ω => (((Finset.univ : Finset (Fin n)).filter fun i => ω ∈ E i).card : ℝ) ^ 2) =
      fun ω => ∑ i : Fin n, ∑ j : Fin n, g i j ω := by
    funext ω
    have hc := congrFun hcount ω
    calc
      (((Finset.univ : Finset (Fin n)).filter fun i => ω ∈ E i).card : ℝ) ^ 2 =
          (∑ i : Fin n, f i ω) ^ 2 := by rw [hc]
      _ = ∑ i : Fin n, ∑ j : Fin n, g i j ω := by
        rw [sq, Finset.sum_mul_sum]
        simp_rw [hprod]
  have hsumInt : ∀ i, Integrable (fun ω => ∑ j : Fin n, g i j ω) P := by
    intro i
    exact integrable_finsetSum _ (fun j hj => hg i j)
  constructor
  · rw [hsq]
    exact integrable_finsetSum _ (fun i hi => hsumInt i)
  · rw [hsq, integral_finsetSum _ (fun i hi => hsumInt i)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum _ (fun j hj => hg i j)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [integral_indicator₀ (hE i j), setIntegral_const]
    simp [measureReal_def]

open Classical in
private theorem integrable_count_and_integral {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (E : Fin n → Set Ω) (hE : ∀ i, NullMeasurableSet (E i) P) :
    Integrable (fun ω => (((Finset.univ : Finset (Fin n)).filter fun i => ω ∈ E i).card : ℝ)) P ∧
      ∫ ω, (((Finset.univ : Finset (Fin n)).filter fun i => ω ∈ E i).card : ℝ) ∂P =
        ∑ i : Fin n, (P (E i)).toReal := by
  classical
  let f : Fin n → Ω → ℝ := fun i => (E i).indicator fun _ => 1
  have hf : ∀ i, Integrable (f i) P := by
    intro i
    exact (integrable_indicator_iff₀ (hE i)).2 (integrable_const 1).integrableOn
  have hcount : (fun ω => (((Finset.univ : Finset (Fin n)).filter fun i => ω ∈ E i).card : ℝ)) =
      fun ω => ∑ i : Fin n, f i ω := by
    funext ω
    simp only [f, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Set.indicator]
    norm_num
  constructor
  · rw [hcount]
    exact integrable_finsetSum _ (fun i hi => hf i)
  · rw [hcount, integral_finsetSum _ (fun i hi => hf i)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_indicator₀ (hE i), setIntegral_const]
    simp [measureReal_def]

theorem lwbound_second_moment_count_of_gates (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hV : HasLaw (fun ω i => V i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hVind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => V i ω) P)
    (h156 : GateStatements.survival_measurableSet)
    (h157 : GateStatements.lwbound_first_moment_count.{u})
    (h158 : GateStatements.lwbound_second_moment_pair.{u}) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (n : ℕ) (hn : 0 < n), N ≤ n →
      Integrable (fun ω => (((Finset.univ : Finset (Fin n)).filter fun i : Fin n =>
          (taggedHittingTime (e ω) (V i ω) ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr hn)⟩ :
            EReal) < taggedKillingHeight (e ω) (s ω) (V i ω)).card : ℝ) ^ 2) P ∧
      ∫ ω, (((Finset.univ : Finset (Fin n)).filter fun i : Fin n =>
          (taggedHittingTime (e ω) (V i ω) ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr hn)⟩ :
            EReal) < taggedKillingHeight (e ω) (s ω) (V i ω)).card : ℝ) ^ 2 ∂P ≤
        c * (n : ℝ) ^ (2 * alphaStar ⟨p, hp0, hp1⟩) := by
  classical
  let hFirst := h157 p hp0 hp1 P e s V he_meas he hs hes hV hVind
  let hPair := h158 p hp0 hp1 P e s V he_meas he hs hes hV hVind
  obtain ⟨c₁, C₁, hc₁, hC₁, N₁, hFirstN⟩ := hFirst
  obtain ⟨C₂, hC₂, N₂, hPairN⟩ := hPair
  let N := max N₁ N₂
  let C := C₁ + C₂
  refine ⟨C, by positivity, N, ?_⟩
  intro n hn hN
  let ε : Set.Ioi (0 : ℝ) := ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr hn)⟩
  let E : Fin n → Set Ω := fun i => {ω |
    ((taggedHittingTime (e ω) (V i ω) ε : EReal) <
      taggedKillingHeight (e ω) (s ω) (V i ω))}
  let X : Ω → ℝ := fun ω => (((Finset.univ : Finset (Fin n)).filter fun i : Fin n => ω ∈ E i).card : ℝ)
  have hN₁ : N₁ ≤ n := le_trans (Nat.le_max_left _ _) hN
  have hN₂ : N₂ ≤ n := le_trans (Nat.le_max_right _ _) hN
  obtain ⟨hXint, hXmean, hXupper⟩ := hFirstN n hn hN₁
  have hFirstInt : Integrable X P := by simpa [X, E, ε] using hXint
  have hFirstMeanUpper : ∫ ω, X ω ∂P < C₁ * (n : ℝ) ^ alphaStar ⟨p, hp0, hp1⟩ := by
    simpa [X, E, ε] using hXupper
  have hFirstNonneg : 0 ≤ ∫ ω, X ω ∂P := integral_nonneg fun ω => Nat.cast_nonneg _
  obtain ⟨A, hA, hTrace⟩ := h156 ε
  let state : Ω → (I → ℝ) × (ℕ → Sign) := fun ω => ((fun t => e ω t), s ω)
  have hstate : AEMeasurable state P :=
    (Measurable.of_eval he_meas).aemeasurable.prodMk hs.aemeasurable
  obtain ⟨hMarg, _⟩ := GateLemmas.sample_marginals P e s V hV hVind
  let assoc : ((I → ℝ) × (ℕ → Sign)) × I → (I → ℝ) × (ℕ → Sign) × I :=
    fun z => (z.1.1, z.1.2, z.2)
  have hassoc : Measurable assoc := by fun_prop
  let B : Set (((I → ℝ) × (ℕ → Sign)) × I) := {z | assoc z ∈ A}
  have hB : MeasurableSet B := hA.preimage hassoc
  have hEi : ∀ i : Fin n, E i = {ω | (state ω, V (i : ℕ) ω) ∈ B} := by
    intro i
    ext ω
    change ((taggedHittingTime (e ω) (V (i : ℕ) ω) ε : EReal) <
      taggedKillingHeight (e ω) (s ω) (V (i : ℕ) ω)) ↔ assoc (state ω, V (i : ℕ) ω) ∈ A
    exact (hTrace (e ω) (s ω) (V (i : ℕ) ω)).symm
  have hJoint : ∀ i : Fin n, AEMeasurable (fun ω => (state ω, V (i : ℕ) ω)) P := by
    intro i
    obtain ⟨hUi, hIndi⟩ := hMarg (i : ℕ)
    exact (hIndi.symm.hasLaw_prod (hasLaw_map hstate) hUi).aemeasurable
  have hPairs : ∀ i j : Fin n, NullMeasurableSet (E i ∩ E j) P := by
    intro i j
    rw [hEi i, hEi j]
    exact (hJoint i).nullMeasurableSet_preimage hB |>.inter
      ((hJoint j).nullMeasurableSet_preimage hB)
  have hMoment := integrable_square_count_and_integral P n E hPairs
  have hXsqInt : Integrable (fun ω => X ω ^ 2) P := by
    convert hMoment.1 using 1
    funext ω
    dsimp [X]
    exact congrArg (fun s : Finset (Fin n) => (s.card : ℝ) ^ 2)
      (Finset.ext fun i => by simp)
  have hXsqIntegral : ∫ ω, X ω ^ 2 ∂P = ∑ i : Fin n, ∑ j : Fin n, (P (E i ∩ E j)).toReal := by
    calc
      ∫ ω, X ω ^ 2 ∂P =
          ∫ ω, (((Finset.univ : Finset (Fin n)).filter fun i => ω ∈ E i).card : ℝ) ^ 2 ∂P := by
            apply integral_congr_ae
            filter_upwards with ω
            dsimp [X]
      _ = ∑ i : Fin n, ∑ j : Fin n, (P (E i ∩ E j)).toReal := by
            convert hMoment.2 using 1
            congr 1
            funext ω
            exact congrArg (fun s : Finset (Fin n) => (s.card : ℝ) ^ 2)
              (Finset.ext fun i => by simp)
  let a : ℝ := alphaStar ⟨p, hp0, hp1⟩
  let m : ℝ := (n : ℝ) ^ a
  have hSpec := lambdaLower_spec ⟨p, hp0, hp1⟩
  obtain ⟨⟨hlambda0, hlambdaHalf⟩, _⟩ := hSpec
  have ha : 1 / 2 < a := by dsimp [a, alphaStar]; linarith
  have hm : 0 < m := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hmexp : (n : ℝ) ^ (2 * a) = m ^ 2 := by
    dsimp [m]
    calc
      (n : ℝ) ^ (2 * a) = (n : ℝ) ^ (a * 2) := by congr 1; ring
      _ = ((n : ℝ) ^ a) ^ (2 : ℝ) := Real.rpow_mul (Nat.cast_nonneg n) a 2
      _ = ((n : ℝ) ^ a) ^ (2 : ℕ) := by norm_num [Real.rpow_natCast]
  have hnPow : 1 ≤ (n : ℝ) ^ a := by
    exact Real.one_le_rpow (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hn))) (by linarith)
  have hEmeas : ∀ i : Fin n, NullMeasurableSet (E i) P := by
    intro i
    have := hPairs i i
    simpa using this
  have hCountMoment := integrable_count_and_integral P n E hEmeas
  have hdiag : ∑ i : Fin n, (P (E i ∩ E i)).toReal ≤ C₁ * m := by
    have hdiagEq : ∑ i : Fin n, (P (E i ∩ E i)).toReal = ∫ ω, X ω ∂P := by
      calc
        ∑ i : Fin n, (P (E i ∩ E i)).toReal = ∑ i : Fin n, (P (E i)).toReal := by
          apply Finset.sum_congr rfl
          intro i hi
          simp
        _ = ∫ ω, (((Finset.univ : Finset (Fin n)).filter fun i => ω ∈ E i).card : ℝ) ∂P := by
          convert hCountMoment.2.symm using 1
          congr 1
          funext ω
          exact congrArg (fun s : Finset (Fin n) => (s.card : ℝ))
            (Finset.ext fun i => by simp)
        _ = ∫ ω, X ω ∂P := by
          apply integral_congr_ae
          filter_upwards with ω
          dsimp [X]
    rw [hdiagEq]
    exact le_of_lt hFirstMeanUpper
  have hpairBound : ∀ i j : Fin n, i ≠ j →
      (P (E i ∩ E j)).toReal ≤ C₂ * (n : ℝ) ^ (2 * a - 2) := by
    intro i j hij
    have hbound := hPairN n hn hN₂ i j hij
    have hreal := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hbound
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    change (P {ω | ((taggedHittingTime (e ω) (V i ω) ε : EReal) < taggedKillingHeight (e ω) (s ω) (V i ω)) ∧
      ((taggedHittingTime (e ω) (V j ω) ε : EReal) < taggedKillingHeight (e ω) (s ω) (V j ω))}).toReal ≤
        C₂ * (n : ℝ) ^ (2 * a - 2)
    simpa [a, ε] using hreal
  let q : Fin n → Fin n → ℝ := fun i j => (P (E i ∩ E j)).toReal
  have hqoff : ∀ i j, i ≠ j → q i j ≤ C₂ * (n : ℝ) ^ (2 * a - 2) := by
    intro i j hij
    exact hpairBound i j hij
  have hsumSplit : (∑ i : Fin n, ∑ j : Fin n, q i j) =
      ∑ i : Fin n, (q i i + ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j ≠ i), q i j) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun j => j = i)]
    simp [Finset.sum_filter]
  have hoffSingle : ∀ i : Fin n,
      (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j ≠ i), q i j) ≤
        (n : ℝ) * (C₂ * (n : ℝ) ^ (2 * a - 2)) := by
    intro i
    calc
      (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j ≠ i), q i j) ≤
          ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j ≠ i),
            C₂ * (n : ℝ) ^ (2 * a - 2) := by
              apply Finset.sum_le_sum
              intro j hj
              exact hqoff i j (Ne.symm (Finset.mem_filter.mp hj).2)
      _ = (((Finset.univ : Finset (Fin n)).filter (fun j => j ≠ i)).card : ℝ) *
            (C₂ * (n : ℝ) ^ (2 * a - 2)) := by simp
      _ ≤ (n : ℝ) * (C₂ * (n : ℝ) ^ (2 * a - 2)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  have hsumBound : (∑ i : Fin n, ∑ j : Fin n, q i j) ≤
      (∑ i : Fin n, q i i) + (n : ℝ) * ((n : ℝ) * (C₂ * (n : ℝ) ^ (2 * a - 2))) := by
    rw [hsumSplit]
    calc
      ∑ i : Fin n, (q i i + ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j ≠ i), q i j) ≤
          ∑ i : Fin n, (q i i + (n : ℝ) * (C₂ * (n : ℝ) ^ (2 * a - 2))) := by
            apply Finset.sum_le_sum
            intro i hi
            exact add_le_add_right (hoffSingle i) (q i i)
      _ = (∑ i : Fin n, q i i) + (n : ℝ) * ((n : ℝ) * (C₂ * (n : ℝ) ^ (2 * a - 2))) := by
            simp [Finset.sum_add_distrib]
  have hscale : (n : ℝ) * ((n : ℝ) * (C₂ * (n : ℝ) ^ (2 * a - 2))) = C₂ * m ^ 2 := by
    calc
      (n : ℝ) * ((n : ℝ) * (C₂ * (n : ℝ) ^ (2 * a - 2))) =
          C₂ * ((n : ℝ) ^ 2 * (n : ℝ) ^ (2 * a - 2)) := by ring
      _ = C₂ * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (2 * a - 2)) := by
          exact congrArg (fun z : ℝ => C₂ * (z * (n : ℝ) ^ (2 * a - 2)))
            (Real.rpow_natCast (n : ℝ) 2).symm
      _ = C₂ * (n : ℝ) ^ (2 * a) := by
          exact congrArg (fun z : ℝ => C₂ * z)
            ((Real.rpow_add (Nat.cast_pos.mpr hn) 2 (2 * a - 2)).symm.trans
              (by congr 1; ring))
      _ = C₂ * m ^ 2 := by rw [hmexp]
  have hfinal : ∫ ω, X ω ^ 2 ∂P ≤ (C₁ + C₂) * m ^ 2 := by
    rw [hXsqIntegral]
    calc
      ∑ i : Fin n, ∑ j : Fin n, q i j ≤
          (∑ i : Fin n, q i i) + (n : ℝ) * ((n : ℝ) * (C₂ * (n : ℝ) ^ (2 * a - 2))) := hsumBound
      _ ≤ C₁ * m + C₂ * m ^ 2 := by
          rw [← hscale]
          exact add_le_add hdiag le_rfl
      _ ≤ (C₁ + C₂) * m ^ 2 := by nlinarith [hC₁, hC₂, hnPow, hm]
  refine ⟨hXsqInt, ?_⟩
  simpa [X, E, ε, C, a, hmexp] using hfinal

end LISPowerLaw.Proofs.KillingEstimates

end
