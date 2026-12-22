module

public import Mathlib
public import LISPowerLaw.Proofs.BalancedCells.Step6Cardinality
public import LISPowerLaw.Proofs.BalancedCells.RetainedLIS
public import LISPowerLaw.Proofs.GateStatements.W3
public import LISPowerLaw.Proofs.LawTransfer.LISChoice

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedCells

universe u

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal



theorem not_isLocalMin_of_isRegularPoint {f : I → ℝ} {t : I}
    (ht : IsRegularPoint f t) : ¬ IsLocalMin f t := by
  intro hlocal
  change ∀ᶠ x : I in 𝓝 t, f t ≤ f x at hlocal
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hlocal
  obtain ⟨t₁, h₁, h₂, h₃⟩ := (ht ε hε).1
  have hdist : dist t₁ t < ε := by
    change |(t₁ : ℝ) - (t : ℝ)| < ε
    rw [abs_lt]
    constructor
    · linarith
    · have h₂R : (t₁ : ℝ) < (t : ℝ) := by exact_mod_cast h₂
      linarith
  have hlocal₁ : f t ≤ f t₁ := hball (Metric.mem_ball.mpr hdist)
  exact (not_le_of_gt h₃) hlocal₁


theorem step6_card_retained_le_of_gates (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw (fun ω i => U i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P)
    (K : (n : ℕ) → Ω → Set (Fin n)) (r : Set.Ioo (1 / 2 : ℝ) 1) (δ : Set.Ioi (0 : ℝ))
    (ζ : ℝ) (_hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (h132 : LISPowerLaw.Proofs.GateStatements.nthBalancedNegHeight_lt_top.{u}) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 1 ≤ n, ∀ᵐ ω ∂P,
      (∀ k : ℕ, ((Set.ncard {j : Fin n | U j ω ∈
          gridCell ⟨(n : ℝ) ^ (-1 + ζ), Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _⟩ k} : ℕ) :
            ℝ) < (n : ℝ) ^ (2 * ζ)) →
      ((Set.ncard (retainedIndices (e ω) (s ω) r (fun i : Fin n => U i ω) (K n ω)
          ⌊(δ : ℝ) * Real.log (1 / (n : ℝ) ^ (-1 + ζ))⌋₊) : ℕ) : ℝ) ≤
        ((Set.ncard {i : ℕ |
          (gridCell ⟨(n : ℝ) ^ (-1 + ζ), Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _⟩ i ∩
          ⋃ j ∈ retainedIndices (e ω) (s ω) r (fun i : Fin n => U i ω) (K n ω)
              ⌊(δ : ℝ) * Real.log (1 / (n : ℝ) ^ (-1 + ζ))⌋₊,
            balancedCell (e ω) (s ω) r (U j ω)
              ⌊(δ : ℝ) * Real.log (1 / (n : ℝ) ^ (-1 + ζ))⌋₊).Nonempty} : ℕ) : ℝ) *
          (n : ℝ) ^ (2 * ζ) := by
  classical
  let _ := p
  let _ := hp0
  let _ := hp1
  let _ := hs
  let _ := hes
  have hheC : Measurable e := LISPowerLaw.Proofs.Regularity.measurable_continuous_sample he_meas
  have hR1 : ∀ᵐ ω ∂P, volume {t : I | ¬ IsRegularPoint (e ω) t} = 0 :=
    LISPowerLaw.Proofs.Regularity.ae_volume_not_isRegularPoint he_meas he
  have hUindC : IndepFun (fun ω => (e ω, s ω)) (fun ω i => U i ω) P :=
    LISPowerLaw.Proofs.LawTransfer.indepFun_continuousState_of_raw e s U hU_ind
  have hIndexPos := eventually_step6_index_positive δ hζ1
  filter_upwards [hIndexPos] with n hnIndex
  intro hn
  let k : ℕ := ⌊(δ : ℝ) * Real.log (1 / (n : ℝ) ^ (-1 + ζ))⌋₊
  have hk : 0 < k := by simpa [k] using hnIndex
  have hregular : ∀ᵐ ω ∂P, ∀ j : Fin n, IsRegularPoint (e ω) (U j ω) := by
    apply ae_all_iff.2
    intro j
    exact LISPowerLaw.Proofs.Lemma22.ae_sampled_point_regular e s U hheC hs.aemeasurable
      hU hUindC hR1 j
  have hprops := LISPowerLaw.Proofs.Regularity.ae_localMin_strict_distinct he_meas he
  have hfinite : ∀ᵐ ω ∂P, ∀ j : Fin n,
      nthBalancedNegHeight (e ω) (s ω) r (U j ω) k < ⊤ := by
    let Pi : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
    apply ae_all_iff.2
    intro j
    have hEvalLaw : HasLaw (fun v : ℕ → I => v j) (volume : Measure I) (P := Pi) := by
      refine ⟨(measurable_pi_apply (j : ℕ)).aemeasurable, ?_⟩
      simpa [Pi] using
        (Measure.infinitePi_map_eval (μ := fun _ : ℕ => (volume : Measure I)) (i := (j : ℕ)))
    have hUj : HasLaw (fun ω => U j ω) (volume : Measure I) P := by
      convert hEvalLaw.comp hU using 1
      rfl
    have hUjInd : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
        (fun ω => U j ω) P := by
      exact hU_ind.comp measurable_id (measurable_pi_apply (j : ℕ))
    exact h132 p hp0 hp1 P e s (fun ω => U j ω) he_meas he hs hes hUj hUjInd r k
  filter_upwards [hregular, hfinite, hprops] with ω hωreg hωfinite hωprops
  intro hocc
  let R : Set (Fin n) := retainedIndices (e ω) (s ω) r
    (fun i : Fin n => U i ω) (K n ω) k
  let C : Fin n → Set I := fun j => balancedCell (e ω) (s ω) r (U j ω) k
  let 𝒞 : Set (Set I) := {A | ∃ j : Fin n, j ∈ R ∧ C j = A}
  have hcell : ∀ j ∈ R, U j ω ∈ C j := by
    intro j hj
    exact mem_balancedCell_of_nth_ne_top_of_not_localMin
      (e ω) hωprops (s ω) r hk
      (not_isLocalMin_of_isRegularPoint (hωreg j))
      (ne_of_lt (hωfinite j))
  have h𝒞 : 𝒞.Finite := by
    apply (Set.finite_range C).subset
    intro A hA
    rcases hA with ⟨j, hj, rfl⟩
    exact ⟨j, rfl⟩
  have hconn : ∀ A ∈ 𝒞, A.OrdConnected := by
    intro A hA
    rcases hA with ⟨j, hj, rfl⟩
    change (if nthBalancedNegHeight (e ω) (s ω) r (U j ω) k = ⊤ ∨
        nthBalancedNegHeight (e ω) (s ω) r (U j ω) k = ⊥ then ∅ else
          taggedCell (e ω) (U j ω) (nthBalancedNegHeight (e ω) (s ω) r (U j ω) k).toReal).OrdConnected
    by_cases hτ : nthBalancedNegHeight (e ω) (s ω) r (U j ω) k = ⊤ ∨
        nthBalancedNegHeight (e ω) (s ω) r (U j ω) k = ⊥
    · simpa [hτ] using (Set.ordConnected_empty : (∅ : Set I).OrdConnected)
    · simpa [hτ] using LISPowerLaw.Proofs.FragmentCells.ordConnected_taggedCell
        (e ω) (U j ω) (nthBalancedNegHeight (e ω) (s ω) r (U j ω) k).toReal
  have hUnion : ⋃₀ 𝒞 = ⋃ j ∈ R, C j := by
    ext x
    simp only [Set.mem_sUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨A, ⟨j, hj, rfl⟩, hx⟩
      exact ⟨j, hj, hx⟩
    · rintro ⟨j, hj, hx⟩
      exact ⟨C j, ⟨j, hj, rfl⟩, hx⟩
  let ε : Set.Ioi (0 : ℝ) := ⟨(n : ℝ) ^ (-1 + ζ), Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _⟩
  let G : Set ℕ := gridIndicesMeeting ε (⋃₀ 𝒞)
  have hG : G.Finite := by
    exact finite_gridIndicesMeeting_sUnion_of_finite_ordConnected ε 𝒞 h𝒞 hconn
  let g : Fin n → ℕ := fun j => ⌊(U j ω : ℝ) / (ε : ℝ)⌋₊
  have hggrid (j : Fin n) : U j ω ∈ gridCell ε (g j) := by
    have hu0 : 0 ≤ (U j ω : ℝ) / (ε : ℝ) :=
      div_nonneg (by exact_mod_cast (U j ω).property.1) ε.2.le
    have hfloor := Nat.floor_le hu0
    have hfloor' := Nat.lt_floor_add_one ((U j ω : ℝ) / (ε : ℝ))
    constructor
    · dsimp [g]
      exact (le_div_iff₀ ε.2).1 hfloor
    · dsimp [g]
      exact (div_lt_iff₀ ε.2).1 hfloor'
  let S : Finset (Fin n) := (Set.toFinite R).toFinset
  have hImage : (S.image g : Set ℕ) ⊆ G := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    have hjR : j ∈ R := by simpa [S, R] using hj
    change (gridCell ε (g j) ∩ ⋃₀ 𝒞).Nonempty
    refine ⟨U j ω, hggrid j, ?_⟩
    exact Set.mem_sUnion.mpr ⟨C j, ⟨j, hjR, rfl⟩, hcell j hjR⟩
  have hFib (i : ℕ) (hi : i ∈ S.image g) :
      ((S.filter fun j => g j = i).card : ℝ) ≤ (n : ℝ) ^ (2 * ζ) := by
    have hsub : ((S.filter fun j => g j = i : Finset (Fin n)) : Set (Fin n)) ⊆
        {j : Fin n | U j ω ∈ gridCell ε i} := by
      intro j hj
      have hj' : j ∈ S.filter fun j => g j = i := by simpa using hj
      have hji := (Finset.mem_filter.mp hj').2
      simpa [hji] using hggrid j
    have hfiniteOcc : ({j : Fin n | U j ω ∈ gridCell ε i}).Finite :=
      Set.finite_univ.subset (by intro j hj; exact Set.mem_univ j)
    have hcard := Set.ncard_le_ncard hsub hfiniteOcc
    have hcast : ((S.filter fun j => g j = i).card : ℝ) ≤
        ((Set.ncard {j : Fin n | U j ω ∈ gridCell ε i} : ℕ) : ℝ) := by
      simpa using (by exact_mod_cast hcard)
    exact le_trans hcast (le_of_lt (hocc i))
  have hcount := finset_card_le_card_image_mul_of_fiber_bound S g
    ((n : ℝ) ^ (2 * ζ)) hFib
  have hGcount : ((S.image g).card : ℝ) ≤ (G.ncard : ℝ) := by
    have hle := Set.ncard_le_ncard hImage hG
    have hnat : (S.image g).card ≤ G.ncard := by
      simpa only [Set.ncard_coe_finset] using hle
    exact_mod_cast hnat
  have hRcard : ((R.ncard : ℕ) : ℝ) = (S.card : ℝ) := by
    exact congrArg (fun q : ℕ => (q : ℝ))
      (Set.ncard_eq_toFinset_card R (Set.toFinite R))
  have hGunion : (⋃₀ 𝒞) = ⋃ j ∈ R, C j := hUnion
  have hfinal : ((R.ncard : ℕ) : ℝ) ≤ (G.ncard : ℝ) * (n : ℝ) ^ (2 * ζ) := by
    calc
      ((R.ncard : ℕ) : ℝ) = (S.card : ℝ) := hRcard
      _ ≤ (S.image g).card * (n : ℝ) ^ (2 * ζ) := hcount
      _ ≤ (G.ncard : ℝ) * (n : ℝ) ^ (2 * ζ) :=
        mul_le_mul_of_nonneg_right hGcount (Real.rpow_nonneg (by positivity) _)
  simpa [G, ε, k, R, C, S, gridIndicesMeeting, hUnion] using hfinal
