module

public import Mathlib
public import LISPowerLaw.Proofs.BalancedCells.GridCover
public import LISPowerLaw.Proofs.BalancedCells.CellGeometry
public import LISPowerLaw.Proofs.Regularity.RationalLocalMinima
public import LISPowerLaw.Frozen.D109_retainedIndices

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem step4_grid_cover_count (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hU : HasLaw (fun ω i => U i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hU_ind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) (fun ω i => U i ω) P)
    (K : (n : ℕ) → Ω → Set (Fin n)) (r : Set.Ioo (1 / 2 : ℝ) 1) (n k : ℕ)
    (ε : Set.Ioi (0 : ℝ)) :
    ∀ᵐ ω ∂P,
      ((Set.ncard {i : ℕ | (gridCell ε i ∩
          ⋃ j ∈ retainedIndices (e ω) (s ω) r (fun i : Fin n => U i ω) (K n ω) k,
            balancedCell (e ω) (s ω) r (U j ω) k).Nonempty} : ℕ) : ℝ) ≤
        2 * ((Set.ncard {j : Fin n |
          (volume (balancedCell (e ω) (s ω) r (U j ω) k)).toReal < (ε : ℝ)} : ℕ) : ℝ) +
        3 * (volume (⋃ j ∈ retainedIndices (e ω) (s ω) r (fun i : Fin n => U i ω) (K n ω) k,
            balancedCell (e ω) (s ω) r (U j ω) k)).toReal / (ε : ℝ) := by
  classical
  let _ := hp0
  let _ := hp1
  let _ := hs
  let _ := hU
  let _ := hes
  let _ := hU_ind
  have hprops := LISPowerLaw.Proofs.Regularity.ae_localMin_strict_distinct he_meas he
  filter_upwards [hprops] with ω hf
  let R := retainedIndices (e ω) (s ω) r (fun i : Fin n => U i ω) (K n ω) k
  let C : Fin n → Set I := fun j => balancedCell (e ω) (s ω) r (U j ω) k
  let 𝒞 : Set (Set I) := {A | ∃ j : Fin n, j ∈ R ∧ C j = A}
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
    · simpa [hτ] using
        LISPowerLaw.Proofs.FragmentCells.ordConnected_taggedCell (e ω) (U j ω)
          (nthBalancedNegHeight (e ω) (s ω) r (U j ω) k).toReal
  have hdisj : 𝒞.PairwiseDisjoint id := by
    intro A hA B hB hAB
    rcases hA with ⟨j, hj, rfl⟩
    rcases hB with ⟨l, hl, rfl⟩
    rcases balancedCell_eq_or_disjoint (e ω) hf (s ω) r k (U j ω) (U l ω) with heq | hdisj
    · exact False.elim (hAB heq)
    · exact hdisj
  let Jsmall : Set (Fin n) := {j | j ∈ R ∧ (volume (C j)).toReal < (ε : ℝ)}
  have hJsmall : Jsmall.Finite := Set.toFinite _
  have hsmall_eq : {A ∈ 𝒞 | (volume A).toReal < (ε : ℝ)} = C '' Jsmall := by
    ext A
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hsmall⟩
      exact ⟨j, ⟨hj, hsmall⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hsmall⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, hsmall⟩
  have hsmall_card :
      (Set.ncard {A ∈ 𝒞 | (volume A).toReal < (ε : ℝ)} : ℝ) ≤
        (Set.ncard {j : Fin n | (volume (C j)).toReal < (ε : ℝ)} : ℝ) := by
    have hnat : ({A ∈ 𝒞 | (volume A).toReal < (ε : ℝ)}).ncard ≤
        ({j : Fin n | (volume (C j)).toReal < (ε : ℝ)}).ncard := by
      rw [hsmall_eq]
      exact le_trans (Set.ncard_image_le hJsmall) (Set.ncard_le_ncard (by
        intro j hj
        exact hj.2))
    exact_mod_cast hnat
  have hUnion : ⋃₀ 𝒞 = ⋃ j ∈ R, C j := by
    ext x
    simp only [Set.mem_sUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨A, ⟨j, hj, rfl⟩, hx⟩
      exact ⟨j, hj, hx⟩
    · rintro ⟨j, hj, hx⟩
      exact ⟨C j, ⟨j, hj, rfl⟩, hx⟩
  have hcover := LISPowerLaw.Proofs.BalancedCells.grid_cover_lemma ε 𝒞 h𝒞 hconn hdisj
  have hcover' := hcover
  rw [hUnion] at hcover'
  have hcard := hsmall_card
  have hcard' :
      2 * ((Set.ncard {A ∈ 𝒞 | (volume A).toReal < (ε : ℝ)} : ℕ) : ℝ) ≤
        2 * ((Set.ncard {j : Fin n | (volume (C j)).toReal < (ε : ℝ)} : ℕ) : ℝ) := by
    exact mul_le_mul_of_nonneg_left hcard (by norm_num)
  calc
    _ ≤ 2 * ((Set.ncard {A ∈ 𝒞 | (volume A).toReal < (ε : ℝ)} : ℕ) : ℝ) +
        3 * (volume (⋃ j ∈ R, C j)).toReal / (ε : ℝ) := hcover'
    _ ≤ 2 * ((Set.ncard {j : Fin n | (volume (C j)).toReal < (ε : ℝ)} : ℕ) : ℝ) +
        3 * (volume (⋃ j ∈ R, C j)).toReal / (ε : ℝ) := by nlinarith [hcard']

end LISPowerLaw.Proofs.BalancedCells

end
