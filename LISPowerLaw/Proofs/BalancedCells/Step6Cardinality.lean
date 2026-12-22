module

public import Mathlib
public import LISPowerLaw.Proofs.BalancedCells.SelectedMinima
public import LISPowerLaw.Proofs.BalancedCells.Step4GridCoverCount
public import LISPowerLaw.Proofs.Lemma22.GraphLIS
public import LISPowerLaw.Proofs.GateStatements.W3

@[expose] public section

namespace LISPowerLaw.Proofs.BalancedCells

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

theorem finite_gridIndicesMeeting_sUnion_of_finite_ordConnected
    (ε : Set.Ioi (0 : ℝ)) (𝒞 : Set (Set I)) (h𝒞 : 𝒞.Finite)
    (hconn : ∀ C ∈ 𝒞, C.OrdConnected) :
    (gridIndicesMeeting ε (⋃₀ 𝒞)).Finite := by
  have heq : gridIndicesMeeting ε (⋃₀ 𝒞) = ⋃ C ∈ 𝒞, gridIndicesMeeting ε C := by
    ext i
    simp only [gridIndicesMeeting, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨x, hxGrid, hxUnion⟩
      rcases Set.mem_sUnion.mp hxUnion with ⟨C, hC, hxC⟩
      exact ⟨C, hC, ⟨x, hxGrid, hxC⟩⟩
    · rintro ⟨C, hC, x, hxGrid, hxC⟩
      exact ⟨x, hxGrid, Set.mem_sUnion.mpr ⟨C, hC, hxC⟩⟩
  rw [heq]
  exact h𝒞.biUnion fun C hC => finite_gridIndicesMeeting_ordConnected ε C (hconn C hC)


theorem finset_card_le_card_image_mul_of_fiber_bound
    {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → β) (M : ℝ)
    (hfiber : ∀ b ∈ s.image g,
      ((s.filter fun a => g a = b).card : ℝ) ≤ M) :
    (s.card : ℝ) ≤ (s.image g).card * M := by
  rw [Finset.card_eq_sum_card_image g s]
  calc
    (∑ b ∈ s.image g, (s.filter fun a => g a = b).card : ℕ) =
        ∑ b ∈ s.image g, ((s.filter fun a => g a = b).card : ℝ) := by norm_cast
    _ ≤ ∑ b ∈ s.image g, M := by
      apply Finset.sum_le_sum
      intro b hb
      exact hfiber b hb
    _ = (s.image g).card * M := by simp [mul_comm]


theorem eventually_step6_index_positive (δ : Set.Ioi (0 : ℝ)) {ζ : ℝ} (hζ1 : ζ < 1) :
    ∀ᶠ n : ℕ in atTop,
      0 < ⌊(δ : ℝ) * Real.log (1 / (n : ℝ) ^ (-1 + ζ))⌋₊ := by
  have hα : 0 < 1 - ζ := by linarith
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - ζ)) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) ^ (1 - ζ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hpow
  have hscale := hlog.const_mul_atTop δ.2
  filter_upwards [hscale.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (1 : ℕ)] with n hnlog hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have harg : 1 / (n : ℝ) ^ (-1 + ζ) = (n : ℝ) ^ (1 - ζ) := by
    rw [show -1 + ζ = -(1 - ζ) by ring, Real.rpow_neg (le_of_lt hnR) (1 - ζ)]
    simp
  rw [harg]
  exact Nat.floor_pos.2 (by linarith)

end LISPowerLaw.Proofs.BalancedCells

end
