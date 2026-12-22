module

public import Mathlib
public import LISPowerLaw.Frozen.D04_permLIS
public import LISPowerLaw.Frozen.D05_inducedPerm
public import LISPowerLaw.Frozen.D110_gridCell
public import LISPowerLaw.Frozen.D114_permLISOn
public import LISPowerLaw.Proofs.SampleCounts.CountIdentities

/-! Gate exports for the grid occupancy and selected-subsequence estimates. -/

@[expose] public section

namespace LISPowerLaw.Proofs.SampleCounts

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-
Proof plan:
1. Bound the volume of a grid cell by its mesh, using the subtype volume formula and the length
   of the corresponding real interval.
2. Specialize the upper-tail sample-count estimate to a constant Unit-valued `X` and the grid
   cell, then prove the scalar exponential inequality for T146.
3. Apply T146 in a finite/countable union bound and the grid range estimate for T147.
4. Lift any increasing subsequence of the selected induced permutation to an increasing
   subsequence of the full induced permutation for T174.
-/

theorem gridCell_volume_toReal_le (ε : Set.Ioi (0 : ℝ)) (k : ℕ) :
    (volume (gridCell ε k)).toReal ≤ (ε : ℝ) := by
  have himage : (Subtype.val : I → ℝ) '' gridCell ε k ⊆
      Set.Icc ((k : ℝ) * (ε : ℝ)) (((k : ℝ) + 1) * (ε : ℝ)) := by
    rintro _ ⟨u, hu, rfl⟩
    change (k : ℝ) * (ε : ℝ) ≤ (u : ℝ) ∧
      (u : ℝ) < ((k : ℝ) + 1) * (ε : ℝ) at hu
    exact ⟨hu.1, hu.2.le⟩
  have hmeasure : volume (gridCell ε k) ≤ ENNReal.ofReal (ε : ℝ) := by
    rw [unitInterval.volume_apply]
    calc
      volume ((Subtype.val : I → ℝ) '' gridCell ε k) ≤
          volume (Set.Icc ((k : ℝ) * (ε : ℝ)) (((k : ℝ) + 1) * (ε : ℝ))) :=
        measure_mono himage
      _ = ENNReal.ofReal (ε : ℝ) := by
        rw [Real.volume_Icc]
        congr 1
        ring
  have hreal : (volume (gridCell ε k)).toReal ≤ (ENNReal.ofReal (ε : ℝ)).toReal :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeasure
  rw [ENNReal.toReal_ofReal ε.property.le] at hreal
  exact hreal

theorem chern_bnd (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → I)
    (hU : HasLaw (fun ω i => U i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    P {ω | (n : ℝ) ^ (2 * ζ) ≤
        ((Set.ncard {j : Fin n | U j ω ∈
          gridCell ⟨(n : ℝ) ^ (-1 + ζ), Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _⟩ k} : ℕ) : ℝ)} ≤
      ENNReal.ofReal (Real.exp (Real.exp 1) * Real.exp (-((n : ℝ) ^ ζ))) := by
  let ε : Set.Ioi (0 : ℝ) :=
    ⟨(n : ℝ) ^ (-1 + ζ), Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _⟩
  let A : Set (Unit × I) := Set.univ ×ˢ gridCell ε k
  have hB : MeasurableSet (gridCell ε k) := by
    rw [gridCell]
    measurability
  have hA : MeasurableSet A := by
    exact MeasurableSet.univ.prod hB
  have hq : ∀ᵐ ω ∂P,
      (volume {t : I | (((), t) ∈ A)}).toReal ≤ (ε : ℝ) := by
    filter_upwards with ω
    dsimp [A]
    simp only [Set.mem_prod, Set.mem_univ, true_and]
    exact gridCell_volume_toReal_le ε k
  have hcount := measure_count_ge_le (fun _ : Ω => ()) U
    (measurable_const.aemeasurable) hU (indepFun_const_left () (fun ω i => U i ω))
    A hA (ε : ℝ) hq n ((n : ℝ) ^ (2 * ζ))
  have hcount' :
      P {ω | (n : ℝ) ^ (2 * ζ) ≤
        ((Set.ncard {j : Fin n | U j ω ∈ gridCell ε k} : ℕ) : ℝ)} ≤
        ENNReal.ofReal (Real.exp (-((n : ℝ) ^ (2 * ζ))) *
          Real.exp ((Real.exp 1 - 1) * n * (ε : ℝ))) := by
    simpa only [A, Set.mem_prod, Set.mem_univ, true_and] using hcount
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmesh :
      (n : ℝ) * (n : ℝ) ^ (-1 + ζ) = (n : ℝ) ^ ζ := by
    calc
      (n : ℝ) * (n : ℝ) ^ (-1 + ζ) =
          (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-1 + ζ) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (1 + (-1 + ζ)) := (Real.rpow_add hnR 1 (-1 + ζ)).symm
      _ = (n : ℝ) ^ ζ := by congr 1; ring
  have hthreshold : (n : ℝ) ^ (2 * ζ) = ((n : ℝ) ^ ζ) ^ 2 := by
    rw [show 2 * ζ = ζ * 2 by ring, Real.rpow_mul hnR.le ζ (2 : ℝ)]
    exact Real.rpow_natCast ((n : ℝ) ^ ζ) 2
  let y : ℝ := (n : ℝ) ^ ζ
  have hy : 0 < y := Real.rpow_pos_of_pos hnR ζ
  have hquad : 0 ≤ y ^ 2 - Real.exp 1 * y + Real.exp 1 := by
    have hgap : 0 < Real.exp 1 * (4 - Real.exp 1) :=
      mul_pos (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
    nlinarith [sq_nonneg (y - Real.exp 1 / 2), hgap]
  have hscalar :
      Real.exp (-((n : ℝ) ^ (2 * ζ))) *
          Real.exp ((Real.exp 1 - 1) * n * (ε : ℝ)) ≤
        Real.exp (Real.exp 1) * Real.exp (-y) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp_of_le
    rw [hthreshold, show (ε : ℝ) = (n : ℝ) ^ (-1 + ζ) from rfl]
    rw [show (Real.exp 1 - 1) * (n : ℝ) * (n : ℝ) ^ (-1 + ζ) =
      (Real.exp 1 - 1) * ((n : ℝ) * (n : ℝ) ^ (-1 + ζ)) by ring, hmesh]
    dsimp [y]
    nlinarith [hquad]
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) ^ (2 * ζ))) *
        Real.exp ((Real.exp 1 - 1) * n * (ε : ℝ))) := hcount'
    _ ≤ ENNReal.ofReal (Real.exp (Real.exp 1) * Real.exp (-y)) :=
      ENNReal.ofReal_le_ofReal hscalar
    _ = ENNReal.ofReal (Real.exp (Real.exp 1) * Real.exp (-((n : ℝ) ^ ζ))) := by
      rfl

theorem step5_grid_occupancy (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → I)
    (hU : HasLaw (fun ω i => U i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P) :
    Tendsto (fun n : ℕ => P {ω | ∃ (hn : 1 ≤ n) (k : ℕ), (n : ℝ) ^ (2 * ζ) ≤
      ((Set.ncard {j : Fin n | U j ω ∈
        gridCell ⟨(n : ℝ) ^ (-1 + ζ), Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _⟩ k} : ℕ) : ℝ)})
      atTop (𝓝 0) := by
  let bad : ℕ → Set Ω := fun n => {ω | ∃ (hn : 1 ≤ n) (k : ℕ),
    (n : ℝ) ^ (2 * ζ) ≤
      ((Set.ncard {j : Fin n | U j ω ∈
        gridCell ⟨(n : ℝ) ^ (-1 + ζ), Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _⟩ k} : ℕ) : ℝ)}
  let decay : ℕ → ℝ := fun n => (n : ℝ) ^ ζ
  let bound : ℕ → ℝ := fun n => ((n : ℝ) + 1) * Real.exp (Real.exp 1) * Real.exp (-(decay n))
  let upper : ℕ → ℝ := fun n =>
    (2 * Real.exp (Real.exp 1)) * (decay n) ^ (1 / ζ) * Real.exp (-(decay n))
  have hdecay : Tendsto decay atTop atTop := by
    dsimp [decay]
    exact (tendsto_rpow_atTop hζ0).comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto upper atTop (𝓝 0) := by
    have hbase := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / ζ) 1 one_pos
    have hbase' := hbase.comp hdecay
    simpa [upper, mul_assoc, mul_left_comm, mul_comm] using
      hbase'.const_mul (2 * Real.exp (Real.exp 1))
  have hbound : Tendsto bound atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) hsmall ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp [bound, decay]
      positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hpow : (decay n) ^ (1 / ζ) = (n : ℝ) := by
        dsimp [decay]
        rw [show 1 / ζ = ζ⁻¹ by ring, ← Real.rpow_mul (Nat.cast_nonneg n) ζ ζ⁻¹,
          show ζ * ζ⁻¹ = 1 by field_simp, Real.rpow_one]
      have hfactor : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * n)
      dsimp [bound, upper, decay]
      rw [hpow]
      calc
        ((n : ℝ) + 1) * Real.exp (Real.exp 1) * Real.exp (-((n : ℝ) ^ ζ))
            ≤ (2 * (n : ℝ)) * Real.exp (Real.exp 1) * Real.exp (-((n : ℝ) ^ ζ)) := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ = 2 * Real.exp (Real.exp 1) * (n : ℝ) * Real.exp (-((n : ℝ) ^ ζ)) := by ring
  have hprob : ∀ᶠ n : ℕ in atTop, P (bad n) ≤ ENNReal.ofReal (bound n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    let ε : Set.Ioi (0 : ℝ) := ⟨(n : ℝ) ^ (-1 + ζ), Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _⟩
    let cellBad : ℕ → Set Ω := fun k => {ω | (n : ℝ) ^ (2 * ζ) ≤
      ((Set.ncard {j : Fin n | U j ω ∈ gridCell ε k} : ℕ) : ℝ)}
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmesh : (n : ℝ) * (n : ℝ) ^ (-1 + ζ) = (n : ℝ) ^ ζ := by
      calc
        (n : ℝ) * (n : ℝ) ^ (-1 + ζ) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-1 + ζ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 + (-1 + ζ)) := (Real.rpow_add hnR 1 (-1 + ζ)).symm
        _ = (n : ℝ) ^ ζ := by congr 1; ring
    have hmesh_ge : 1 ≤ (n : ℝ) * (ε : ℝ) := by
      rw [show (ε : ℝ) = (n : ℝ) ^ (-1 + ζ) from rfl, hmesh]
      exact Real.one_le_rpow (by exact_mod_cast hn) hζ0.le
    have hthreshold : 0 < (n : ℝ) ^ (2 * ζ) := Real.rpow_pos_of_pos hnR _
    have hcover : bad n ⊆ ⋃ k ∈ Finset.range (n + 1), cellBad k := by
      rintro ω ⟨hn', k, hcount⟩
      have hn'e : hn' = hn := Subsingleton.elim _ _
      subst hn'
      by_cases hk : k ≤ n
      · exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), by
          simpa [cellBad, ε] using hcount⟩⟩
      · have hkn : n < k := Nat.lt_of_not_ge hk
        have hklower : 1 < (k : ℝ) * (ε : ℝ) := by
          have hkR : (n : ℝ) < (k : ℝ) := by exact_mod_cast hkn
          have heps : 0 < (ε : ℝ) := ε.property
          have hstrict : (n : ℝ) * (ε : ℝ) < (k : ℝ) * (ε : ℝ) := mul_lt_mul_of_pos_right hkR heps
          linarith
        have hempty : {j : Fin n | U j ω ∈ gridCell ε k} = ∅ := by
          ext j
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hj
          have hcell : U j ω ∈ gridCell ε k := hj
          change (k : ℝ) * (ε : ℝ) ≤ (U j ω : ℝ) ∧ _ at hcell
          have hu : (U j ω : ℝ) ≤ 1 := (U j ω).property.2
          linarith
        have hcountε : (n : ℝ) ^ (2 * ζ) ≤
            ((Set.ncard {j : Fin n | U j ω ∈ gridCell ε k} : ℕ) : ℝ) := by
          simpa [ε] using hcount
        have : (n : ℝ) ^ (2 * ζ) ≤ 0 := by
          simpa only [hempty, Set.ncard_empty, Nat.cast_zero] using hcountε
        exact (not_le_of_gt hthreshold this).elim
    have hunion : P (bad n) ≤ P (⋃ k ∈ Finset.range (n + 1), cellBad k) := measure_mono hcover
    have hfinite := measure_biUnion_finset_le (μ := P) (Finset.range (n + 1)) (fun k => cellBad k)
    have hcell : ∀ k ∈ Finset.range (n + 1), P (cellBad k) ≤
        ENNReal.ofReal (Real.exp (Real.exp 1) * Real.exp (-((n : ℝ) ^ ζ))) := by
      intro k hk
      simpa [cellBad, ε] using chern_bnd ζ hζ0 hζ1 P U hU n hn k
    have hsum : (∑ k ∈ Finset.range (n + 1), P (cellBad k)) ≤
        (n + 1 : ℕ) • ENNReal.ofReal (Real.exp (Real.exp 1) * Real.exp (-((n : ℝ) ^ ζ))) := by
      calc
        (∑ k ∈ Finset.range (n + 1), P (cellBad k)) ≤
            ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (Real.exp (Real.exp 1) * Real.exp (-((n : ℝ) ^ ζ))) := by
              apply Finset.sum_le_sum
              intro k hk
              exact hcell k hk
        _ = _ := by simp
    have hfinal : P (bad n) ≤ ENNReal.ofReal (bound n) := by
      calc
        P (bad n) ≤ P (⋃ k ∈ Finset.range (n + 1), cellBad k) := hunion
        _ ≤ ∑ k ∈ Finset.range (n + 1), P (cellBad k) := hfinite
        _ ≤ (n + 1 : ℕ) • ENNReal.ofReal (Real.exp (Real.exp 1) * Real.exp (-((n : ℝ) ^ ζ))) := hsum
        _ = ENNReal.ofReal (bound n) := by
          rw [← ENNReal.ofReal_nsmul]
          congr 1
          simp [bound, decay, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_assoc]
    exact hfinal
  have hbound_nonneg : ∀ n, 0 ≤ bound n := by intro n; positivity
  have hboundENN : Tendsto (fun n => ENNReal.ofReal (bound n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hbound
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0) := tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hboundENN
    (Eventually.of_forall fun _ => (bot_le : (0 : ℝ≥0∞) ≤ P (bad _))) hprob

theorem permLISOn_le_permLIS {n : ℕ} (z : Fin n → I × I) (C : Set I) :
    permLISOn z C ≤ permLIS (inducedPerm z) := by
  classical
  let selected : Finset (Fin n) := Finset.univ.filter fun i => (z i).1 ∈ C
  let m : ℕ := selected.card
  let e : Fin m ↪o Fin n := selected.orderEmbOfFin rfl
  let w : Fin m → I × I := fun i => z (e i)
  let sx : Equiv.Perm (Fin n) := Tuple.sort fun i => (z i).1
  let sy : Equiv.Perm (Fin n) := Tuple.sort fun i => (z i).2
  let tx : Equiv.Perm (Fin m) := Tuple.sort fun i => (w i).1
  let ty : Equiv.Perm (Fin m) := Tuple.sort fun i => (w i).2
  let rx : Fin m → Fin n := fun i => sx.symm (e (tx i))
  let ry : Fin m → Fin n := fun i => sy.symm (e (ty i))
  have hxrank : StrictMono rx := by
    intro i j hij
    have hsub := (Tuple.graphEquiv₂ (fun i : Fin m => (w i).1)).strictMono hij
    have hsubgraph : Tuple.graphEquiv₁ (fun i : Fin m => (w i).1) (tx i) <
        Tuple.graphEquiv₁ (fun i : Fin m => (w i).1) (tx j) := by
      simpa [tx, Tuple.graphEquiv₂_apply] using hsub
    have hpair : toLex ((w (tx i)).1, tx i) <
        toLex ((w (tx j)).1, tx j) := by
      exact Subtype.val_strictMono _ hsubgraph
    rcases Prod.Lex.toLex_lt_toLex.1 hpair with hval | ⟨hval, hidx⟩
    · have hp : toLex ((z (e (tx i))).1, e (tx i)) <
          toLex ((z (e (tx j))).1, e (tx j)) := Prod.Lex.toLex_lt_toLex.2 (Or.inl hval)
      have hfull : Tuple.graphEquiv₂ (fun i : Fin n => (z i).1) (rx i) <
          Tuple.graphEquiv₂ (fun i : Fin n => (z i).1) (rx j) := by
        calc
          Tuple.graphEquiv₂ (fun i : Fin n => (z i).1) (rx i) =
              Tuple.graphEquiv₁ (fun i : Fin n => (z i).1) (e (tx i)) := by
                simp [rx, sx, Tuple.sort]
          _ < Tuple.graphEquiv₁ (fun i : Fin n => (z i).1) (e (tx j)) := by
                change toLex ((z (e (tx i))).1, e (tx i)) <
                  toLex ((z (e (tx j))).1, e (tx j))
                exact hp
          _ = Tuple.graphEquiv₂ (fun i : Fin n => (z i).1) (rx j) := by
                simp [rx, sx, Tuple.sort]
      exact (Tuple.graphEquiv₂ (fun i : Fin n => (z i).1)).lt_iff_lt.mp hfull
    · have hp : toLex ((z (e (tx i))).1, e (tx i)) <
          toLex ((z (e (tx j))).1, e (tx j)) := Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨hval, e.strictMono hidx⟩)
      have hfull : Tuple.graphEquiv₂ (fun i : Fin n => (z i).1) (rx i) <
          Tuple.graphEquiv₂ (fun i : Fin n => (z i).1) (rx j) := by
        calc
          Tuple.graphEquiv₂ (fun i : Fin n => (z i).1) (rx i) =
              Tuple.graphEquiv₁ (fun i : Fin n => (z i).1) (e (tx i)) := by
                rw [Tuple.graphEquiv₂_apply]
                simp [rx, sx, Tuple.sort]
          _ < Tuple.graphEquiv₁ (fun i : Fin n => (z i).1) (e (tx j)) := by
                have hval : (Tuple.graphEquiv₁ (fun i : Fin n => (z i).1) (e (tx i))).val <
                    (Tuple.graphEquiv₁ (fun i : Fin n => (z i).1) (e (tx j))).val := by
                  change toLex ((z (e (tx i))).1, e (tx i)) <
                    toLex ((z (e (tx j))).1, e (tx j))
                  exact hp
                change (Tuple.graphEquiv₁ (fun i : Fin n => (z i).1) (e (tx i))).val <
                  (Tuple.graphEquiv₁ (fun i : Fin n => (z i).1) (e (tx j))).val
                exact hval
          _ = Tuple.graphEquiv₂ (fun i : Fin n => (z i).1) (rx j) := by
                rw [Tuple.graphEquiv₂_apply]
                simp [rx, sx, Tuple.sort]
      exact (Tuple.graphEquiv₂ (fun i : Fin n => (z i).1)).lt_iff_lt.mp hfull
  have hyrank : StrictMono ry := by
    intro i j hij
    have hsub := (Tuple.graphEquiv₂ (fun i : Fin m => (w i).2)).strictMono hij
    have hsubgraph : Tuple.graphEquiv₁ (fun i : Fin m => (w i).2) (ty i) <
        Tuple.graphEquiv₁ (fun i : Fin m => (w i).2) (ty j) := by
      simpa [ty, Tuple.graphEquiv₂_apply] using hsub
    have hpair : toLex ((w (ty i)).2, ty i) <
        toLex ((w (ty j)).2, ty j) := by
      exact Subtype.val_strictMono _ hsubgraph
    rcases Prod.Lex.toLex_lt_toLex.1 hpair with hval | ⟨hval, hidx⟩
    · have hp : toLex ((z (e (ty i))).2, e (ty i)) <
          toLex ((z (e (ty j))).2, e (ty j)) := Prod.Lex.toLex_lt_toLex.2 (Or.inl hval)
      have hfull : Tuple.graphEquiv₂ (fun i : Fin n => (z i).2) (ry i) <
          Tuple.graphEquiv₂ (fun i : Fin n => (z i).2) (ry j) := by
        calc
          Tuple.graphEquiv₂ (fun i : Fin n => (z i).2) (ry i) =
              Tuple.graphEquiv₁ (fun i : Fin n => (z i).2) (e (ty i)) := by
                simp [ry, sy, Tuple.sort]
          _ < Tuple.graphEquiv₁ (fun i : Fin n => (z i).2) (e (ty j)) := by
                change toLex ((z (e (ty i))).2, e (ty i)) <
                  toLex ((z (e (ty j))).2, e (ty j))
                exact hp
          _ = Tuple.graphEquiv₂ (fun i : Fin n => (z i).2) (ry j) := by
                simp [ry, sy, Tuple.sort]
      exact (Tuple.graphEquiv₂ (fun i : Fin n => (z i).2)).lt_iff_lt.mp hfull
    · have hp : toLex ((z (e (ty i))).2, e (ty i)) <
          toLex ((z (e (ty j))).2, e (ty j)) := Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨hval, e.strictMono hidx⟩)
      have hfull : Tuple.graphEquiv₂ (fun i : Fin n => (z i).2) (ry i) <
          Tuple.graphEquiv₂ (fun i : Fin n => (z i).2) (ry j) := by
        calc
          Tuple.graphEquiv₂ (fun i : Fin n => (z i).2) (ry i) =
              Tuple.graphEquiv₁ (fun i : Fin n => (z i).2) (e (ty i)) := by
                rw [Tuple.graphEquiv₂_apply]
                simp [ry, sy, Tuple.sort]
          _ < Tuple.graphEquiv₁ (fun i : Fin n => (z i).2) (e (ty j)) := by
                have hval : (Tuple.graphEquiv₁ (fun i : Fin n => (z i).2) (e (ty i))).val <
                    (Tuple.graphEquiv₁ (fun i : Fin n => (z i).2) (e (ty j))).val := by
                  change toLex ((z (e (ty i))).2, e (ty i)) <
                    toLex ((z (e (ty j))).2, e (ty j))
                  exact hp
                change (Tuple.graphEquiv₁ (fun i : Fin n => (z i).2) (e (ty i))).val <
                  (Tuple.graphEquiv₁ (fun i : Fin n => (z i).2) (e (ty j))).val
                exact hval
          _ = Tuple.graphEquiv₂ (fun i : Fin n => (z i).2) (ry j) := by
                rw [Tuple.graphEquiv₂_apply]
                simp [ry, sy, Tuple.sort]
      exact (Tuple.graphEquiv₂ (fun i : Fin n => (z i).2)).lt_iff_lt.mp hfull
  have hperm (i : Fin m) : inducedPerm z (rx i) = ry (inducedPerm w i) := by
    simp [inducedPerm, rx, ry, sx, sy, tx, ty]
  rw [show permLISOn z C = permLIS (inducedPerm w) from by
    simp [permLISOn, selected, m, e, w]]
  unfold permLIS
  apply Finset.sup_le
  intro S hS
  have hSmem := Finset.mem_filter.mp hS
  let er : Fin m ↪o Fin n := OrderEmbedding.ofStrictMono rx hxrank
  let T : Finset (Fin n) := S.map er.toEmbedding
  have hTinc : ∀ a ∈ T, ∀ b ∈ T, a < b → inducedPerm z a < inducedPerm z b := by
    intro a ha b hb hab
    rcases Finset.mem_map.mp ha with ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨j, hj, rfl⟩
    have hij : i < j := er.strictMono.lt_iff_lt.mp hab
    change inducedPerm z (rx i) < inducedPerm z (rx j)
    rw [hperm i, hperm j]
    exact hyrank (hSmem.2 i hi j hj hij) 
  have hTmem : T ∈ (Finset.univ : Finset (Finset (Fin n))).filter
      (fun T => ∀ i ∈ T, ∀ j ∈ T, i < j → inducedPerm z i < inducedPerm z j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTinc⟩
  calc
    S.card = T.card := by simp [T]
    _ ≤ ((Finset.univ : Finset (Finset (Fin n))).filter
        (fun T => ∀ i ∈ T, ∀ j ∈ T, i < j → inducedPerm z i < inducedPerm z j)).sup
        Finset.card := Finset.le_sup hTmem

end LISPowerLaw.Proofs.SampleCounts

end
