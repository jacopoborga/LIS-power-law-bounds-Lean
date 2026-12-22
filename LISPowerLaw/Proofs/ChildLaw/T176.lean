module

public import Mathlib
public import LISPowerLaw.Proofs.GateStatements.W2
public import LISPowerLaw.Proofs.ChildLaw.T175

@[expose] public section

universe u

namespace LISPowerLaw.Proofs.ChildLaw

/-- The power threshold for a child with at least `x` sampled points is bounded by the threshold
for `x` whenever the exponent and prefactor are nonnegative. -/
theorem child_power_threshold_mono {a c x y : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hxy : x ≤ y) : c * x ^ a ≤ c * y ^ a := by
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy ha) hc

/-- If a child contains at least `x` sampled points, the threshold at `x` is bounded by
the threshold at its actual integer count. This is the power comparison used on each
occupancy event in the two-child boost. -/
theorem child_threshold_mono_of_occupancy {a c x : ℝ} {k : ℕ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hx : 0 ≤ x) (hcount : x ≤ (k : ℝ)) :
    c * x ^ a ≤ c * (k : ℝ) ^ a :=
  child_power_threshold_mono ha hc hx hcount

/-- The two child tail factors supplied by the child law multiply to the squared failure bound. -/
theorem two_child_tail_product_bound {q : ℝ} (hq1 : q < 1)
    {a b : ENNReal} (ha : a ≤ ENNReal.ofReal (1 - q))
    (hb : b ≤ ENNReal.ofReal (1 - q)) :
    a * b ≤ ENNReal.ofReal ((1 - q) ^ 2) := by
  have hnonneg : 0 ≤ 1 - q := by linarith
  calc
    a * b ≤ ENNReal.ofReal (1 - q) * ENNReal.ofReal (1 - q) :=
      mul_le_mul ha hb (by positivity) (by positivity)
    _ = ENNReal.ofReal ((1 - q) ^ 2) := by
      rw [← ENNReal.ofReal_mul hnonneg]
      congr 1
      ring
open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- Sum over the disjoint count events. Only the count events need to be null-measurable.
Outside the occupancy event use the full exceptional probability. -/
private theorem sum_occupied_failures {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (H F G : Set Ω) (a b : Ω → ℕ)
    (x : ℝ) (r : ℝ≥0∞)
    (hm : ∀ i j : ℕ, NullMeasurableSet {ω | ω ∈ H ∧ a ω = i ∧ b ω = j} P)
    (hb : ∀ i j : ℕ, x ≤ (i : ℝ) → x ≤ (j : ℝ) →
      P ({ω | ω ∈ H ∧ a ω = i ∧ b ω = j} ∩ F ∩ G) ≤
        P {ω | ω ∈ H ∧ a ω = i ∧ b ω = j} * r) :
    P (F ∩ G) ≤ r + P {ω | ¬ (ω ∈ H ∧ x ≤ (a ω : ℝ) ∧ x ≤ (b ω : ℝ))} := by
  let K := {ij : ℕ × ℕ // x ≤ (ij.1 : ℝ) ∧ x ≤ (ij.2 : ℝ)}
  let A := fun ij : K => {ω | ω ∈ H ∧ a ω = ij.val.1 ∧ b ω = ij.val.2}
  let bad := {ω | ¬ (ω ∈ H ∧ x ≤ (a ω : ℝ) ∧ x ≤ (b ω : ℝ))}
  have hd : Pairwise fun i j => AEDisjoint P (A i) (A j) := by
    intro i j hij
    apply Disjoint.aedisjoint
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact hij (Subtype.ext (Prod.ext (hi.2.1.symm.trans hj.2.1) (hi.2.2.symm.trans hj.2.2)))
  have hsum : (∑' ij : K, P (A ij)) ≤ 1 := by
    rw [← measure_iUnion₀ hd (fun ij => hm _ _)]
    exact prob_le_one
  have hcover : F ∩ G ⊆ (⋃ ij : K, A ij ∩ F ∩ G) ∪ bad := by
    intro ω hω
    by_cases h : ω ∈ H ∧ x ≤ (a ω : ℝ) ∧ x ≤ (b ω : ℝ)
    · exact Or.inl (Set.mem_iUnion.mpr
        ⟨⟨(a ω, b ω), h.2⟩, ⟨⟨h.1, rfl, rfl⟩, hω.1⟩, hω.2⟩)
    · exact Or.inr h
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add_left ?_ _))
  calc
    P (⋃ ij : K, A ij ∩ F ∩ G) ≤ ∑' ij : K, P (A ij ∩ F ∩ G) := measure_iUnion_le _
    _ ≤ ∑' ij : K, P (A ij) * r :=
      tsum_le_tsum fun ij => hb _ _ ij.property.1 ij.property.2
    _ ≤ r := by
      rw [ENNReal.tsum_mul_right]
      exact mul_le_of_le_one_left' hsum

theorem lwbound_two_child_boost_of_gates (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (T : Ω → I) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hT : HasLaw T (volume : Measure I) P)
    (hTind : IndepFun T (fun ω => ((fun t => e ω t : I → ℝ), s ω)) P)
    (hV : HasLaw (fun ω i => V i ω) (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hTV : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω, T ω)) (fun ω i => V i ω) P)
    (ζ : ℝ) (hζ0 : 0 < ζ) (hζ : ζ < alphaStar ⟨p, hp0, hp1⟩)
    (h175 : LISPowerLaw.Proofs.GateStatements.lwbound_child_law.{u}) :
    ∀ c q : ℝ, 0 < c → 0 < q → q < 1 →
    (∀ k : ℕ, 1 ≤ k → P {ω | (permLIS (inducedPerm fun i : Fin k =>
        (V i ω, excPsi (e ω) (s ω) (V i ω))) : ℝ) <
      c * (k : ℝ) ^ (alphaStar ⟨p, hp0, hp1⟩ - ζ)} ≤ ENNReal.ofReal (1 - q)) →
    ∀ δ : Set.Ioi (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      P ({ω | (permLISOn (fun i : Fin n => (V i ω, excPsi (e ω) (s ω) (V i ω)))
            (positiveSplitTagPiece (e ω) (s ω) (T ω) δ) : ℝ) <
          c * ((δ : ℝ) * (n : ℝ) / 3) ^ (alphaStar ⟨p, hp0, hp1⟩ - ζ)} ∩
        {ω | (permLISOn (fun i : Fin n => (V i ω, excPsi (e ω) (s ω) (V i ω)))
            (positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ) : ℝ) <
          c * ((δ : ℝ) * (n : ℝ) / 3) ^ (alphaStar ⟨p, hp0, hp1⟩ - ζ)}) ≤
        ENNReal.ofReal ((1 - q) ^ 2) +
          P {ω | ¬ (positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤ ∧
            (δ : ℝ) * (n : ℝ) / 3 ≤
              (Set.ncard {i : Fin n | V i ω ∈ positiveSplitTagPiece (e ω) (s ω) (T ω) δ} : ℝ) ∧
            (δ : ℝ) * (n : ℝ) / 3 ≤
              (Set.ncard {i : Fin n | V i ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ} :
                ℝ))} := by
  have hζI : ζ ∈ Set.Ioo 0 (alphaStar ⟨p, hp0, hp1⟩) := ⟨hζ0, hζ⟩
  intro c q hc _ hq htail δ n hn
  let r := alphaStar ⟨p, hp0, hp1⟩ - ζ
  let x := (δ : ℝ) * (n : ℝ) / 3
  have hx : 0 < x := div_pos (mul_pos δ.property (by exact_mod_cast hn)) (by norm_num)
  let B := {m : ℕ | (m : ℝ) < c * x ^ r}
  have hsmall (k : ℕ) (hk : x ≤ (k : ℝ)) :
      sampleMass P e s (fun ω i => V i ω) k B ≤ ENNReal.ofReal (1 - q) := by
    have hk' : 0 < k := by exact_mod_cast hx.trans_le hk
    refine le_trans (measure_mono ?_) (htail k hk')
    intro ω hω
    exact lt_of_lt_of_le hω (child_threshold_mono_of_occupancy
      (sub_nonneg.mpr hζI.2.le) hc.le hx.le hk)
  have law := h175 p hp0 hp1 P e s T V he_meas he hs hes hT hTind hV hTV δ n
  refine sum_occupied_failures P {ω | positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤} _ _
    (fun ω => Set.ncard {i : Fin n | V i ω ∈ positiveSplitTagPiece (e ω) (s ω) (T ω) δ})
    (fun ω => Set.ncard {i : Fin n | V i ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ})
    x _ (fun i j => (law i j).1) ?_
  intro i j hi hj
  refine ((law i j).2 B B).le.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right (two_child_tail_product_bound hq (hsmall i hi) (hsmall j hj)) _

end LISPowerLaw.Proofs.ChildLaw

end
