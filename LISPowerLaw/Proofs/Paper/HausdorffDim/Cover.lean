module

public import LISPowerLaw.Proofs.Paper.HausdorffDim.Reflection
public import LISPowerLaw.Proofs.Paper.HausdorffDim.Path

/-! Hausdorff covers of one-sided minima with a fixed window. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.HausdorffDim

open LISPowerLaw MeasureTheory ProbabilityTheory Filter Topology Set
open scoped unitInterval ENNReal NNReal

noncomputable section

open BridgeLaw

def mesh (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem mesh_limit : Tendsto mesh atTop (𝓝 0) := by
  exact tendsto_one_div_add_atTop_nhds_zero_nat

def endpoint (n : ℕ) (i : Fin (n+1)) : I :=
  ⟨((i.val : ℝ) + 1) / (n + 1 : ℝ), by
    refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    exact_mod_cast i.isLt⟩

def cell (n : ℕ) (i : Fin (n+1)) : Set I :=
  {t | t ≤ endpoint n i ∧ (endpoint n i : ℝ) ≤ t + mesh n}

theorem cell_cover (n : ℕ) {t : I} (ht : (t : ℝ) < 1) :
    ∃ i, t ∈ cell n i := by
  let z := (t : ℝ) * (n + 1 : ℝ)
  have hz : 0 ≤ z := mul_nonneg t.2.1 (by positivity)
  have hz' : z < (n + 1 : ℝ) := mul_lt_of_lt_one_left (by positivity) ht
  let i : Fin (n+1) := ⟨⌊z⌋₊, Nat.floor_lt hz |>.mpr (by push_cast; exact hz')⟩
  refine ⟨i, ?_, ?_⟩
  · change (t : ℝ) ≤ ((⌊z⌋₊ : ℝ) + 1) / (n + 1 : ℝ)
    exact (le_div_iff₀ (by positivity)).mpr (Nat.lt_floor_add_one z).le
  · change ((⌊z⌋₊ : ℝ) + 1) / (n + 1 : ℝ) ≤ (t : ℝ) + 1 / (n + 1 : ℝ)
    rw [add_div]
    exact add_le_add_left ((div_le_iff₀ (by positivity)).mpr (Nat.floor_le hz)) _

theorem ediam_cell (n : ℕ) (i : Fin (n+1)) :
    Metric.ediam (cell n i) ≤ ENNReal.ofReal (mesh n) := by
  apply Metric.ediam_le_of_forall_dist_le
  intro x hx y hy
  have h₁ : (x : ℝ) ≤ endpoint n i := hx.1
  have h₂ : (y : ℝ) ≤ endpoint n i := hy.1
  change |(x : ℝ) - y| ≤ mesh n
  exact abs_sub_le_iff.mpr ⟨by linarith [hy.2], by linarith [hx.2]⟩

def rightMin (f : I → ℝ) (δ : ℝ) : Set I :=
  {t | (t : ℝ) + 2 * δ ≤ 1 ∧ ∀ s : I, t ≤ s → (s : ℝ) ≤ t + 2 * δ → f t ≤ f s}

def goodCell (δ K r : ℝ) (n : ℕ) (i : Fin (n+1)) :=
  smallDrop (endpoint n i) δ (K * mesh n ^ r)

def coverCost (δ K r : ℝ) (n : ℕ) (f : C(I, ℝ)) : ℝ≥0∞ :=
  ∑ i : Fin (n+1), (goodCell δ K r n i).indicator
    (fun _ => ENNReal.ofReal (mesh n ^ (1-r))) f

theorem measurable_coverCost (δ K r : ℝ) (n : ℕ) :
    Measurable (coverCost δ K r n) :=
  Finset.measurable_fun_sum _ fun _i _ =>
    measurable_const.indicator (measurableSet_smallDrop _ _ _)

theorem rightMin_cover {f : C(I, ℝ)} {C r : ℝ≥0} (hf : HolderWith C r f)
    {K δ : ℝ} (hK : (C : ℝ) ≤ K) (hδ : 0 < δ) (n : ℕ) (hn : mesh n ≤ δ) :
    rightMin f δ ⊆ ⋃ i, {t ∈ cell n i | f ∈ goodCell δ K r n i} := by
  intro t ht
  have ht₁ := ht.1
  obtain ⟨i,hi⟩ := cell_cover n (t := t) (by linarith)
  have hu := hi.2
  have hmem : f ∈ goodCell δ K r n i := by
    refine ⟨by linarith, fun s hus hs => ?_⟩
    have hm := ht.2 s (hi.1.trans hus) (by linarith)
    have hd : dist (endpoint n i) t ≤ mesh n := by
      change |(endpoint n i : ℝ) - t| ≤ _
      rw [abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ endpoint n i from hi.1))]
      linarith
    have hc := hf.dist_le_of_le hd
    rw [Real.dist_eq] at hc
    exact (sub_le_sub_left hm _).trans ((le_abs_self _).trans
      (hc.trans (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (mesh_pos n).le _))))
  exact mem_iUnion.mpr ⟨i, ⟨hi,hmem⟩⟩

theorem dimH_rightMin {f : C(I, ℝ)} {C r : ℝ≥0} (hf : HolderWith C r f)
    (hr : (r : ℝ) < 1) {K δ : ℝ} (hK : (C : ℝ) ≤ K) (hδ : 0 < δ)
    (hcost : liminf (fun n => coverCost δ K r n f) atTop < ∞) :
    dimH (rightMin f δ) ≤ ENNReal.ofNNReal (1 - r) := by
  let S := fun n (i : Fin (n+1)) => {t ∈ cell n i | f ∈ goodCell δ K r n i}
  have hdiam (n : ℕ) (i : Fin (n+1)) : Metric.ediam (S n i) ≤ ENNReal.ofReal (mesh n) :=
    (Metric.ediam_mono (show S n i ⊆ cell n i from fun _ h => h.1)).trans (ediam_cell n i)
  have hlim : Tendsto (fun n => ENNReal.ofReal (mesh n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp mesh_limit
  have hcover := Measure.hausdorffMeasure_le_liminf_sum (1 - (r : ℝ)) (rightMin f δ)
    _ hlim S (Eventually.of_forall hdiam)
    ((mesh_limit.eventually (ge_mem_nhds hδ)).mono fun n hn => rightMin_cover hf hK hδ n hn)
  apply dimH_le_of_hausdorffMeasure_ne_top (d := 1 - r)
  rw [NNReal.coe_sub (show r ≤ 1 by exact_mod_cast hr.le), NNReal.coe_one]
  apply ne_of_lt
  refine hcover.trans_lt ((liminf_le_liminf ?_).trans_lt hcost)
  apply Eventually.of_forall
  intro n
  apply Finset.sum_le_sum
  intro i _
  by_cases he : f ∈ goodCell δ K r n i
  · rw [indicator_of_mem he, ← ENNReal.ofReal_rpow_of_nonneg (mesh_pos n).le (by linarith)]
    exact ENNReal.rpow_le_rpow (hdiam n i) (by linarith)
  · have hs : S n i = ∅ := by ext; simp [S, he]
    rw [hs, Metric.ediam_empty, ENNReal.zero_rpow_of_pos (by linarith)]
    exact bot_le

theorem mean_coverCost {μ : Measure C(I, ℝ)} {δ A K r : ℝ} (hK : 0 < K)
    (h : ∀ u : I, ∀ x : ℝ, 0 < x → μ (smallDrop u δ x) ≤ ENNReal.ofReal (A * x))
    (n : ℕ) : ∫⁻ f, coverCost δ K r n f ∂μ ≤ ENNReal.ofReal (A * K) := by
  have hm := mesh_pos n
  unfold coverCost goodCell
  rw [lintegral_finsetSum]
  case hf => exact fun _ _ => measurable_const.indicator (measurableSet_smallDrop _ _ _)
  calc
    _ ≤ ∑ _i : Fin (n+1), ENNReal.ofReal (A * K * mesh n) := by
      apply Finset.sum_le_sum
      intro i _
      rw [lintegral_indicator (measurableSet_smallDrop _ _ _), setLIntegral_const]
      refine (mul_le_mul_right (h (endpoint n i) (K * mesh n ^ r) (by positivity)) _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply le_of_eq
      congr 1
      calc
        _ = A * K * (mesh n ^ (1-r) * mesh n ^ r) := by ring
        _ = _ := by rw [← Real.rpow_add hm, sub_add_cancel, Real.rpow_one]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold mesh
      push_cast
      field_simp

theorem ae_dimH_rightMin {μ : Measure C(I, ℝ)} {δ A : ℝ} (hδ : 0 < δ)
    (h : ∀ u : I, ∀ x : ℝ, 0 < x → μ (smallDrop u δ x) ≤ ENNReal.ofReal (A * x))
    {r : ℝ≥0} (hr : (r : ℝ) < 1) (hh : ∀ᵐ f : C(I, ℝ) ∂μ, ∃ C, HolderWith C r f) :
    ∀ᵐ f : C(I, ℝ) ∂μ, dimH (rightMin f δ) ≤ ENNReal.ofNNReal (1 - r) := by
  have hc : ∀ᵐ f : C(I, ℝ) ∂μ, ∀ k : ℕ, liminf (fun n => coverCost δ (k + 1) r n f) atTop < ∞ := by
    apply ae_all_iff.mpr
    intro k
    have hm := measurable_coverCost δ (k+1) r
    apply ae_lt_top (Measurable.liminf hm)
    apply ne_of_lt
    refine (lintegral_liminf_le hm).trans_lt ?_
    exact (liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall
      (mean_coverCost (r := r) (K := (k : ℝ)+1) (by positivity) h)))).trans_lt
        ENNReal.ofReal_lt_top
  filter_upwards [hh,hc] with f hf hcost
  obtain ⟨C,hC⟩ := hf
  obtain ⟨k,hk⟩ := exists_nat_gt (C : ℝ)
  exact dimH_rightMin hC hr (by linarith : (C : ℝ) ≤ k + 1) hδ (hcost k)

end

end LISPowerLaw.Proofs.Paper.HausdorffDim

end
