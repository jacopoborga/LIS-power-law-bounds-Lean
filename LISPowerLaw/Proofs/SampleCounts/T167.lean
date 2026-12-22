module

public import Mathlib
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.T161_excPrec_iff_excPsi_lt
public import LISPowerLaw.Frozen.T166_card_le_permLIS_inducedPerm
public import LISPowerLaw.Proofs.GateStatements.W2
public import LISPowerLaw.Proofs.Lemma22.GraphLIS

/-! Structural conversion of the finite survivor family into an increasing subsequence. -/

@[expose] public section

namespace LISPowerLaw.Proofs.SampleCounts

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

universe u

/-- Pairwise excursion precedence on a finite survivor set gives an increasing subsequence of
the induced permutation, once the sampled coordinates are distinct. -/
theorem permLIS_ge_of_survivor_precedence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (V : ℕ → Ω → I)
    (n : ℕ) (ω : Ω) (B : Finset (Fin n))
    (hdistinct : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → V i ω ≠ V j ω)
    (hprec : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → V i ω < V j ω →
      ExcPrec (e ω) (s ω) (V i ω) (V j ω))
    (hrepresentation : ∀ i ∈ B, ∀ j ∈ B, i ≠ j →
      (ExcPrec (e ω) (s ω) (V i ω) (V j ω) ↔
        excPsi (e ω) (s ω) (V i ω) < excPsi (e ω) (s ω) (V j ω))) :
    B.card ≤ permLIS (inducedPerm fun i : Fin n =>
      (V i ω, excPsi (e ω) (s ω) (V i ω))) := by
  apply LISPowerLaw.Gates.W2.card_le_permLIS_inducedPerm
  · intro i hi j hj hij
    exact hdistinct i hi j hj hij
  · intro i hi j hj hlt
    change V i ω < V j ω at hlt
    have hij : i ≠ j := by
      intro h
      subst j
      exact (lt_irrefl _ hlt)
    exact (hrepresentation i hi j hj hij).1 (hprec i hi j hj hij hlt)

/-- On one almost sure event, T161 identifies the coordinate order with `excPsi`, and the
T162 mirror turns disjoint surviving cells into the required `ExcPrec` comparisons. -/
theorem ae_survivor_precedence_data (p : I) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hV : HasLaw (fun ω i => V i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hVind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
      (fun ω i => V i ω) P)
    (h162 : GateStatements.clm1_selection_rule.{u})
    (ε : Set.Ioi (0 : ℝ)) :
    ∀ᵐ ω ∂P, (∀ i j : ℕ, i ≠ j → V i ω ≠ V j ω) ∧
      (∀ i j : ℕ, i ≠ j → (ExcPrec (e ω) (s ω) (V i ω) (V j ω) ↔
        excPsi (e ω) (s ω) (V i ω) < excPsi (e ω) (s ω) (V j ω))) ∧
      (∀ i j : ℕ, (i ≠ j) →
        ((taggedHittingTime (e ω) (V i ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (V i ω)) →
        ((taggedHittingTime (e ω) (V j ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (V j ω)) →
        Disjoint (taggedCell (e ω) (V i ω)
          (taggedHittingTime (e ω) (V i ω) ε))
          (taggedCell (e ω) (V j ω)
            (taggedHittingTime (e ω) (V j ω) ε)) →
        V i ω < V j ω → ExcPrec (e ω) (s ω) (V i ω) (V j ω)) := by
  have hdistinct : ∀ᵐ ω ∂P, ∀ i j : ℕ, i ≠ j → V i ω ≠ V j ω := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · simp [hij]
    · filter_upwards [Lemma22.ae_iid_coordinates_ne V hV hij] with ω hω
      exact fun _ => hω
  have hrepresentation : ∀ᵐ ω ∂P, ∀ i j : ℕ, i ≠ j →
      (ExcPrec (e ω) (s ω) (V i ω) (V j ω) ↔
        excPsi (e ω) (s ω) (V i ω) < excPsi (e ω) (s ω) (V j ω)) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · simp [hij]
    · filter_upwards [Gates.W2.excPrec_iff_excPsi_lt p hp0 hp1 P e s V he_meas he hs hes hV hVind
        i j hij] with ω hω
      exact fun _ => hω
  have hselection := h162 p hp0 hp1 P e s V he_meas he hs hes hV hVind ε
  have hselected : ∀ᵐ ω ∂P, ∀ i j : ℕ, i ≠ j →
      ((taggedHittingTime (e ω) (V i ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (V i ω)) →
      ((taggedHittingTime (e ω) (V j ω) ε : EReal) <
        taggedKillingHeight (e ω) (s ω) (V j ω)) →
      Disjoint (taggedCell (e ω) (V i ω) (taggedHittingTime (e ω) (V i ω) ε))
        (taggedCell (e ω) (V j ω) (taggedHittingTime (e ω) (V j ω) ε)) →
      V i ω < V j ω → ExcPrec (e ω) (s ω) (V i ω) (V j ω) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    have hpair := hselection i j
    by_cases hij : i = j
    · simp [hij]
    · filter_upwards [hpair] with ω hω
      exact fun _ => hω
  filter_upwards [hdistinct, hrepresentation, hselected] with ω hne hrep hsel
  exact ⟨hne, hrep, hsel⟩

/-- The exponential occupancy error in T164 tends to zero for every positive power. -/
theorem eventually_linear_exp_power_small (ζ c₁ c₂ q : ℝ)
    (hζ : 0 < ζ) (_hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hq : 0 < q) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n →
      c₁ * (n : ℝ) * Real.exp (-c₂ * (n : ℝ) ^ ζ) ≤ q := by
  let decay : ℕ → ℝ := fun n => (n : ℝ) ^ ζ
  have hdecay : Tendsto decay atTop atTop := by
    dsimp [decay]
    exact (tendsto_rpow_atTop hζ).comp tendsto_natCast_atTop_atTop
  have hraw : Tendsto (fun n : ℕ => (decay n) ^ (1 / ζ) *
      Real.exp (-c₂ * decay n)) atTop (𝓝 0) := by
    exact (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / ζ) c₂ hc₂).comp hdecay
  have hsmall : Tendsto (fun n : ℕ => c₁ *
      ((decay n) ^ (1 / ζ) * Real.exp (-c₂ * decay n))) atTop (𝓝 0) := by
    simpa using hraw.const_mul c₁
  have hev : ∀ᶠ n : ℕ in atTop, c₁ *
      ((decay n) ^ (1 / ζ) * Real.exp (-c₂ * decay n)) < q :=
    hsmall.eventually (gt_mem_nhds hq)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max N 1, ?_⟩
  intro n hN' hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hN'
  have hsmalln := hN n hnN
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpower : ((n : ℝ) ^ ζ) ^ (1 / ζ) = (n : ℝ) := by
    calc
      ((n : ℝ) ^ ζ) ^ (1 / ζ) = (n : ℝ) ^ (ζ * (1 / ζ)) :=
        (Real.rpow_mul hnR.le ζ (1 / ζ)).symm
      _ = (n : ℝ) ^ (1 : ℝ) := by congr 1; field_simp
      _ = (n : ℝ) := Real.rpow_one _
  dsimp [decay] at hsmalln
  rw [hpower] at hsmalln
  simpa [mul_assoc] using hsmalln.le

/-- Outside the lower-tail and occupancy exceptions, the disjoint-subset gate and the
precedence data produce the required power-law lower bound for the permutation LIS. -/
theorem ae_large_count_occupancy_implies_permLIS_bound (p : I)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hV : HasLaw (fun ω i => V i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hVind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
      (fun ω i => V i ω) P)
    (h162 : GateStatements.clm1_selection_rule.{u})
    (h165 : GateStatements.lwbound_disjoint_subset.{u})
    (ζ : ℝ) (_hζ : 0 < ζ) (n : ℕ) (hn : 1 ≤ n) (c₀ : ℝ) :
    ∀ᵐ ω ∂P,
      c₀ * (n : ℝ) ^ alphaStar ⟨p, hp0, hp1⟩ ≤
        ((Finset.filter (fun i : Fin n =>
          (taggedHittingTime (e ω) (V i ω)
            ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr (by omega))⟩ : EReal) <
            taggedKillingHeight (e ω) (s ω) (V i ω)) Finset.univ).card : ℝ) →
      (∀ i : Fin n, (Set.ncard {j : Fin n | V j ω ∈
        taggedCell (e ω) (V i ω) (taggedHittingTime (e ω) (V i ω)
          ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr (by omega))⟩)} : ℝ) <
          (n : ℝ) ^ ζ) →
      c₀ * (n : ℝ) ^ (alphaStar ⟨p, hp0, hp1⟩ - ζ) ≤
        permLIS (inducedPerm fun i : Fin n =>
          (V i ω, excPsi (e ω) (s ω) (V i ω))) := by
  let ε : Set.Ioi (0 : ℝ) :=
    ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr (by omega))⟩
  have hsubset := h165 p hp0 hp1 P e s V he_meas he hs hes hV hVind ε n ((n : ℝ) ^ ζ)
  have hdata := ae_survivor_precedence_data p hp0 hp1 e s V he_meas he hs hes hV hVind
    h162 ε
  filter_upwards [hsubset, hdata] with ω hsubsetω hdataω
  intro hlarge hoccupancy
  obtain ⟨B, hsurvive, hcard, hdisjoint⟩ := hsubsetω hoccupancy
  have hdistinct : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → V i ω ≠ V j ω := by
    intro i hi j hj hij
    exact hdataω.1 i j (fun h => hij (Fin.ext h))
  have hprec : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → V i ω < V j ω →
      ExcPrec (e ω) (s ω) (V i ω) (V j ω) := by
    intro i hi j hj hij hlt
    apply hdataω.2.2 i j (fun h => hij (Fin.ext h))
    · exact hsurvive i hi
    · exact hsurvive j hj
    · exact hdisjoint i hi j hj hij
    · exact hlt
  have hrepresentation : ∀ i ∈ B, ∀ j ∈ B, i ≠ j →
      (ExcPrec (e ω) (s ω) (V i ω) (V j ω) ↔
        excPsi (e ω) (s ω) (V i ω) < excPsi (e ω) (s ω) (V j ω)) := by
    intro i hi j hj hij
    exact hdataω.2.1 i j (fun h => hij (Fin.ext h))
  have hLIS := permLIS_ge_of_survivor_precedence (Ω := Ω) (P := P) e s V n ω B
    hdistinct hprec hrepresentation
  let alpha : ℝ := alphaStar ⟨p, hp0, hp1⟩
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkey : c₀ * (n : ℝ) ^ alpha ≤ (n : ℝ) ^ ζ * (B.card : ℝ) := by
    exact le_trans (by simpa [alpha] using hlarge) (by simpa [ε] using hcard)
  have hpowpos : 0 < (n : ℝ) ^ ζ := Real.rpow_pos_of_pos hnR ζ
  have hBcard : c₀ * (n : ℝ) ^ (alpha - ζ) ≤ (B.card : ℝ) := by
    rw [Real.rpow_sub hnR alpha ζ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hpowpos).2
    nlinarith [hkey]
  exact hBcard.trans (by exact_mod_cast hLIS)

/-- T167 conditional on the four gate mirrors T160, T162, T164, and T165. -/
theorem lwbound_nonzero_probability_of_gates (p : I)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hV : HasLaw (fun ω i => V i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hVind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω))
      (fun ω i => V i ω) P)
    (h160 : GateStatements.lwbound_paley_zygmund.{u})
    (h162 : GateStatements.clm1_selection_rule.{u})
    (h164 : GateStatements.clm2_occupancy_bound.{u})
    (h165 : GateStatements.lwbound_disjoint_subset.{u}) :
    ∀ ζ : ℝ, 0 < ζ → ∃ c q : ℝ, 0 < c ∧ 0 < q ∧ ∀ n : ℕ, 1 ≤ n →
      P {ω | (permLIS (inducedPerm fun i : Fin n =>
        (V i ω, excPsi (e ω) (s ω) (V i ω))) : ℝ) <
        c * (n : ℝ) ^ (alphaStar ⟨p, hp0, hp1⟩ - ζ)} ≤ ENNReal.ofReal (1 - q) := by
  intro ζ hζ
  obtain ⟨c₀, q₀, hc₀, hq₀, N₀, h160bound⟩ :=
    h160 p hp0 hp1 P e s V he_meas he hs hes hV hVind
  obtain ⟨c₁, c₂, hc₁, hc₂, h164bound⟩ :=
    h164 p hp0 hp1 P e s V he_meas he hs hes hV hVind ζ hζ
  let q : ℝ := min q₀ 1
  have hq : 0 < q := lt_min hq₀ zero_lt_one
  have hqle1 : q ≤ 1 := min_le_right _ _
  have hqle0 : q ≤ q₀ := min_le_left _ _
  have htail := eventually_linear_exp_power_small ζ c₁ c₂ (q / 2)
    hζ hc₁ hc₂ (half_pos hq)
  obtain ⟨N₁, htail⟩ := htail
  let N : ℕ := max N₀ N₁
  let alpha : ℝ := alphaStar ⟨p, hp0, hp1⟩
  let r : ℝ := alpha - ζ
  let M : ℝ := ((max N 1 : ℕ) : ℝ)
  let rpos : ℝ := max r 0
  let D : ℝ := max 1 (M ^ rpos)
  let c : ℝ := min c₀ (1 / D)
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc : 0 < c := lt_min hc₀ (one_div_pos.mpr hD)
  have hcle : c ≤ c₀ := min_le_left _ _
  have hcsmall : c ≤ 1 / D := min_le_right _ _
  refine ⟨c, q / 2, hc, half_pos hq, ?_⟩
  intro n hn
  by_cases hNn : N ≤ n
  · let ε : Set.Ioi (0 : ℝ) :=
      ⟨1 / (n : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr (by omega))⟩
    let badLarge : Set Ω := {ω | (((Finset.univ : Finset (Fin n)).filter fun i : Fin n =>
        ((taggedHittingTime (e ω) (V i ω) ε : EReal) <
          taggedKillingHeight (e ω) (s ω) (V i ω))).card : ℝ) <
        c₀ * (n : ℝ) ^ alpha}
    let occupancy : Set Ω := {ω | ∃ i : Fin n,
      (n : ℝ) ^ ζ ≤ (Set.ncard {j : Fin n | V j ω ∈
        taggedCell (e ω) (V i ω) (taggedHittingTime (e ω) (V i ω) ε)} : ℝ)}
    let target : Set Ω := {ω | (permLIS (inducedPerm fun i : Fin n =>
      (V i ω, excPsi (e ω) (s ω) (V i ω))) : ℝ) < c * (n : ℝ) ^ r}
    have hlargeAE : ∀ᵐ ω ∂P, ω ∈ target → ω ∈ badLarge ∪ occupancy := by
      have hbridge := ae_large_count_occupancy_implies_permLIS_bound
        p hp0 hp1 e s V he_meas he hs hes hV hVind h162 h165 ζ hζ n hn c₀
      filter_upwards [hbridge] with ω hbridge htarSet
      by_cases hbadLarge : ω ∈ badLarge
      · exact Or.inl hbadLarge
      · by_cases hbadOcc : ω ∈ occupancy
        · exact Or.inr hbadOcc
        · have hlargeω : c₀ * (n : ℝ) ^ alpha ≤
            (((Finset.univ : Finset (Fin n)).filter fun i : Fin n =>
              ((taggedHittingTime (e ω) (V i ω) ε : EReal) <
                taggedKillingHeight (e ω) (s ω) (V i ω))).card : ℝ) := by
            simpa [badLarge, alpha] using hbadLarge
          have hsmall : ∀ i : Fin n,
              (Set.ncard {j : Fin n | V j ω ∈ taggedCell (e ω) (V i ω)
                (taggedHittingTime (e ω) (V i ω) ε)} : ℝ) < (n : ℝ) ^ ζ := by
            intro i
            by_contra hnot
            apply hbadOcc
            exact ⟨i, le_of_not_gt hnot⟩
          have hlis := hbridge (by simpa [ε, alpha] using hlargeω)
            (by simpa [occupancy, ε] using hsmall)
          have hnonneg : 0 ≤ (n : ℝ) ^ r := Real.rpow_nonneg (Nat.cast_nonneg n) r
          have htarLower : c * (n : ℝ) ^ r ≤ c₀ * (n : ℝ) ^ r :=
            mul_le_mul_of_nonneg_right hcle hnonneg
          have hlis' : c * (n : ℝ) ^ r ≤
              (permLIS (inducedPerm fun i : Fin n =>
                (V i ω, excPsi (e ω) (s ω) (V i ω))) : ℝ) :=
            htarLower.trans (by simpa [r, alpha] using hlis)
          exact False.elim ((not_lt_of_ge hlis') htarSet)
    have hlargeBound : P badLarge ≤ ENNReal.ofReal (1 - q) := by
      have h := h160bound n (by omega) (le_trans (le_max_left _ _) hNn)
      have hmono : ENNReal.ofReal (1 - q₀) ≤ ENNReal.ofReal (1 - q) :=
        ENNReal.ofReal_le_ofReal (by linarith)
      exact le_trans (by simpa [badLarge, ε, alpha] using h) hmono
    have hoccBound : P occupancy ≤ ENNReal.ofReal (q / 2) := by
      have h := h164bound n (by omega)
      have hsmalln := htail n (le_trans (le_max_right _ _) hNn) (by omega)
      have hscalar : c₁ * (n : ℝ) * Real.exp (-c₂ * (n : ℝ) ^ ζ) ≤ q / 2 := hsmalln
      exact le_trans (by simpa [occupancy, ε] using h)
        (ENNReal.ofReal_le_ofReal hscalar)
    have hsubset : target ≤ᵐ[P] badLarge ∪ occupancy := hlargeAE
    calc
      P target ≤ P (badLarge ∪ occupancy) := measure_mono_ae hsubset
      _ ≤ P badLarge + P occupancy := measure_union_le _ _
      _ ≤ ENNReal.ofReal (1 - q) + ENNReal.ofReal (q / 2) :=
        add_le_add hlargeBound hoccBound
      _ = ENNReal.ofReal (1 - q / 2) := by
        rw [← ENNReal.ofReal_add]
        · congr 1; ring
        · linarith
        · positivity
  · let target : Set Ω := {ω | (permLIS (inducedPerm fun i : Fin n =>
      (V i ω, excPsi (e ω) (s ω) (V i ω))) : ℝ) < c * (n : ℝ) ^ r}
    have hsmall : c * (n : ℝ) ^ r ≤ 1 := by
      have hnR1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
      have hnlt : n < N := lt_of_not_ge hNn
      have hnM : n ≤ max N 1 := le_trans hnlt.le (le_max_left _ _)
      have hNR : (n : ℝ) ≤ M := by
        change (n : ℝ) ≤ ((max N 1 : ℕ) : ℝ)
        exact_mod_cast hnM
      have hrpow : (n : ℝ) ^ r ≤ D := by
        change (n : ℝ) ^ r ≤ max 1 (((max N 1 : ℕ) : ℝ) ^ rpos)
        by_cases hr : 0 ≤ r
        · have hrpos : rpos = r := by
            dsimp [rpos]
            exact max_eq_left hr
          rw [hrpos]
          exact le_trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnM) hr)
            (le_max_right _ _)
        · have hrpos : rpos = 0 := by
            dsimp [rpos]
            exact max_eq_right (le_of_lt (lt_of_not_ge hr))
          rw [hrpos]
          simpa [Real.rpow_zero] using Real.rpow_le_one_of_one_le_of_nonpos hnR1
            (le_of_lt (lt_of_not_ge hr))
      have hnonneg : 0 ≤ (n : ℝ) ^ r := Real.rpow_nonneg (Nat.cast_nonneg n) r
      calc
        c * (n : ℝ) ^ r ≤ (1 / D) * D :=
          mul_le_mul hcsmall hrpow hnonneg (by positivity)
        _ = 1 := by field_simp
    have hposLIS (ω : Ω) : 1 ≤ permLIS (inducedPerm fun i : Fin n =>
        (V i ω, excPsi (e ω) (s ω) (V i ω))) := by
      let i₀ : Fin n := ⟨0, by omega⟩
      have hsingleton := Gates.W2.card_le_permLIS_inducedPerm
        (fun i : Fin n => (V i ω, excPsi (e ω) (s ω) (V i ω))) ({i₀} : Finset (Fin n))
        (by intro i hi j hj hij; simp_all)
        (by intro i hi j hj hlt; simp_all)
      simpa using hsingleton
    have hempty : target = ∅ := by
      ext ω
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hfail
      have hpos : (1 : ℝ) ≤
          (permLIS (inducedPerm fun i : Fin n =>
            (V i ω, excPsi (e ω) (s ω) (V i ω))) : ℝ) := by exact_mod_cast hposLIS ω
      exact not_lt_of_ge (le_trans hsmall hpos) hfail
    change P target ≤ ENNReal.ofReal (1 - q / 2)
    rw [hempty]
    simp

end LISPowerLaw.Proofs.SampleCounts

end
