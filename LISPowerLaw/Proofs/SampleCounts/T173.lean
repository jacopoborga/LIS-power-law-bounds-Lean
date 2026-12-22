module

public import LISPowerLaw.Proofs.SampleCounts.CountIdentities
public import LISPowerLaw.Frozen.D01_Sign
public import LISPowerLaw.Frozen.D11_IsBrownianExcursion
public import LISPowerLaw.Frozen.D111_positiveSplitHeight
public import LISPowerLaw.Frozen.D112_positiveSplitTagPiece
public import LISPowerLaw.Frozen.D113_positiveSplitSiblingPiece
public import LISPowerLaw.Proofs.CellMeasurability.PositiveSplitGate
public import LISPowerLaw.Proofs.LowerBoundCells.T172

/-! A two-piece lower-tail estimate used for the positive split occupancy gate. -/

@[expose] public section

namespace LISPowerLaw.Proofs.SampleCounts

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- A union of two low-occupancy events has at most twice the one-piece conditional binomial
bound. -/
theorem measure_inter_union_count_lt_le {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → β) (W : ℕ → Ω → I)
    (hX : AEMeasurable X P)
    (hW : HasLaw (fun ω i => W i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hXW : IndepFun X (fun ω i => W i ω) P)
    (A₁ A₂ : Set (β × I)) (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (G : Set β) (hG : MeasurableSet G) (q x : ℝ)
    (hq₁ : ∀ᵐ ω ∂P, X ω ∈ G → q ≤ (volume {t : I | (X ω, t) ∈ A₁}).toReal)
    (hq₂ : ∀ᵐ ω ∂P, X ω ∈ G → q ≤ (volume {t : I | (X ω, t) ∈ A₂}).toReal)
    (n : ℕ) :
    P ({ω | X ω ∈ G} ∩
      ({ω | ((Set.ncard {j : Fin n | (X ω, W j ω) ∈ A₁} : ℕ) : ℝ) < x} ∪
       {ω | ((Set.ncard {j : Fin n | (X ω, W j ω) ∈ A₂} : ℕ) : ℝ) < x})) ≤
      ENNReal.ofReal (2 * Real.exp x * Real.exp (-(1 - Real.exp (-1)) * n * q)) *
        P {ω | X ω ∈ G} := by
  let C : ℝ := Real.exp x * Real.exp (-(1 - Real.exp (-1)) * n * q)
  let B₁ : Set Ω := {ω | ((Set.ncard {j : Fin n | (X ω, W j ω) ∈ A₁} : ℕ) : ℝ) < x}
  let B₂ : Set Ω := {ω | ((Set.ncard {j : Fin n | (X ω, W j ω) ∈ A₂} : ℕ) : ℝ) < x}
  have h₁ := measure_inter_count_lt_le X W hX hW hXW A₁ hA₁ G hG q hq₁ n x
  have h₂ := measure_inter_count_lt_le X W hX hW hXW A₂ hA₂ G hG q hq₂ n x
  have hcover : {ω | X ω ∈ G} ∩ (B₁ ∪ B₂) =
      ({ω | X ω ∈ G} ∩ B₁) ∪ ({ω | X ω ∈ G} ∩ B₂) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_union]
    tauto
  calc
    P ({ω | X ω ∈ G} ∩
        ({ω | ((Set.ncard {j : Fin n | (X ω, W j ω) ∈ A₁} : ℕ) : ℝ) < x} ∪
         {ω | ((Set.ncard {j : Fin n | (X ω, W j ω) ∈ A₂} : ℕ) : ℝ) < x}))
        = P ({ω | X ω ∈ G} ∩ (B₁ ∪ B₂)) := by rfl
    _ = P (({ω | X ω ∈ G} ∩ B₁) ∪ ({ω | X ω ∈ G} ∩ B₂)) := by rw [hcover]
    _ ≤ P ({ω | X ω ∈ G} ∩ B₁) + P ({ω | X ω ∈ G} ∩ B₂) := measure_union_le _ _
    _ ≤ ENNReal.ofReal C * P {ω | X ω ∈ G} +
        ENNReal.ofReal C * P {ω | X ω ∈ G} := add_le_add h₁ h₂
    _ = ENNReal.ofReal (2 * C) * P {ω | X ω ∈ G} := by
      calc
        _ = (ENNReal.ofReal C + ENNReal.ofReal C) * P {ω | X ω ∈ G} := by
          rw [← add_mul]
        _ = ENNReal.ofReal (C + C) * P {ω | X ω ∈ G} := by
          rw [← ENNReal.ofReal_add] <;> positivity
        _ = ENNReal.ofReal (2 * C) * P {ω | X ω ∈ G} := by congr 2; ring
    _ = ENNReal.ofReal
        (2 * Real.exp x * Real.exp (-(1 - Real.exp (-1)) * n * q)) *
        P {ω | X ω ∈ G} := by simp [C, mul_assoc]

/-- The positive split gate reduces to the two-piece binomial estimate once T172 supplies the
almost sure lower bounds on the piece volumes. -/
private theorem clm4_child_occupancy_of_piece_volume_bounds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (T : Ω → I) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (_he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (_hes : IndepFun (fun ω t => e ω t) s P)
    (hT : HasLaw T (volume : Measure I) P)
    (_hTind : IndepFun T (fun ω => ((fun t => e ω t : I → ℝ), s ω)) P)
    (hV : HasLaw (fun ω i => V i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hTV : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω, T ω))
      (fun ω i => V i ω) P)
    (hpieces : ∀ᵐ ω ∂P, ∀ δ : Set.Ioi (0 : ℝ),
      positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤ →
      (δ : ℝ) ≤ (volume (positiveSplitTagPiece (e ω) (s ω) (T ω) δ)).toReal ∧
      (δ : ℝ) ≤ (volume (positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ)).toReal) :
    ∀ δ : Set.Ioi (0 : ℝ), ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n →
      P ({ω | positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤} ∩
        {ω | (Set.ncard {i : Fin n | V i ω ∈ positiveSplitTagPiece (e ω) (s ω) (T ω) δ} : ℝ) <
            (δ : ℝ) * (n : ℝ) / 3 ∨
          (Set.ncard {i : Fin n | V i ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ} : ℝ) <
            (δ : ℝ) * (n : ℝ) / 3}) ≤
        ENNReal.ofReal (c₁ * Real.exp (-c₂ * (n : ℝ))) *
          P {ω | positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤} := by
  intro δ
  obtain ⟨g, hg, hgeq⟩ := (CellMeasurability.positiveSplit_measurable δ).1
  obtain ⟨A₁, hA₁, htrace₁⟩ := (CellMeasurability.positiveSplit_measurable δ).2.1
  obtain ⟨A₂, hA₂, htrace₂⟩ := (CellMeasurability.positiveSplit_measurable δ).2.2
  let X : Ω → (I → ℝ) × ((ℕ → Sign) × I) :=
    fun ω => ((fun t => e ω t), (s ω, T ω))
  let G : Set ((I → ℝ) × ((ℕ → Sign) × I)) := {z | g z < ⊤}
  let toRaw : (((I → ℝ) × ((ℕ → Sign) × I)) × I) →
      (I → ℝ) × (ℕ → Sign) × I × I :=
    fun z => (z.1.1, z.1.2.1, z.1.2.2, z.2)
  let B₁ : Set (((I → ℝ) × ((ℕ → Sign) × I)) × I) := toRaw ⁻¹' A₁
  let B₂ : Set (((I → ℝ) × ((ℕ → Sign) × I)) × I) := toRaw ⁻¹' A₂
  have htoRaw : Measurable toRaw := by measurability
  have hB₁ : MeasurableSet B₁ := hA₁.preimage htoRaw
  have hB₂ : MeasurableSet B₂ := hA₂.preimage htoRaw
  have hX : AEMeasurable X P := by
    exact (measurable_pi_iff.2 he_meas).aemeasurable.prodMk
      (hs.aemeasurable.prodMk hT.aemeasurable)
  have hXW : IndepFun X (fun ω i => V i ω) P := by
    simpa [X] using hTV
  have hG : MeasurableSet G := measurableSet_lt hg measurable_const
  have hGiff (ω : Ω) : X ω ∈ G ↔ positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤ := by
    simpa [G, X] using congrArg (fun y : EReal => y < ⊤) (hgeq (e ω) (s ω) (T ω))
  have hq₁ : ∀ᵐ ω ∂P, X ω ∈ G →
      (δ : ℝ) ≤ (volume {t : I | (X ω, t) ∈ B₁}).toReal := by
    filter_upwards [hpieces] with ω hp hGω
    have hH := (hGiff ω).mp hGω
    have hv := (hp δ hH).1
    have hsection : {t : I | (X ω, t) ∈ B₁} =
        positiveSplitTagPiece (e ω) (s ω) (T ω) δ := by
      ext t
      change ((e ω : I → ℝ), s ω, T ω, t) ∈ A₁ ↔ _
      exact htrace₁ (e ω) (s ω) (T ω) t
    simpa [hsection] using hv
  have hq₂ : ∀ᵐ ω ∂P, X ω ∈ G →
      (δ : ℝ) ≤ (volume {t : I | (X ω, t) ∈ B₂}).toReal := by
    filter_upwards [hpieces] with ω hp hGω
    have hH := (hGiff ω).mp hGω
    have hv := (hp δ hH).2
    have hsection : {t : I | (X ω, t) ∈ B₂} =
        positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ := by
      ext t
      change ((e ω : I → ℝ), s ω, T ω, t) ∈ A₂ ↔ _
      exact htrace₂ (e ω) (s ω) (T ω) t
    simpa [hsection] using hv
  refine ⟨2, (δ : ℝ) * (2 / 3 - Real.exp (-1)), by norm_num,
    mul_pos δ.property ?_, ?_⟩
  · have he : 2 < Real.exp 1 := Real.exp_one_gt_two
    have hinv : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg]
      simpa [one_div] using one_div_lt_one_div_of_lt (by norm_num) he
    nlinarith
  · intro n hn
    have hprob := measure_inter_union_count_lt_le X (fun i ω => V i ω)
      hX hV hXW B₁ B₂ hB₁ hB₂ G hG (δ : ℝ) ((δ : ℝ) * n / 3)
      hq₁ hq₂ n
    have hGset : {ω | X ω ∈ G} =
        {ω | positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤} := by
      ext ω
      exact hGiff ω
    have hBadUnion :
        {ω | ((Set.ncard {i : Fin n | V i ω ∈
            positiveSplitTagPiece (e ω) (s ω) (T ω) δ} : ℕ) : ℝ) < (δ : ℝ) * n / 3} ∪
          {ω | ((Set.ncard {i : Fin n | V i ω ∈
            positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ} : ℕ) : ℝ) < (δ : ℝ) * n / 3} =
        {ω | (Set.ncard {i : Fin n | V i ω ∈
            positiveSplitTagPiece (e ω) (s ω) (T ω) δ} : ℝ) < (δ : ℝ) * n / 3 ∨
          (Set.ncard {i : Fin n | V i ω ∈
            positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ} : ℝ) < (δ : ℝ) * n / 3} := by
      ext ω
      simp only [Set.mem_union, Set.mem_ofPred_eq]
    have htag (ω : Ω) : {i : Fin n | (X ω, V i ω) ∈ B₁} =
        {i : Fin n | V i ω ∈ positiveSplitTagPiece (e ω) (s ω) (T ω) δ} := by
      ext i
      change ((e ω : I → ℝ), s ω, T ω, V i ω) ∈ A₁ ↔ _
      exact htrace₁ (e ω) (s ω) (T ω) (V i ω)
    have hsib (ω : Ω) : {i : Fin n | (X ω, V i ω) ∈ B₂} =
        {i : Fin n | V i ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ} := by
      ext i
      change ((e ω : I → ℝ), s ω, T ω, V i ω) ∈ A₂ ↔ _
      exact htrace₂ (e ω) (s ω) (T ω) (V i ω)
    have hpow : Real.exp ((δ : ℝ) * n / 3) *
        Real.exp (-(1 - Real.exp (-1)) * n * (δ : ℝ)) =
        Real.exp (-((δ : ℝ) * (2 / 3 - Real.exp (-1)) * n)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hcoeff :
        2 * Real.exp (-((δ : ℝ) * (2 / 3 - Real.exp (-1)) * n)) =
          2 * Real.exp (-((δ : ℝ) * (2 / 3 - Real.exp (-1))) * n) := by
      apply congrArg (fun x : ℝ => 2 * Real.exp x)
      ring
    calc
      P ({ω | positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤} ∩
          {ω | (Set.ncard {i : Fin n | V i ω ∈ positiveSplitTagPiece (e ω) (s ω) (T ω) δ} : ℝ) <
              (δ : ℝ) * (n : ℝ) / 3 ∨
            (Set.ncard {i : Fin n | V i ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ} : ℝ) <
              (δ : ℝ) * (n : ℝ) / 3})
          ≤ ENNReal.ofReal
              (2 * Real.exp ((δ : ℝ) * n / 3) *
                Real.exp (-(1 - Real.exp (-1)) * n * (δ : ℝ))) *
              P {ω | positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤} := by
        simpa [htag, hsib, hGset, hBadUnion] using hprob
      _ ≤ ENNReal.ofReal
          (2 * Real.exp (-((δ : ℝ) * (2 / 3 - Real.exp (-1)) * n))) *
          P {ω | positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤} := by
        exact le_of_eq (congrArg (fun x : ℝ => ENNReal.ofReal x *
          P {ω | positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤})
          (by
            calc
              2 * Real.exp ((δ : ℝ) * n / 3) *
                  Real.exp (-(1 - Real.exp (-1)) * n * (δ : ℝ)) =
                  2 * (Real.exp ((δ : ℝ) * n / 3) *
                    Real.exp (-(1 - Real.exp (-1)) * n * (δ : ℝ))) := by ring
              _ = 2 * Real.exp (-((δ : ℝ) * (2 / 3 - Real.exp (-1)) * n)) := by
                rw [hpow]
              ))
      _ ≤ ENNReal.ofReal
          (2 * Real.exp (-((δ : ℝ) * (2 / 3 - Real.exp (-1))) * n)) *
          P {ω | positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤} := by
        exact le_of_eq (congrArg (fun x : ℝ => ENNReal.ofReal x *
          P {ω | positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤}) hcoeff)

/-- Gate T173, verbatim: occupancy of either child piece is exponentially unlikely while the
positive split height is finite. -/
theorem clm4_child_occupancy (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (T : Ω → I) (V : ℕ → Ω → I)
    (he_meas : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hT : HasLaw T (volume : Measure I) P)
    (hTind : IndepFun T (fun ω => ((fun t => e ω t : I → ℝ), s ω)) P)
    (hV : HasLaw (fun ω i => V i ω)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hTV : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω, T ω))
      (fun ω i => V i ω) P) :
    ∀ δ : Set.Ioi (0 : ℝ), ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n →
      P ({ω | positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤} ∩
        {ω | (Set.ncard {i : Fin n | V i ω ∈ positiveSplitTagPiece (e ω) (s ω) (T ω) δ} : ℝ) <
            (δ : ℝ) * (n : ℝ) / 3 ∨
          (Set.ncard {i : Fin n | V i ω ∈ positiveSplitSiblingPiece (e ω) (s ω) (T ω) δ} : ℝ) <
            (δ : ℝ) * (n : ℝ) / 3}) ≤
        ENNReal.ofReal (c₁ * Real.exp (-c₂ * (n : ℝ))) *
          P {ω | positiveSplitHeight (e ω) (s ω) (T ω) δ < ⊤} := by
  have hpieces := LowerBoundCells.positiveSplit_pieces_volume p hp0 hp1 P e s T
    he_meas he hs hes hT hTind
  exact clm4_child_occupancy_of_piece_volume_bounds p hp0 hp1 e s T V
    he_meas he hs hes hT hTind hV hTV hpieces
  
end LISPowerLaw.Proofs.SampleCounts

end
