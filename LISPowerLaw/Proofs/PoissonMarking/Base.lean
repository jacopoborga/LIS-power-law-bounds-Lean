module

public import LISPowerLaw.Proofs.P2Mirror.Defs
public import LISPowerLaw.Proofs.PoissonRM.All

@[expose] public section

namespace LISPowerLaw.Proofs.PoissonMarking

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw.Proofs.P2Mirror
open scoped unitInterval ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem hasLaw_pair_of_indep {β M : Type*} [MeasurableSpace β]
    [MeasurableSpace M] (κ : Measure M) [IsProbabilityMeasure κ]
    [IsProbabilityMeasure P] (Y : Ω → β) (hY : Measurable Y) (s : Ω → ℕ → M)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => κ) P) (hYs : IndepFun Y s P) :
    HasLaw (fun ω => (Y ω, s ω)) ((P.map Y).prod (Measure.infinitePi fun _ : ℕ => κ)) P := by
  have hYlaw : HasLaw Y (P.map Y) P := ⟨hY.aemeasurable, rfl⟩
  exact hYs.hasLaw_prod hYlaw hs

theorem lintegral_pair_of_indep {β M : Type*} [MeasurableSpace β]
    [MeasurableSpace M] (κ : Measure M) [IsProbabilityMeasure κ]
    [IsProbabilityMeasure P] (Y : Ω → β) (hY : Measurable Y) (s : Ω → ℕ → M)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => κ) P) (hYs : IndepFun Y s P)
    (F : β × (ℕ → M) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F (Y ω, s ω) ∂P =
      ∫⁻ p, F p ∂((P.map Y).prod (Measure.infinitePi fun _ : ℕ => κ)) := by
  let hp := hasLaw_pair_of_indep κ Y hY s hs hYs
  rw [← MeasureTheory.lintegral_map' hF.aemeasurable hp.aemeasurable, hp.map_eq]

/-!
The proof route is: (1) identify the joint law of `(Y,s)` from independence and `HasLaw`;
 (2) for each fixed `b`, use injective coordinate reindexing and disjoint-coordinate independence
 to identify the two sampled sequences; (3) integrate this identity over the law of `Y`.
For marking, condition on `Y`, integrate the independent marks coordinatewise, apply Jensen to
the resulting Laplace exponent, and then use the PRM Laplace functional and its integrability API.
-/

theorem infinitePi_map_injective_reindex {M : Type*} [MeasurableSpace M]
    (κ : Measure M) [IsProbabilityMeasure κ] (ι : ℕ → ℕ)
    (hι : Function.Injective ι) :
    Measure.map (fun w : ℕ → M => fun i => w (ι i))
      (Measure.infinitePi fun _ : ℕ => κ) = Measure.infinitePi fun _ : ℕ => κ := by
  simpa using Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ => κ) hι

theorem infinitePi_map_disjoint_coordinate_sum {M : Type*} [MeasurableSpace M]
    (κ : Measure M) [IsProbabilityMeasure κ] (ι : ℕ → ℕ)
    (hι : Function.Injective ι) (K : Set ℕ) (hdisj : Disjoint (Set.range ι) K) :
    Measure.map
      (fun w : ℕ → M => fun k : ℕ ⊕ {j // j ∈ K} => w (Sum.elim ι Subtype.val k))
      (Measure.infinitePi fun _ : ℕ => κ) =
        Measure.infinitePi fun _ : ℕ ⊕ {j // j ∈ K} => κ := by
  apply Measure.map_infinitePi_infinitePi_of_inj
  intro a b hab
  cases a with
  | inl i =>
    cases b with
    | inl j => exact congrArg Sum.inl (hι (by simpa using hab))
    | inr j =>
      have hab' : ι i = (j : ℕ) := by simpa using hab
      have hj : ι i ∈ K := hab' ▸ j.property
      exact False.elim ((Set.disjoint_left.mp hdisj) ⟨i, rfl⟩ hj)
  | inr i =>
    cases b with
    | inl j =>
      have hab' : (i : ℕ) = ι j := by simpa using hab
      have hj : ι j ∈ K := hab'.symm ▸ i.property
      exact False.elim ((Set.disjoint_left.mp hdisj) ⟨j, rfl⟩ hj)
    | inr j =>
      have hij : (i : ℕ) = j := by simpa using hab
      exact congrArg Sum.inr (Subtype.ext hij)

theorem infinitePi_map_sum_sigma_coordinates {M : Type*} [MeasurableSpace M]
    (κ : Measure M) [IsProbabilityMeasure κ] (K : Set ℕ) :
    Measure.map
      ((MeasurableEquiv.piCongrLeft (fun _ : ℕ ⊕ {j // j ∈ K} => M)
          (Equiv.sumEquivSigmaBool ℕ {j // j ∈ K}).symm).symm.trans
        (MeasurableEquiv.piCurry (fun b (_ : bif b then {j // j ∈ K} else ℕ) => M)))
      (Measure.infinitePi fun _ : ℕ ⊕ {j // j ∈ K} => κ) =
    Measure.infinitePi fun b : Bool =>
      Measure.infinitePi fun _ : bif b then {j // j ∈ K} else ℕ => κ := by
  let X : Bool → Type := fun b => bif b then {j // j ∈ K} else ℕ
  let e : (Σ b, X b) ≃ ℕ ⊕ {j // j ∈ K} := (Equiv.sumEquivSigmaBool ℕ {j // j ∈ K}).symm
  let e1 := MeasurableEquiv.piCongrLeft (fun _ : ℕ ⊕ {j // j ∈ K} => M) e
  let e2 := MeasurableEquiv.piCurry (fun b (_ : X b) => M)
  have h1 : Measure.map e1 (Measure.infinitePi fun _ : (Σ b, X b) => κ) =
      Measure.infinitePi fun _ : ℕ ⊕ {j // j ∈ K} => κ :=
    Measure.infinitePi_map_piCongrLeft (fun _ : ℕ ⊕ {j // j ∈ K} => κ) e
  have h2 : Measure.map e2 (Measure.infinitePi fun _ : (Σ b, X b) => κ) =
      Measure.infinitePi fun b : Bool => Measure.infinitePi fun _ : X b => κ :=
    Measure.infinitePi_map_piCurry (fun _ _ => κ)
  have h1i : Measure.map e1.symm (Measure.infinitePi fun _ : ℕ ⊕ {j // j ∈ K} => κ) =
      Measure.infinitePi fun _ : (Σ b, X b) => κ :=
    (e1.map_apply_eq_iff_map_symm_apply_eq).mp h1 |>.symm
  have hf : Measure.map (e1.symm.trans e2)
      (Measure.infinitePi fun _ : ℕ ⊕ {j // j ∈ K} => κ) =
      Measure.infinitePi fun b : Bool => Measure.infinitePi fun _ : X b => κ := by
    calc
      Measure.map (e1.symm.trans e2) _ = Measure.map e2 (Measure.map e1.symm _) :=
        (Measure.map_map e2.measurable e1.symm.measurable).symm
      _ = _ := by rw [h1i, h2]
  exact hf

theorem infinitePi_map_bool_split {Y : Bool → Type*}
    [∀ b, MeasurableSpace (Y b)] (ν : ∀ b, Measure (Y b))
    [∀ b, IsProbabilityMeasure (ν b)] (e : Fin 2 ≃ Bool) :
    Measure.map
      ((MeasurableEquiv.piCongrLeft Y e).symm.trans
        (MeasurableEquiv.piFinTwo (fun i : Fin 2 => Y (e i))))
      (Measure.infinitePi ν) = (ν (e 0)).prod (ν (e 1)) := by
  let e1 := MeasurableEquiv.piCongrLeft Y e
  let e2 := MeasurableEquiv.piFinTwo (fun i : Fin 2 => Y (e i))
  have h1 : Measure.map e1 (Measure.infinitePi fun i : Fin 2 => ν (e i)) =
      Measure.infinitePi ν := Measure.infinitePi_map_piCongrLeft ν e
  have h1i : Measure.map e1.symm (Measure.infinitePi ν) =
      Measure.infinitePi fun i : Fin 2 => ν (e i) :=
    (e1.map_apply_eq_iff_map_symm_apply_eq).mp h1 |>.symm
  have h2 : Measure.map e2 (Measure.pi fun i : Fin 2 => ν (e i)) =
      (ν (e 0)).prod (ν (e 1)) :=
    (measurePreserving_piFinTwo (μ := fun i : Fin 2 => ν (e i))).map_eq
  calc
    Measure.map (e1.symm.trans e2) (Measure.infinitePi ν) =
        Measure.map e2 (Measure.map e1.symm (Measure.infinitePi ν)) :=
          (Measure.map_map e2.measurable e1.symm.measurable).symm
    _ = (ν (e 0)).prod (ν (e 1)) := by rw [h1i, Measure.infinitePi_eq_pi, h2]

theorem infinitePi_map_sum_split_prod {M : Type*} [MeasurableSpace M]
    (κ : Measure M) [IsProbabilityMeasure κ] (K : Set ℕ) :
    let X : Bool → Type := fun b => bif b then {j // j ∈ K} else ℕ
    let e : (Σ b, X b) ≃ ℕ ⊕ {j // j ∈ K} :=
      (Equiv.sumEquivSigmaBool ℕ {j // j ∈ K}).symm
    let e₁ := MeasurableEquiv.piCongrLeft (fun _ : ℕ ⊕ {j // j ∈ K} => M) e
    let e₂ := MeasurableEquiv.piCurry (fun b (_ : X b) => M)
    let e₃ := MeasurableEquiv.piCongrLeft (fun b : Bool => (X b → M)) finTwoEquiv
    let e₄ := MeasurableEquiv.piFinTwo (fun i : Fin 2 => X (finTwoEquiv i) → M)
    Measure.map ((e₁.symm.trans e₂).trans (e₃.symm.trans e₄))
        (Measure.infinitePi fun _ : ℕ ⊕ {j // j ∈ K} => κ) =
      (Measure.infinitePi fun _ : X (finTwoEquiv 0) => κ).prod
        (Measure.infinitePi fun _ : X (finTwoEquiv 1) => κ) := by
  dsimp only
  let X : Bool → Type := fun b => bif b then {j // j ∈ K} else ℕ
  let e : (Σ b, X b) ≃ ℕ ⊕ {j // j ∈ K} :=
    (Equiv.sumEquivSigmaBool ℕ {j // j ∈ K}).symm
  let e₁ := MeasurableEquiv.piCongrLeft (fun _ : ℕ ⊕ {j // j ∈ K} => M) e
  let e₂ := MeasurableEquiv.piCurry (fun b (_ : X b) => M)
  let e₃ := MeasurableEquiv.piCongrLeft (fun b : Bool => (X b → M)) finTwoEquiv
  let e₄ := MeasurableEquiv.piFinTwo (fun i : Fin 2 => X (finTwoEquiv i) → M)
  have hSigma := infinitePi_map_sum_sigma_coordinates κ K
  have hBool := infinitePi_map_bool_split
    (fun b : Bool => Measure.infinitePi fun _ : X b => κ) finTwoEquiv
  calc
    Measure.map ((e₁.symm.trans e₂).trans (e₃.symm.trans e₄))
        (Measure.infinitePi fun _ : ℕ ⊕ {j // j ∈ K} => κ) =
      Measure.map (e₃.symm.trans e₄)
        (Measure.map (e₁.symm.trans e₂)
          (Measure.infinitePi fun _ : ℕ ⊕ {j // j ∈ K} => κ)) :=
            (Measure.map_map (e₃.symm.trans e₄).measurable
              (e₁.symm.trans e₂).measurable).symm
    _ = (Measure.infinitePi fun _ : X (finTwoEquiv 0) => κ).prod
        (Measure.infinitePi fun _ : X (finTwoEquiv 1) => κ) := by
          rw [hSigma]
          exact hBool

theorem infinitePi_map_disjoint_reindex_pair {M : Type*} [MeasurableSpace M]
    (κ : Measure M) [IsProbabilityMeasure κ] (ι : ℕ → ℕ)
    (hι : Function.Injective ι) (K : Set ℕ) (hdisj : Disjoint (Set.range ι) K) :
    let X : Bool → Type := fun b => bif b then {j // j ∈ K} else ℕ
    let e : (Σ b, X b) ≃ ℕ ⊕ {j // j ∈ K} :=
      (Equiv.sumEquivSigmaBool ℕ {j // j ∈ K}).symm
    let e₁ := MeasurableEquiv.piCongrLeft (fun _ : ℕ ⊕ {j // j ∈ K} => M) e
    let e₂ := MeasurableEquiv.piCurry (fun b (_ : X b) => M)
    let e₃ := MeasurableEquiv.piCongrLeft (fun b : Bool => (X b → M)) finTwoEquiv
    let e₄ := MeasurableEquiv.piFinTwo (fun i : Fin 2 => X (finTwoEquiv i) → M)
    Measure.map
        (fun w : ℕ → M =>
          ((e₁.symm.trans e₂).trans (e₃.symm.trans e₄))
            (fun k : ℕ ⊕ {j // j ∈ K} => w (Sum.elim ι Subtype.val k)))
        (Measure.infinitePi fun _ : ℕ => κ) =
      (Measure.infinitePi fun _ : X (finTwoEquiv 0) => κ).prod
        (Measure.infinitePi fun _ : X (finTwoEquiv 1) => κ) := by
  dsimp only
  let X : Bool → Type := fun b => bif b then {j // j ∈ K} else ℕ
  let e : (Σ b, X b) ≃ ℕ ⊕ {j // j ∈ K} :=
    (Equiv.sumEquivSigmaBool ℕ {j // j ∈ K}).symm
  let e₁ := MeasurableEquiv.piCongrLeft (fun _ : ℕ ⊕ {j // j ∈ K} => M) e
  let e₂ := MeasurableEquiv.piCurry (fun b (_ : X b) => M)
  let e₃ := MeasurableEquiv.piCongrLeft (fun b : Bool => (X b → M)) finTwoEquiv
  let e₄ := MeasurableEquiv.piFinTwo (fun i : Fin 2 => X (finTwoEquiv i) → M)
  have hbase := infinitePi_map_disjoint_coordinate_sum κ ι hι K hdisj
  have hpair := infinitePi_map_sum_split_prod κ K
  calc
    Measure.map (fun w : ℕ → M =>
        ((e₁.symm.trans e₂).trans (e₃.symm.trans e₄))
          (fun k : ℕ ⊕ {j // j ∈ K} => w (Sum.elim ι Subtype.val k)))
        (Measure.infinitePi fun _ : ℕ => κ) =
      Measure.map ((e₁.symm.trans e₂).trans (e₃.symm.trans e₄))
        (Measure.map (fun w : ℕ → M => fun k : ℕ ⊕ {j // j ∈ K} =>
          w (Sum.elim ι Subtype.val k)) (Measure.infinitePi fun _ : ℕ => κ)) :=
            (Measure.map_map ((e₁.symm.trans e₂).trans (e₃.symm.trans e₄)).measurable
              (by fun_prop)).symm
    _ = (Measure.infinitePi fun _ : X (finTwoEquiv 0) => κ).prod
        (Measure.infinitePi fun _ : X (finTwoEquiv 1) => κ) := by rw [hbase, hpair]

theorem infinitePi_map_disjoint_reindex_pair_direct {M : Type*} [MeasurableSpace M]
    (κ : Measure M) [IsProbabilityMeasure κ] (ι : ℕ → ℕ)
    (hι : Function.Injective ι) (K : Set ℕ) (hdisj : Disjoint (Set.range ι) K) :
    Measure.map (fun w : ℕ → M => (fun i => w (ι i), fun j : {j // j ∈ K} => w j))
      (Measure.infinitePi fun _ : ℕ => κ) =
      (Measure.infinitePi fun _ : ℕ => κ).prod
        (Measure.infinitePi fun _ : {j // j ∈ K} => κ) := by
  let X : Bool → Type := fun b => bif b then {j // j ∈ K} else ℕ
  let e : (Σ b, X b) ≃ ℕ ⊕ {j // j ∈ K} :=
    (Equiv.sumEquivSigmaBool ℕ {j // j ∈ K}).symm
  let e₁ := MeasurableEquiv.piCongrLeft (fun _ : ℕ ⊕ {j // j ∈ K} => M) e
  let e₂ := MeasurableEquiv.piCurry (fun b (_ : X b) => M)
  let e₃ := MeasurableEquiv.piCongrLeft (fun b : Bool => (X b → M)) finTwoEquiv
  let e₄ := MeasurableEquiv.piFinTwo (fun i : Fin 2 => X (finTwoEquiv i) → M)
  let eTotal := (e₁.symm.trans e₂).trans (e₃.symm.trans e₄)
  have h0 : X (finTwoEquiv 0) = ℕ := rfl
  have h1 : X (finTwoEquiv 1) = {j // j ∈ K} := rfl
  let eA := MeasurableEquiv.piCongrLeft (fun _ : ℕ => M) (Equiv.cast h0)
  let eB := MeasurableEquiv.piCongrLeft (fun _ : {j // j ∈ K} => M) (Equiv.cast h1)
  let eFinal := eTotal.trans (eA.prodCongr eB)
  let H := fun w : ℕ → M => eTotal (fun k => w (Sum.elim ι Subtype.val k))
  let G := fun q : (X (finTwoEquiv 0) → M) × (X (finTwoEquiv 1) → M) =>
    (eA q.1, eB q.2)
  have hG : Measurable G := by fun_prop
  have heq (q : ℕ ⊕ {j // j ∈ K} → M) :
      eFinal q = (fun i => q (Sum.inl i), fun j => q (Sum.inr j)) := by
    apply Prod.ext
    · funext i
      change (eTotal q).1 (Equiv.cast h0 i) = q (Sum.inl i)
      cases h0
      change ((e₄ (e₃.symm (e₂ (e₁.symm q)))).1) i = q (Sum.inl i)
      rw [MeasurableEquiv.piFinTwo_apply]
      change (e₃.symm (e₂ (e₁.symm q))) 0 i = q (Sum.inl i)
      change (Equiv.piCongrLeft (fun b : Bool => (X b → M)) finTwoEquiv).symm
        (Sigma.curry ((Equiv.piCongrLeft (fun _ : ℕ ⊕ {j // j ∈ K} => M) e).symm q))
        (0 : Fin 2) i = q (Sum.inl i)
      rfl
    · funext j
      change (eTotal q).2 (Equiv.cast h1.symm j) = q (Sum.inr j)
      cases h1
      change ((e₄ (e₃.symm (e₂ (e₁.symm q)))).2) j = q (Sum.inr j)
      rw [MeasurableEquiv.piFinTwo_apply]
      change (e₃.symm (e₂ (e₁.symm q))) 1 j = q (Sum.inr j)
      change (Equiv.piCongrLeft (fun b : Bool => (X b → M)) finTwoEquiv).symm
        (Sigma.curry ((Equiv.piCongrLeft (fun _ : ℕ ⊕ {j // j ∈ K} => M) e).symm q))
        (1 : Fin 2) j = q (Sum.inr j)
      rfl
  have hPair := infinitePi_map_disjoint_reindex_pair κ ι hι K hdisj
  change Measure.map H (Measure.infinitePi fun _ : ℕ => κ) =
    (Measure.infinitePi fun _ : X (finTwoEquiv 0) => κ).prod
      (Measure.infinitePi fun _ : X (finTwoEquiv 1) => κ) at hPair
  have hA : Measure.map eA (Measure.infinitePi fun _ : X (finTwoEquiv 0) => κ) =
      Measure.infinitePi fun _ : ℕ => κ := by
    change Measure.map
      (fun w : X (finTwoEquiv 0) → M => fun i : ℕ => w (Equiv.cast h0 i)) _ = _
    exact Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : X (finTwoEquiv 0) => κ) (Equiv.injective (Equiv.cast h0))
  have hB : Measure.map eB (Measure.infinitePi fun _ : X (finTwoEquiv 1) => κ) =
      Measure.infinitePi fun _ : {j // j ∈ K} => κ := by
    change Measure.map
      (fun w : X (finTwoEquiv 1) → M => fun j : {j // j ∈ K} => w (Equiv.cast h1.symm j)) _ = _
    exact Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : X (finTwoEquiv 1) => κ) (Equiv.injective (Equiv.cast h1.symm))
  have hfun : (fun w : ℕ → M => (fun i => w (ι i), fun j : {j // j ∈ K} => w j)) =
      fun w => G (H w) := by
    funext w
    exact (heq (fun k => w (Sum.elim ι Subtype.val k))).symm
  rw [hfun]
  change Measure.map (G ∘ H) _ = _
  rw [← Measure.map_map hG (by fun_prop), hPair]
  change Measure.map (Prod.map eA eB) _ = _
  rw [← Measure.map_prod_map _ _ eA.measurable eB.measurable, hA, hB]

open Classical in
theorem lintegral_disjoint_reindex_pair {M : Type*} [MeasurableSpace M]
    (κ : Measure M) [IsProbabilityMeasure κ] (ι : ℕ → ℕ)
    (hι : Function.Injective ι) (K : Set ℕ) (hdisj : Disjoint (Set.range ι) K)
    (m₀ : M) (F : (ℕ → M) × (ℕ → M) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ w, F (fun i => w (ι i), K.piecewise w fun _ => m₀)
        ∂(Measure.infinitePi fun _ : ℕ => κ) =
      ∫⁻ w, ∫⁻ w', F (w, K.piecewise w' fun _ => m₀)
        ∂(Measure.infinitePi fun _ : ℕ => κ) ∂(Measure.infinitePi fun _ : ℕ => κ) := by
  let π := Measure.infinitePi fun _ : ℕ => κ
  let πK := Measure.infinitePi fun _ : {j // j ∈ K} => κ
  let restr := fun w : ℕ → M => fun j : {j // j ∈ K} => w j
  let extend := fun v : {j // j ∈ K} → M => fun j : ℕ =>
    if hj : j ∈ K then v ⟨j, hj⟩ else m₀
  let T := fun p : (ℕ → M) × ({j // j ∈ K} → M) => F (p.1, extend p.2)
  let U := fun w : ℕ → M => (fun i => w (ι i), restr w)
  let V := fun p : (ℕ → M) × (ℕ → M) => (p.1, restr p.2)
  have hrestr : Measure.map restr π = πK := by
    simpa [restr, π, πK] using
      (Measure.map_infinitePi_infinitePi_of_inj
        (P := fun _ : ℕ => κ) (f := fun j : {j // j ∈ K} => (j : ℕ))
        Subtype.val_injective)
  have hext : Measurable extend := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases hj : j ∈ K
    · simp [extend, hj]
      exact measurable_pi_apply (⟨j, hj⟩ : {j // j ∈ K})
    · simp [extend, hj]
  have hrestrMeas : Measurable restr := by
    exact measurable_pi_iff.2 fun j => by
      change Measurable (fun w : ℕ → M => w (j : ℕ))
      exact measurable_pi_apply (j : ℕ)
  have hT : Measurable T := by
    exact hF.comp ((measurable_fst.prodMk (hext.comp measurable_snd)))
  have hU : Measure.map U π = π.prod πK := by
    simpa [U, restr, π, πK] using
      infinitePi_map_disjoint_reindex_pair_direct κ ι hι K hdisj
  have hV : Measure.map V (π.prod π) = π.prod πK := by
    change Measure.map (Prod.map id restr) (π.prod π) = π.prod πK
    rw [← MeasureTheory.Measure.map_prod_map _ _ measurable_id hrestrMeas]
    simp [hrestr]
  have hR : Measurable (fun p : (ℕ → M) × (ℕ → M) => T (V p)) := by
    exact hT.comp (by fun_prop)
  calc
    ∫⁻ w, F (fun i => w (ι i), K.piecewise w fun _ => m₀) ∂π =
        ∫⁻ p, T p ∂(π.prod πK) := by
          rw [← hU, MeasureTheory.lintegral_map' hT.aemeasurable (by fun_prop)]
          congr 1
    _ = ∫⁻ p, T (V p) ∂(π.prod π) := by
          rw [← hV, MeasureTheory.lintegral_map' hT.aemeasurable (by fun_prop)]
    _ = ∫⁻ w, ∫⁻ w', F (w, K.piecewise w' fun _ => m₀) ∂π ∂π := by
          rw [MeasureTheory.lintegral_prod (fun p => T (V p)) hR.aemeasurable]
          rfl

theorem measurable_apply_of_measurable_index {A M : Type*} [MeasurableSpace A]
    [MeasurableSpace M] (f : A → ℕ → M) (hf : Measurable f) (g : A → ℕ)
    (hg : Measurable g) : Measurable fun a => f a (g a) := by
  apply measurable_iff_comap_le.2
  intro s hs
  rcases hs with ⟨t, ht, rfl⟩
  rw [show (fun a => f a (g a)) ⁻¹' t =
    ⋃ n : ℕ, (g ⁻¹' {n}) ∩ (fun a => f a n) ⁻¹' t by
      ext a
      simp]
  exact MeasurableSet.iUnion fun n =>
    (hg (measurableSet_singleton n)).inter ((hf.eval (a := n)) ht)

open Classical in
theorem measurable_reindex_mask {β M : Type*} [MeasurableSpace β]
    [MeasurableSpace M] (ι : β → ℕ → ℕ) (hιm : ∀ i, Measurable fun b => ι b i)
    (K : β → Set ℕ) (hK : ∀ j, MeasurableSet {b | j ∈ K b}) (m₀ : M) :
    Measurable (fun z : β × (ℕ → M) =>
      (fun i => z.2 (ι z.1 i), (K z.1).piecewise z.2 fun _ => m₀)) := by
  classical
  have hReindex : Measurable (fun z : β × (ℕ → M) => fun i => z.2 (ι z.1 i)) := by
    apply measurable_pi_iff.2
    intro i
    exact measurable_apply_of_measurable_index (fun z : β × (ℕ → M) => z.2)
      measurable_snd (fun z => ι z.1 i) ((hιm i).comp measurable_fst)
  have hMask : Measurable (fun z : β × (ℕ → M) => (K z.1).piecewise z.2 fun _ => m₀) := by
    apply measurable_pi_iff.2
    intro j
    change Measurable (fun z : β × (ℕ → M) => if j ∈ K z.1 then z.2 j else m₀)
    apply Measurable.ite ((hK j).preimage measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd) measurable_const
  exact hReindex.prodMk hMask

open Classical in
theorem lintegral_reindex_infinitePi {β M : Type*} [MeasurableSpace β] [MeasurableSpace M]
    (κ : Measure M) [IsProbabilityMeasure κ] [IsProbabilityMeasure P]
    (Y : Ω → β) (hY : Measurable Y) (s : Ω → ℕ → M)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => κ) P) (hYs : IndepFun Y s P)
    (ι : β → ℕ → ℕ) (hι : ∀ b, Function.Injective (ι b)) (hιm : ∀ i, Measurable fun b => ι b i)
    (K : β → Set ℕ) (hK : ∀ j, MeasurableSet {b | j ∈ K b})
    (hdisj : ∀ b, Disjoint (Set.range (ι b)) (K b)) (m₀ : M)
    (Φ : β × (ℕ → M) × (ℕ → M) → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (Y ω, fun i => s ω (ι (Y ω) i), (K (Y ω)).piecewise (s ω) fun _ => m₀) ∂P =
      ∫⁻ ω, ∫⁻ w, ∫⁻ w', Φ (Y ω, w, (K (Y ω)).piecewise w' fun _ => m₀)
        ∂(Measure.infinitePi fun _ : ℕ => κ) ∂(Measure.infinitePi fun _ : ℕ => κ) ∂P := by
  let π := Measure.infinitePi fun _ : ℕ => κ
  let H := fun p : β × (ℕ → M) =>
    Φ (p.1, (fun i => p.2 (ι p.1 i), (K p.1).piecewise p.2 fun _ => m₀))
  let G := fun z : (β × (ℕ → M)) × (ℕ → M) =>
    Φ (z.1.1, z.1.2, (K z.1.1).piecewise z.2 fun _ => m₀)
  let Q := fun b : β =>
    ∫⁻ w, ∫⁻ w', G ((b, w), w') ∂π ∂π
  have hR := measurable_reindex_mask ι hιm K hK m₀
  have hH : Measurable H := by
    apply hΦ.comp
    exact measurable_fst.prodMk hR
  have hMask : Measurable (fun z : (β × (ℕ → M)) × (ℕ → M) =>
      (K z.1.1).piecewise z.2 fun _ => m₀) := by
    have hBase : Measurable (fun z : (β × (ℕ → M)) × (ℕ → M) => (z.1.1, z.2)) := by
      fun_prop
    exact (measurable_snd.comp hR).comp hBase
  have hG : Measurable G := by
    apply hΦ.comp
    exact (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk hMask)
  have hQ : Measurable Q := by
    dsimp [Q]
    exact (hG.lintegral_prod_right').lintegral_prod_right'
  have hsections :
      ∫⁻ b, ∫⁻ w, H (b, w) ∂π ∂(P.map Y) =
        ∫⁻ b, Q b ∂(P.map Y) := by
    apply lintegral_congr
    intro b
    have hFb : Measurable (fun p : (ℕ → M) × (ℕ → M) => Φ (b, p.1, p.2)) := by
      apply hΦ.comp
      exact measurable_const.prodMk (measurable_fst.prodMk measurable_snd)
    simpa [H, Q, G] using
      lintegral_disjoint_reindex_pair κ (ι b) (hι b) (K b) (hdisj b) m₀
        (fun p => Φ (b, p.1, p.2)) hFb
  calc
    ∫⁻ ω, Φ (Y ω, fun i => s ω (ι (Y ω) i),
        (K (Y ω)).piecewise (s ω) fun _ => m₀) ∂P =
      ∫⁻ p, H p ∂((P.map Y).prod π) := by
        simpa [H, π] using
          lintegral_pair_of_indep κ Y hY s hs hYs H hH
    _ = ∫⁻ b, ∫⁻ w, H (b, w) ∂π ∂(P.map Y) :=
      MeasureTheory.lintegral_prod H hH.aemeasurable
    _ = ∫⁻ b, Q b ∂(P.map Y) := hsections
    _ = ∫⁻ ω, Q (Y ω) ∂P :=
      MeasureTheory.lintegral_map' hQ.aemeasurable hY.aemeasurable
    _ = ∫⁻ ω, ∫⁻ w, ∫⁻ w',
          Φ (Y ω, w, (K (Y ω)).piecewise w' fun _ => m₀) ∂π ∂π ∂P := by
      rfl

theorem integral_infinitePi_prefix_laplace_prod {M : Type*} [MeasurableSpace M]
    (κ : Measure M) [IsProbabilityMeasure κ] {n : ℕ} (f : Fin n → M → ℝ)
    (hf : ∀ i, Measurable (f i)) :
    ∫ w : ℕ → M, Real.exp (-∑ i : Fin n, f i (w i))
      ∂(Measure.infinitePi fun _ : ℕ => κ) =
    ∏ i : Fin n, ∫ m, Real.exp (-f i m) ∂κ := by
  let pref : (ℕ → M) → (Fin n → M) := fun w i => w i
  have hpref : Measurable pref :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℕ)
  have hprod : Measurable (fun w : Fin n → M => ∏ i : Fin n, Real.exp (-f i (w i))) := by
    apply Finset.measurable_prod
    intro i hi
    exact Real.measurable_exp.comp ((measurable_neg.comp ((hf i).comp (measurable_pi_apply i))))
  calc
    _ = ∫ w : ℕ → M, ∏ i : Fin n, Real.exp (-f i (w i))
        ∂Measure.infinitePi (fun _ : ℕ => κ) := by
      apply integral_congr_ae
      filter_upwards with w
      rw [← Real.exp_sum]
      congr 1
      simp
    _ = ∫ y : Fin n → M, ∏ i : Fin n, Real.exp (-f i (y i))
        ∂Measure.pi (fun _ : Fin n => κ) := by
      rw [← LISPowerLaw.Proofs.PoissonRM.infinitePi_fin_prefix_map (fun _ : ℕ => κ) n]
      symm
      exact integral_map hpref.aemeasurable hprod.aestronglyMeasurable
    _ = ∏ i : Fin n, ∫ m, Real.exp (-f i m) ∂κ :=
      MeasureTheory.integral_fintype_prod_eq_prod (fun i m => Real.exp (-f i m))

theorem integral_infinitePi_prefix_laplace_exp {M : Type*} [MeasurableSpace M]
    (κ : Measure M) [IsProbabilityMeasure κ] {n : ℕ} (f : Fin n → M → ℝ)
    (hf : ∀ i, Measurable (f i)) (hf0 : ∀ i m, 0 ≤ f i m) :
    ∫ w : ℕ → M, Real.exp (-∑ i : Fin n, f i (w i))
        ∂(Measure.infinitePi fun _ : ℕ => κ) =
      Real.exp (-∑ i : Fin n, -Real.log (∫ m, Real.exp (-f i m) ∂κ)) := by
  rw [integral_infinitePi_prefix_laplace_prod κ f hf]
  rw [← Finset.sum_neg_distrib]
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl ?_
  intro i hi
  have he : Measurable (fun m => Real.exp (-f i m)) :=
    Real.measurable_exp.comp (measurable_neg.comp (hf i))
  have hbound : ∀ᵐ m ∂κ, ‖Real.exp (-f i m)‖ ≤ 1 := by
    filter_upwards with m
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 i m))
  have hInt := LISPowerLaw.Proofs.PoissonRM.integrable_bounded_probability_aux κ
    (fun m => Real.exp (-f i m)) he hbound
  have hq : 0 < ∫ m, Real.exp (-f i m) ∂κ :=
    integral_exp_pos (f := fun m => -f i m) hInt
  simp [Real.exp_log hq]

theorem integral_infinitePi_tsum_laplace {M : Type*} [MeasurableSpace M]
    (κ : Measure M) [IsProbabilityMeasure κ] (f : ℕ → M → ℝ)
    (hf : ∀ n, Measurable (f n)) (hf0 : ∀ n m, 0 ≤ f n m)
    (hfsum : ∀ᵐ w ∂(Measure.infinitePi fun _ : ℕ => κ),
      Summable (fun n => f n (w n)))
    (hgsum : Summable (fun n => -Real.log (∫ m, Real.exp (-f n m) ∂κ))) :
    ∫ w : ℕ → M, Real.exp (-∑' n, f n (w n))
        ∂(Measure.infinitePi fun _ : ℕ => κ) =
      Real.exp (-∑' n, -Real.log (∫ m, Real.exp (-f n m) ∂κ)) := by
  let F : ℕ → (ℕ → M) → ℝ := fun k w =>
    Real.exp (-∑ i : Fin k, f i (w i))
  let G : ℕ → ℝ := fun k =>
    Real.exp (-∑ i : Fin k, -Real.log (∫ m, Real.exp (-f i m) ∂κ))
  let Ftop : (ℕ → M) → ℝ := fun w => Real.exp (-∑' n, f n (w n))
  let Gtop : ℝ := Real.exp (-∑' n, -Real.log (∫ m, Real.exp (-f n m) ∂κ))
  have hFmeas : ∀ k, Measurable (F k) := by
    intro k
    dsimp [F]
    apply Real.measurable_exp.comp
    apply measurable_neg.comp
    exact Finset.measurable_sum Finset.univ fun i hi =>
      (hf i).comp (measurable_pi_apply (i : ℕ))
  have hbound : ∀ k, ∀ᵐ w ∂(Measure.infinitePi fun _ : ℕ => κ), ‖F k w‖ ≤ 1 := by
    intro k
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_one_iff.mpr
    apply neg_nonpos.mpr
    apply Finset.sum_nonneg
    intro i hi
    exact hf0 i (w i)
  have hone : Integrable (fun _ : ℕ → M => (1 : ℝ))
      (Measure.infinitePi fun _ : ℕ => κ) := integrable_const 1
  have hFlim : ∀ᵐ w ∂(Measure.infinitePi fun _ : ℕ => κ),
      Tendsto (fun k => F k w) atTop (𝓝 (Ftop w)) := by
    filter_upwards [hfsum] with w hw
    have hsum : Tendsto (fun k => ∑ i : Fin k, f i (w i)) atTop
        (𝓝 (∑' n, f n (w n))) := by
      convert hw.hasSum.tendsto_sum_nat using 1
      funext k
      exact Fin.sum_univ_eq_sum_range (fun i => f i (w i)) k
    have hexp := (Real.continuous_exp.continuousAt.tendsto).comp hsum.neg
    simpa [F, Ftop, Function.comp_def] using hexp
  have hDCT := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun _ : ℕ → M => (1 : ℝ)) (fun k => (hFmeas k).aestronglyMeasurable) hone
    hbound hFlim
  have hGlim : Tendsto G atTop (𝓝 Gtop) := by
    have hsum : Tendsto (fun k => ∑ i : Fin k,
        -Real.log (∫ m, Real.exp (-f i m) ∂κ)) atTop
        (𝓝 (∑' n, -Real.log (∫ m, Real.exp (-f n m) ∂κ))) := by
      convert hgsum.hasSum.tendsto_sum_nat using 1
      funext k
      exact Fin.sum_univ_eq_sum_range
        (fun i => -Real.log (∫ m, Real.exp (-f i m) ∂κ)) k
    have hexp := (Real.continuous_exp.continuousAt.tendsto).comp hsum.neg
    simpa [G, Gtop, Function.comp_def, Finset.sum_neg_distrib] using hexp
  have hEq : ∀ k, ∫ w : ℕ → M, F k w ∂(Measure.infinitePi fun _ : ℕ => κ) = G k := by
    intro k
    exact integral_infinitePi_prefix_laplace_exp κ (fun i m => f i m)
      (fun i => hf i) (fun i m => hf0 i m)
  have hInt := hDCT
  have hInt' : Tendsto (fun k => G k) atTop
      (𝓝 (∫ w : ℕ → M, Ftop w ∂(Measure.infinitePi fun _ : ℕ => κ))) := by
    have hcongr : (fun k => ∫ w : ℕ → M, F k w ∂(Measure.infinitePi fun _ : ℕ => κ)) = G :=
      funext hEq
    rw [← hcongr]
    exact hInt
  have huniq := tendsto_nhds_unique hInt' hGlim
  simpa [Ftop, Gtop] using huniq

theorem exp_neg_integral_le_integral_exp_neg {M : Type*} [MeasurableSpace M]
    (κ : Measure M) [IsProbabilityMeasure κ] (f : M → ℝ) (hf : Measurable f)
    (hf0 : ∀ m, 0 ≤ f m) (hfi : Integrable f κ) :
    Real.exp (-∫ m, f m ∂κ) ≤ ∫ m, Real.exp (-f m) ∂κ := by
  have hExpMeas : Measurable (fun m => Real.exp (-f m)) :=
    Real.measurable_exp.comp (measurable_neg.comp hf)
  have hBound : ∀ᵐ m ∂κ, ‖Real.exp (-f m)‖ ≤ 1 := by
    filter_upwards with m
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 m))
  have hExpInt := LISPowerLaw.Proofs.PoissonRM.integrable_bounded_probability_aux
    κ (fun m => Real.exp (-f m)) hExpMeas hBound
  have hJensen :=
    (convexOn_exp.comp_linearMap (-LinearMap.id (R := ℝ) (M := ℝ))).map_integral_le
      (Real.continuous_exp.comp_continuousOn continuous_neg.continuousOn)
      isClosed_univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
      hfi hExpInt
  simpa using hJensen

theorem neg_log_integral_exp_neg_bounds {M : Type*} [MeasurableSpace M]
    (κ : Measure M) [IsProbabilityMeasure κ] (f : M → ℝ) (hf : Measurable f)
    (hf0 : ∀ m, 0 ≤ f m) (hfi : Integrable f κ) :
    0 ≤ -Real.log (∫ m, Real.exp (-f m) ∂κ) ∧
      -Real.log (∫ m, Real.exp (-f m) ∂κ) ≤ ∫ m, f m ∂κ := by
  have hJ := exp_neg_integral_le_integral_exp_neg κ f hf hf0 hfi
  have hExpMeas : Measurable (fun m => Real.exp (-f m)) :=
    Real.measurable_exp.comp (measurable_neg.comp hf)
  have hBound : ∀ᵐ m ∂κ, ‖Real.exp (-f m)‖ ≤ 1 := by
    filter_upwards with m
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 m))
  have hExpInt := LISPowerLaw.Proofs.PoissonRM.integrable_bounded_probability_aux
    κ (fun m => Real.exp (-f m)) hExpMeas hBound
  have hOneInt : Integrable (fun _ : M => (1 : ℝ)) κ := integrable_const 1
  have hqle : (∫ m, Real.exp (-f m) ∂κ) ≤ 1 := by
    calc
      (∫ m, Real.exp (-f m) ∂κ) ≤ ∫ _ : M, (1 : ℝ) ∂κ :=
        integral_mono_ae hExpInt hOneInt (Filter.Eventually.of_forall fun m =>
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 m)))
      _ = 1 := by simp
  have hqpos : 0 < ∫ m, Real.exp (-f m) ∂κ :=
    (Real.exp_pos _).trans_le hJ
  have hloglower : -∫ m, f m ∂κ ≤ Real.log (∫ m, Real.exp (-f m) ∂κ) :=
    (Real.le_log_iff_exp_le hqpos).2 hJ
  have hlogupper : Real.log (∫ m, Real.exp (-f m) ∂κ) ≤ 0 :=
    (Real.log_le_iff_le_exp hqpos).2 (by simpa using hqle)
  constructor
  · exact neg_nonneg.mpr hlogupper
  · linarith

theorem marked_laplace_exponent {α M : Type*} [MeasurableSpace α]
    [MeasurableSpace M] {μ : Measure α} [SigmaFinite μ]
    (κ : Measure M) [IsProbabilityMeasure κ] (f : α × M → ℝ)
    (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (hfi : Integrable f (μ.prod κ)) :
    let g : α → ℝ := fun x => -Real.log (∫ m, Real.exp (-f (x, m)) ∂κ)
    Measurable g ∧ (∀ x, 0 ≤ g x) ∧ Integrable g μ ∧
      Integrable (fun z => 1 - Real.exp (-f z)) (μ.prod κ) ∧
      ∫ x, 1 - Real.exp (-g x) ∂μ =
        ∫ z, 1 - Real.exp (-f z) ∂(μ.prod κ) := by
  let e : α × M → ℝ := fun z => Real.exp (-f z)
  let q : α → ℝ := fun x => ∫ m, e (x, m) ∂κ
  let g : α → ℝ := fun x => -Real.log (q x)
  have he : Measurable e := Real.measurable_exp.comp (measurable_neg.comp hf)
  have heStrong : StronglyMeasurable e := he.stronglyMeasurable
  have hqStrong : StronglyMeasurable q := heStrong.integral_prod_right'
  have hqMeas : Measurable q := hqStrong.measurable
  have hqInt (x : α) : Integrable (fun m => e (x, m)) κ := by
    apply LISPowerLaw.Proofs.PoissonRM.integrable_bounded_probability_aux κ
      (fun m => e (x, m)) (he.comp (measurable_const.prodMk measurable_id))
    filter_upwards with m
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 (x, m)))
  have hqpos (x : α) : 0 < q x := by
    dsimp [q, e]
    exact integral_exp_pos (f := fun m => -f (x, m)) (hqInt x)
  have hqle (x : α) : q x ≤ 1 := by
    dsimp [q, e]
    calc
      (∫ m, Real.exp (-f (x, m)) ∂κ) ≤ ∫ _ : M, (1 : ℝ) ∂κ :=
        integral_mono_ae (hqInt x) (integrable_const 1) <| Filter.Eventually.of_forall fun m =>
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 (x, m)))
      _ = 1 := by simp
  have hgMeas : Measurable g := by
    exact (measurable_neg.comp (Real.measurable_log.comp hqMeas))
  have hg0 (x : α) : 0 ≤ g x := by
    dsimp [g]
    exact neg_nonneg.mpr <| (Real.log_le_iff_le_exp (hqpos x)).2 (by simpa using hqle x)
  have hmean : Integrable (fun x => ∫ m, f (x, m) ∂κ) μ := hfi.integral_prod_left
  have hmeanStrong : StronglyMeasurable (fun x => ∫ m, f (x, m) ∂κ) :=
    hf.stronglyMeasurable.integral_prod_right'
  have hmean0 (x : α) : 0 ≤ ∫ m, f (x, m) ∂κ :=
    integral_nonneg fun m => hf0 (x, m)
  have hgBound : ∀ᵐ x ∂μ, ‖g x‖ ≤ ∫ m, f (x, m) ∂κ := by
    filter_upwards [hfi.prod_right_ae] with x hx
    have hsec : Measurable (fun m => f (x, m)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    have hlog := neg_log_integral_exp_neg_bounds κ (fun m => f (x, m)) hsec
      (fun m => hf0 (x, m)) hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]
    simpa [g, q, e] using hlog.2
  have hgInt : Integrable g μ := hmean.mono' hgMeas.aestronglyMeasurable hgBound
  let d : α × M → ℝ := fun z => 1 - e z
  have hdMeas : Measurable d := (measurable_const.sub he)
  have hd0 : ∀ z, 0 ≤ d z := by
    intro z
    dsimp [d, e]
    have h : Real.exp (-f z) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 z))
    linarith
  have hdBound : ∀ z, ‖d z‖ ≤ f z := by
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (hd0 z)]
    dsimp [d, e]
    have h := Real.add_one_le_exp (-f z)
    linarith
  have hdInt : Integrable d (μ.prod κ) := hfi.mono' hdMeas.aestronglyMeasurable
    (Filter.Eventually.of_forall hdBound)
  have hqDefect (x : α) :
      ∫ m, d (x, m) ∂κ = 1 - Real.exp (-g x) := by
    have hdSec : Integrable (fun m => d (x, m)) κ := by
      apply LISPowerLaw.Proofs.PoissonRM.integrable_bounded_probability_aux κ
        (fun m => d (x, m)) (hdMeas.comp (measurable_const.prodMk measurable_id))
      filter_upwards with m
      rw [Real.norm_eq_abs, abs_of_nonneg (hd0 (x, m))]
      have h := Real.add_one_le_exp (-f (x, m))
      dsimp [d, e] at h ⊢
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 (x, m))),
        Real.exp_nonneg (-f (x, m))]
    calc
      ∫ m, d (x, m) ∂κ = (∫ _ : M, (1 : ℝ) ∂κ) - ∫ m, e (x, m) ∂κ := by
        simp only [d]
        rw [integral_sub (integrable_const 1) (hqInt x), integral_const]
      _ = 1 - Real.exp (-g x) := by
        simp [g, q, e, Real.exp_log (hqpos x)]
  have hFubini := integral_prod d hdInt
  refine ⟨hgMeas, hg0, hgInt, hdInt, ?_⟩
  calc
    ∫ x, 1 - Real.exp (-g x) ∂μ = ∫ x, ∫ m, d (x, m) ∂κ ∂μ := by
      congr 1
      funext x
      exact (hqDefect x).symm
    _ = ∫ z, d z ∂(μ.prod κ) := hFubini.symm

open Classical in
theorem measurable_unmarked_sum {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] (Y : Ω → β) (hY : Measurable Y)
    (J : β → Set ℕ) (hJ : ∀ j, MeasurableSet {b | j ∈ J b})
    (x : ℕ → β → α) (hx : ∀ j, Measurable (x j)) :
    Measurable (fun ω => Measure.sum fun j : J (Y ω) => Measure.dirac (x j (Y ω))) := by
  apply MeasureTheory.Measure.measurable_of_measurable_coe
  intro A hA
  change Measurable (fun ω =>
    (Measure.sum (fun j : J (Y ω) => Measure.dirac (x j (Y ω)))) A)
  have hsum (ω : Ω) :
      (Measure.sum (fun j : J (Y ω) => Measure.dirac (x j (Y ω)))) A =
        ∑' j : J (Y ω), (Measure.dirac (x j (Y ω))) A :=
    MeasureTheory.Measure.sum_apply _ hA
  rw [funext hsum]
  simp only [Measure.dirac_apply' _ hA]
  have hsub (ω : Ω) :
      (∑' j : J (Y ω), A.indicator (fun _ : α => (1 : ℝ≥0∞)) (x j (Y ω))) =
        ∑' n : ℕ, (J (Y ω)).indicator
          (fun n => A.indicator (fun _ : α => (1 : ℝ≥0∞)) (x n (Y ω))) n :=
    tsum_subtype (J (Y ω)) (fun n => A.indicator (fun _ : α => (1 : ℝ≥0∞)) (x n (Y ω)))
  simp only [Set.indicator_apply, Pi.one_apply] at hsub ⊢
  rw [funext hsub]
  apply Measurable.tsum
  intro j
  have hinside : MeasurableSet {ω | x j (Y ω) ∈ A} :=
    (hA.preimage ((hx j).comp hY))
  have houter : MeasurableSet {ω | j ∈ J (Y ω)} := (hJ j).preimage hY
  apply Measurable.ite houter
  · exact Measurable.ite hinside measurable_const measurable_const
  · exact measurable_const

theorem hasLaw_pair_coordinate {Ω β M : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace M] {P : Measure Ω}
    (κ : Measure M) [IsProbabilityMeasure κ] [IsProbabilityMeasure P]
    (Y : Ω → β) (hY : Measurable Y) (s : Ω → ℕ → M)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => κ) P) (hYs : IndepFun Y s P)
    (j : ℕ) :
    HasLaw (fun ω => (Y ω, s ω j)) ((P.map Y).prod κ) P := by
  let E : (β × (ℕ → M)) → β × M := fun p => (p.1, p.2 j)
  have hE : Measurable E := by fun_prop
  have hMapE : Measure.map E ((P.map Y).prod
      (Measure.infinitePi fun _ : ℕ => κ)) = (P.map Y).prod κ := by
    change Measure.map (Prod.map id (fun w : ℕ → M => w j)) _ = _
    rw [← MeasureTheory.Measure.map_prod_map _ _ measurable_id (measurable_pi_apply j)]
    simp [Measure.infinitePi_map_eval]
  have hPair := hasLaw_pair_of_indep κ Y hY s hs hYs
  have hMap : P.map (fun ω => (Y ω, s ω j)) = (P.map Y).prod κ := by
    calc
      P.map (fun ω => (Y ω, s ω j)) =
          Measure.map (E ∘ fun ω => (Y ω, s ω)) P := by
            congr 1
      _ = Measure.map E (P.map fun ω => (Y ω, s ω)) :=
        (hE.aemeasurable.map_map_of_aemeasurable hPair.aemeasurable).symm
      _ = (P.map Y).prod κ := by rw [hPair.map_eq, hMapE]
  exact ⟨(hE.comp_aemeasurable hPair.aemeasurable), hMap⟩

open Classical in
theorem lintegral_marked_measure_eq_prod {Ω α β M : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace M]
    {P : Measure Ω} {μ : Measure α} [SigmaFinite μ]
    (κ : Measure M) [IsProbabilityMeasure κ] [IsProbabilityMeasure P]
    (Y : Ω → β) (hY : Measurable Y) (s : Ω → ℕ → M)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => κ) P) (hYs : IndepFun Y s P)
    (J : β → Set ℕ) (hJ : ∀ j, MeasurableSet {b | j ∈ J b})
    (x : ℕ → β → α) (hx : ∀ j, Measurable (x j))
    (h0 : IsLaplacePRM
      (fun ω => Measure.sum fun j : J (Y ω) => Measure.dirac (x j (Y ω))) P μ)
    (f : α × M → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ z, f z ∂(Measure.sum fun j : J (Y ω) =>
      Measure.dirac (x j (Y ω), s ω j)) ∂P = ∫⁻ z, f z ∂(μ.prod κ) := by
  let N₀ := fun ω => Measure.sum fun j : J (Y ω) => Measure.dirac (x j (Y ω))
  let Nₘ := fun ω => Measure.sum fun j : J (Y ω) =>
    Measure.dirac (x j (Y ω), s ω j)
  let Nβ := fun b : β => Measure.sum fun j : J b => Measure.dirac (x j b)
  let h := fun a : α => ∫⁻ m, f (a, m) ∂κ
  let u := fun j : ℕ => fun z : β × M =>
    if j ∈ J z.1 then f (x j z.1, z.2) else 0
  let v := fun j : ℕ => fun b : β =>
    if j ∈ J b then h (x j b) else 0
  have hh : Measurable h := hf.lintegral_prod_right'
  have hN₀m : Measurable N₀ := measurable_unmarked_sum Y hY J hJ x hx
  have hNβm : Measurable Nβ := measurable_unmarked_sum id measurable_id J hJ x hx
  have hu (j : ℕ) : Measurable (u j) := by
    apply Measurable.ite ((hJ j).preimage measurable_fst)
    · exact hf.comp (((hx j).comp measurable_fst).prodMk measurable_snd)
    · exact measurable_const
  have hv (j : ℕ) : Measurable (v j) := by
    apply Measurable.ite (hJ j)
    · exact hh.comp ((hx j).comp measurable_id)
    · exact measurable_const
  have hterm (j : ℕ) :
      ∫⁻ ω, u j (Y ω, s ω j) ∂P = ∫⁻ b, v j b ∂(P.map Y) := by
    let hj := hasLaw_pair_coordinate κ Y hY s hs hYs j
    calc
      ∫⁻ ω, u j (Y ω, s ω j) ∂P =
          ∫⁻ z, u j z ∂(P.map (fun ω => (Y ω, s ω j))) :=
            (MeasureTheory.lintegral_map' (hu j).aemeasurable hj.aemeasurable).symm
      _ = ∫⁻ z, u j z ∂((P.map Y).prod κ) := by rw [hj.map_eq]
      _ = ∫⁻ b, ∫⁻ m, u j (b, m) ∂κ ∂(P.map Y) :=
        MeasureTheory.lintegral_prod (u j) (hu j).aemeasurable
      _ = ∫⁻ b, v j b ∂(P.map Y) := by
        apply lintegral_congr
        intro b
        by_cases hb : j ∈ J b <;> simp [u, v, h, hb]
  have hNmEq (ω : Ω) :
      ∫⁻ z, f z ∂Nₘ ω = ∑' j : ℕ, u j (Y ω, s ω j) := by
    change ∫⁻ z, f z ∂(Measure.sum (fun j : J (Y ω) =>
      Measure.dirac (x j (Y ω), s ω j))) = _
    rw [MeasureTheory.lintegral_sum_measure]
    simp_rw [lintegral_dirac' _ hf]
    calc
      ∑' j : J (Y ω), f (x j (Y ω), s ω j) =
          ∑' n : ℕ, (J (Y ω)).indicator
            (fun n => f (x n (Y ω), s ω n)) n :=
              tsum_subtype (J (Y ω)) (fun n => f (x n (Y ω), s ω n))
      _ = ∑' j : ℕ, u j (Y ω, s ω j) := by simp [u, Set.indicator_apply]
  have hN₀Eq (b : β) :
      ∫⁻ a, h a ∂Nβ b = ∑' j : ℕ, v j b := by
    rw [MeasureTheory.lintegral_sum_measure]
    simp_rw [lintegral_dirac' _ hh]
    calc
      ∑' j : J b, h (x j b) =
          ∑' n : ℕ, (J b).indicator (fun n => h (x n b)) n :=
            tsum_subtype (J b) (fun n => h (x n b))
      _ = ∑' j : ℕ, v j b := by simp [v, Set.indicator_apply]
  have hN₀inner : Measurable (fun b => ∫⁻ a, h a ∂Nβ b) :=
    (MeasureTheory.Measure.measurable_lintegral hh).comp hNβm
  calc
    ∫⁻ ω, ∫⁻ z, f z ∂Nₘ ω ∂P = ∫⁻ ω, ∑' j : ℕ, u j (Y ω, s ω j) ∂P := by
      apply lintegral_congr
      exact fun ω => hNmEq ω
    _ = ∑' j : ℕ, ∫⁻ ω, u j (Y ω, s ω j) ∂P := by
      rw [lintegral_tsum]
      exact fun j => (hu j).comp_aemeasurable
        (hasLaw_pair_coordinate κ Y hY s hs hYs j).aemeasurable
    _ = ∑' j : ℕ, ∫⁻ b, v j b ∂(P.map Y) := tsum_congr hterm
    _ = ∫⁻ b, ∑' j : ℕ, v j b ∂(P.map Y) := by
      rw [lintegral_tsum]
      exact fun j => (hv j).aemeasurable
    _ = ∫⁻ b, ∫⁻ a, h a ∂Nβ b ∂(P.map Y) := by
      apply lintegral_congr
      exact fun b => (hN₀Eq b).symm
    _ = ∫⁻ ω, ∫⁻ a, h a ∂N₀ ω ∂P :=
      MeasureTheory.lintegral_map' hN₀inner.aemeasurable hY.aemeasurable
    _ = ∫⁻ a, h a ∂μ :=
      LISPowerLaw.Proofs.PoissonRM.IsLaplacePRM.lintegral_lintegral
        h0 hN₀m.aemeasurable h hh
    _ = ∫⁻ z, f z ∂(μ.prod κ) := (MeasureTheory.lintegral_prod f hf.aemeasurable).symm

theorem aemeasurable_marked_sum {Ω α β M : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace M]
    {P : Measure Ω} (κ : Measure M) (Y : Ω → β) (hY : Measurable Y)
    (s : Ω → ℕ → M)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => κ) P)
    (J : β → Set ℕ) (hJ : ∀ j, MeasurableSet {b | j ∈ J b})
    (x : ℕ → β → α) (hx : ∀ j, Measurable (x j)) :
    AEMeasurable (fun ω => Measure.sum fun j : J (Y ω) =>
      Measure.dirac (x j (Y ω), s ω j)) P := by
  classical
  let sm := hs.aemeasurable.mk s
  have hsm : Measurable sm := hs.aemeasurable.measurable_mk
  have hNm' : Measurable (fun ω =>
      Measure.sum fun j : J (Y ω) => Measure.dirac (x j (Y ω), sm ω j)) := by
    apply MeasureTheory.Measure.measurable_of_measurable_coe
    intro A hA
    have hsum (ω : Ω) :
        (Measure.sum fun j : J (Y ω) => Measure.dirac (x j (Y ω), sm ω j)) A =
          ∑' j : J (Y ω), (Measure.dirac (x j (Y ω), sm ω j)) A :=
      MeasureTheory.Measure.sum_apply _ hA
    rw [funext hsum]
    simp only [Measure.dirac_apply' _ hA]
    have hsub (ω : Ω) :
        (∑' j : J (Y ω), A.indicator (fun _ : α × M => (1 : ℝ≥0∞))
          (x j (Y ω), sm ω j)) =
        ∑' n : ℕ, (J (Y ω)).indicator (fun n => A.indicator
          (fun _ : α × M => (1 : ℝ≥0∞)) (x n (Y ω), sm ω n)) n :=
      tsum_subtype (J (Y ω)) (fun n => A.indicator
        (fun _ : α × M => (1 : ℝ≥0∞)) (x n (Y ω), sm ω n))
    change Measurable (fun ω => ∑' j : J (Y ω), A.indicator
      (fun _ : α × M => (1 : ℝ≥0∞)) (x j (Y ω), sm ω j))
    rw [funext hsub]
    apply Measurable.tsum
    intro j
    have hmem : MeasurableSet {ω | (x j (Y ω), sm ω j) ∈ A} :=
      hA.preimage (((hx j).comp hY).prodMk ((measurable_pi_apply j).comp hsm))
    have hidx : MeasurableSet {ω | j ∈ J (Y ω)} := (hJ j).preimage hY
    change Measurable (fun ω => if j ∈ J (Y ω) then
      if (x j (Y ω), sm ω j) ∈ A then (1 : ℝ≥0∞) else 0 else 0)
    exact Measurable.ite hidx (Measurable.ite hmem measurable_const measurable_const)
      measurable_const
  have heq : (fun ω => Measure.sum fun j : J (Y ω) =>
      Measure.dirac (x j (Y ω), s ω j)) =ᵐ[P] fun ω =>
        Measure.sum fun j : J (Y ω) => Measure.dirac (x j (Y ω), sm ω j) := by
    filter_upwards [hs.aemeasurable.ae_eq_mk] with ω hω
    rw [hω]
  exact hNm'.aemeasurable.congr heq.symm

theorem ae_integrable_marked_of_integrable {Ω α β M : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace M]
    {P : Measure Ω} {μ : Measure α} [SigmaFinite μ]
    (κ : Measure M) [IsProbabilityMeasure κ] [IsProbabilityMeasure P]
    (Y : Ω → β) (hY : Measurable Y) (s : Ω → ℕ → M)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => κ) P) (hYs : IndepFun Y s P)
    (J : β → Set ℕ) (hJ : ∀ j, MeasurableSet {b | j ∈ J b})
    (x : ℕ → β → α) (hx : ∀ j, Measurable (x j))
    (h0 : IsLaplacePRM
      (fun ω => Measure.sum fun j : J (Y ω) => Measure.dirac (x j (Y ω))) P μ)
    {f : α × M → ℝ} (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (hfi : Integrable f (μ.prod κ)) :
    ∀ᵐ ω ∂P, Integrable f (Measure.sum fun j : J (Y ω) =>
      Measure.dirac (x j (Y ω), s ω j)) := by
  classical
  let F : α × M → ℝ≥0∞ := fun z => ENNReal.ofReal (f z)
  have hmean := lintegral_marked_measure_eq_prod κ Y hY s hs hYs J hJ x hx h0 F
    (ENNReal.measurable_ofReal.comp hf)
  have hmeanFinite : ∫⁻ z, F z ∂(μ.prod κ) ≠ ∞ := by
    have hfinite := (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall hf0)).mp hfi.2
    exact ne_of_lt (by simpa [F] using hfinite)
  let Nm : Ω → Measure (α × M) := fun ω =>
    Measure.sum fun j : J (Y ω) => Measure.dirac (x j (Y ω), s ω j)
  have hNm : AEMeasurable Nm P := by
    exact aemeasurable_marked_sum κ Y hY s hs J hJ x hx
  have hlinMeas : AEMeasurable (fun ω => ∫⁻ z, F z ∂Nm ω) P :=
    (MeasureTheory.Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf)).comp_aemeasurable hNm
  have htotalFinite :
      (∫⁻ ω, ∫⁻ z, F z ∂Nm ω ∂P) ≠ ∞ := by
    change (∫⁻ ω, ∫⁻ z, F z ∂(Measure.sum fun j : J (Y ω) =>
      Measure.dirac (x j (Y ω), s ω j)) ∂P) ≠ ∞
    rw [hmean]
    exact hmeanFinite
  have hlinFinite : ∀ᵐ ω ∂P, (∫⁻ z, F z ∂Nm ω) ≠ ∞ := by
    have h := ae_lt_top' hlinMeas htotalFinite
    filter_upwards [h] with ω hω
    exact hω.ne
  filter_upwards [hlinFinite] with ω hω
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf0)).2
  exact lt_top_iff_ne_top.mpr (by simpa [Nm, F] using hω)

end LISPowerLaw.Proofs.PoissonMarking
