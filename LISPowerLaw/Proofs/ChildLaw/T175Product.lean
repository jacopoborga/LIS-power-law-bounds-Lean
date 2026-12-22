module

public import LISPowerLaw.Proofs.ChildLaw.T175Orders

/-! Project two distinct states and disjoint lists of uniform coordinates from T128. Reorder
the product to pair each state with its own list, then identify each marginal by T161. -/

@[expose] public section

namespace LISPowerLaw.Proofs.ChildLaw

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal


noncomputable def tagLaw (k : ℕ) := Measure.pi fun _ : Fin k => (volume : Measure I)

theorem project_uniform_blocks {J : Type*} [Fintype J] {k l : ℕ}
    (a : Fin k → J) (b : Fin l → J)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j) :
    MeasurePreserving (fun x : J → I => (x ∘ a, x ∘ b))
      (Measure.pi fun _ : J => (volume : Measure I)) ((tagLaw k).prod (tagLaw l)) := by
  let d := Sum.elim a b
  have hd : Function.Injective d := by
    rintro (i|i) (j|j) hij
    · exact congrArg Sum.inl (ha hij)
    · exact (hab i j hij).elim
    · exact (hab j i hij.symm).elim
    · exact congrArg Sum.inr (hb hij)
  have h : MeasurePreserving (fun x : J → I => fun i => x (d i))
      (Measure.pi fun _ : J => (volume : Measure I))
      (Measure.pi fun _ : Fin k ⊕ Fin l => (volume : Measure I)) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : J => (volume : Measure I)) hd)
  exact (measurePreserving_sumPiEquivProdPi
    (fun _ : Fin k ⊕ Fin l => (volume : Measure I))).comp h

theorem regroup_independent_pairs {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (α : Measure A) (β : Measure B) (γ : Measure C) (δ : Measure D)
    [SFinite α] [SFinite β] [SFinite γ] [SFinite δ] :
    MeasurePreserving (fun z : (A × B) × (C × D) => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      ((α.prod β).prod (γ.prod δ)) ((α.prod γ).prod (β.prod δ)) := by
  have hswap : MeasurePreserving (@Prod.swap B C) (β.prod γ) (γ.prod β) :=
    Measure.measurePreserving_swap
  have h := (measurePreserving_prodAssoc γ β δ).comp
    ((hswap.prod (MeasurePreserving.id δ)).comp (measurePreserving_prodAssoc β γ δ).symm)
  exact (measurePreserving_prodAssoc α γ (β.prod δ)).symm.comp
    (((MeasurePreserving.id α).prod h).comp (measurePreserving_prodAssoc α β (γ.prod δ)))

noncomputable def referenceLaw {J K : Type} [Fintype J] [Fintype K] (μ : Measure CellState) :
    Measure ((K → CellState) × (J → ℝ)) :=
  (Measure.pi fun _ : K => μ).prod (Measure.pi fun _ : J =>
    (volume : Measure ℝ).restrict (Set.Icc 0 1))

theorem project_reference_blocks {J K : Type} [Fintype J] [Fintype K]
    (μ : Measure CellState) [IsProbabilityMeasure μ] {k l : ℕ}
    (a : Fin k → J) (b : Fin l → J) (u v : K)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j) (huv : u ≠ v) :
    MeasurePreserving (fun z : (K → CellState) × (J → ℝ) =>
      ((fun i => (z.1 u, z.2 (a i))), (fun j => (z.1 v, z.2 (b j)))))
      (referenceLaw μ) (((μ.prod (tagLaw k)).map rootBlock).prod
        ((μ.prod (tagLaw l)).map rootBlock)) := by
  have hstates : MeasurePreserving (fun z : K → CellState => (z u, z v))
      (Measure.pi fun _ : K => μ) (μ.prod μ) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_eval_prod (P := fun _ : K => μ) huv)
  have htags := project_uniform_blocks a b ha hb hab
  have hreal := measurePreserving_pi (fun _ : J => (volume : Measure I))
    (fun _ : J => (volume : Measure ℝ).restrict (Set.Icc 0 1))
    (f := fun _ x => (x : ℝ)) (fun _ => unitInterval.measurePreserving_subtypeVal)
  have hf := (MeasurePreserving.id (Measure.pi fun _ : K => μ)).prod hreal
  have hr (m : ℕ) : MeasurePreserving (@rootBlock m) (μ.prod (tagLaw m))
      ((μ.prod (tagLaw m)).map rootBlock) := ⟨measurable_rootBlock m, rfl⟩
  have : IsProbabilityMeasure (tagLaw k) := by unfold tagLaw; infer_instance
  have : IsProbabilityMeasure (tagLaw l) := by unfold tagLaw; infer_instance
  have hp := ((hr k).prod (hr l)).comp
    ((regroup_independent_pairs μ μ (tagLaw k) (tagLaw l)).comp (hstates.prod htags))
  refine ⟨by fun_prop, ?_⟩
  unfold referenceLaw
  rw [← hf.map_eq, Measure.map_map (by fun_prop) hf.measurable]
  exact hp.map_eq

noncomputable def sampleMass {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (V : Ω → ℕ → I) (k : ℕ) (B : Set ℕ) :=
  P {ω | permLIS (inducedPerm fun i : Fin k =>
    (V ω i, excPsi (e ω) (s ω) (V ω i))) ∈ B}

theorem reference_order_mass {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (V : Ω → ℕ → I)
    (heval : ∀ t : I, Measurable fun ω => e ω t) (he : IsBrownianExcursion e P)
    (hs : HasLaw s (Measure.infinitePi fun _ : ℕ => bernoulliMeasure Sign.plus Sign.minus p) P)
    (hes : IndepFun (fun ω t => e ω t) s P)
    (hV : HasLaw V (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) P)
    (hind : IndepFun (fun ω => ((fun t => e ω t : I → ℝ), s ω)) V P) :
    let μ := P.map fun ω => rootState (e ω) (s ω)
    IsProbabilityMeasure μ ∧ ∀ k B,
      ((μ.prod (tagLaw k)).map rootBlock) (orderEvent k B) = sampleMass P e s V k B := by
  let X := fun ω => ((fun t => e ω t : I → ℝ), s ω)
  let F := fun z : (I → ℝ) × (ℕ → Sign) =>
    rootState (measurableContinuousPathExtension z.1) z.2
  have hF : Measurable F := measurable_rootState_raw
  have hX : AEMeasurable X P := (measurable_pi_iff.mpr heval).aemeasurable.prodMk hs.aemeasurable
  have hFX : F ∘ X = fun ω => rootState (e ω) (s ω) := by
    funext ω
    exact congrArg (fun g => rootState g (s ω))
      (ContinuousMap.ext fun t => congrFun (measurableContinuousPathExtension_eq
        (e ω).continuous) t)
  let μ := P.map fun ω => rootState (e ω) (s ω)
  have hroot : HasLaw (fun ω => rootState (e ω) (s ω)) μ P := by
    exact ⟨hFX ▸ hF.comp_aemeasurable hX, rfl⟩
  refine ⟨hroot.isProbabilityMeasure_iff.mp inferInstance, ?_⟩
  intro k B
  have hi := (indepFun_finTagProjection X V hind k).comp hF measurable_id
  rw [hFX] at hi
  have hpair := hi.hasLaw_prod hroot (hasLaw_finTagProjection (n := k) V hV)
  change ((μ.prod (tagLaw k)).map rootBlock) _ = _
  rw [Measure.map_apply (measurable_rootBlock k) (measurableSet_orderEvent k B)]
  unfold tagLaw
  rw [← hpair.map_eq, Measure.map_apply_of_aemeasurable hpair.aemeasurable
    ((measurableSet_orderEvent k B).preimage (measurable_rootBlock k))]
  apply measure_congr
  filter_upwards [ae_excPrec_iff_excPsi_lt_finPairs (n := k) p hp0 hp1 e s
    (fun i ω => V ω i) heval he hs hes hV hind] with ω hω
  exact (mem_orderEvent_iff (orderCode_rootBlock (e ω) (s ω)
    (fun i : Fin k => V ω i) hω) B)

end LISPowerLaw.Proofs.ChildLaw

end

