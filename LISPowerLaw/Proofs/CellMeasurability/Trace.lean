module

public import Mathlib
public import Mathlib.MeasureTheory.MeasurableSpace.Prod

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open Set
open scoped unitInterval ENNReal NNReal

namespace LISPowerLaw.Proofs.CellMeasurability

private def evalCylinders : Set (Set C(I, ℝ)) :=
  {s | ∃ (t : I) (u : Set ℝ), MeasurableSet u ∧ s = {f | f t ∈ u}}

private lemma measurableSpace_continuousPath_eq_evalCylinders :
    MeasurableSpace.generateFrom evalCylinders =
      (inferInstance : MeasurableSpace C(I, ℝ)) := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro s ⟨t, u, hu, rfl⟩
    exact (continuous_eval_const t).measurable hu
  · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    refine iSup_le fun t => ?_
    have hmeas : Measurable[MeasurableSpace.generateFrom evalCylinders]
        (fun f : C(I, ℝ) => f t) := by
      intro u hu
      exact MeasurableSpace.measurableSet_generateFrom ⟨t, u, hu, rfl⟩
    exact hmeas.comap_le

private def hasRawTrace (s : Set C(I, ℝ)) : Prop :=
  ∃ A : Set (I → ℝ), MeasurableSet A ∧
    ∀ f : C(I, ℝ), ((f : I → ℝ) ∈ A ↔ f ∈ s)

private theorem exists_raw_trace (s : Set C(I, ℝ)) (hs : MeasurableSet s) :
    hasRawTrace s := by
  have hs' : MeasurableSet[MeasurableSpace.generateFrom evalCylinders] s := by
    rw [measurableSpace_continuousPath_eq_evalCylinders]
    exact hs
  refine MeasurableSpace.generateFrom_induction evalCylinders
    (fun s _ => hasRawTrace s) ?_ ?_ ?_ ?_ s hs'
  · intro u hu hs
    rcases hu with ⟨t, v, hv, rfl⟩
    refine ⟨{g | g t ∈ v}, (measurable_pi_apply t) hv, ?_⟩
    intro f
    rfl
  · exact ⟨∅, MeasurableSet.empty, by simp⟩
  · intro t ht ⟨A, hA, htrace⟩
    exact ⟨Aᶜ, hA.compl, fun f => by simpa using not_congr (htrace f)⟩
  · intro S hS hSS
    choose A hA htrace using hSS
    refine ⟨⋃ n, A n, MeasurableSet.iUnion hA, ?_⟩
    intro f
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, (htrace n f).mp hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, (htrace n f).mpr hn⟩

theorem exists_trace_of_measurableSet {X : Type*} [MeasurableSpace X]
    {B : Set (C(I, ℝ) × X)} (hB : MeasurableSet B) :
    ∃ A : Set ((I → ℝ) × X), MeasurableSet A ∧
      ∀ (f : C(I, ℝ)) (x : X), (((f : I → ℝ), x) ∈ A ↔ (f, x) ∈ B) := by
  let boxes : Set (Set (C(I, ℝ) × X)) :=
    Set.image2 (· ×ˢ ·)
      {s : Set C(I, ℝ) | MeasurableSet s} {t : Set X | MeasurableSet t}
  rw [← generateFrom_prod] at hB
  refine MeasurableSpace.generateFrom_induction boxes
    (fun s _ => ∃ A : Set ((I → ℝ) × X), MeasurableSet A ∧
      ∀ (f : C(I, ℝ)) (x : X), (((f : I → ℝ), x) ∈ A ↔ (f, x) ∈ s))
    ?_ ?_ ?_ ?_ B hB
  · rintro s ⟨u, hu, t, ht, rfl⟩ hs
    obtain ⟨A, hA, htrace⟩ := exists_raw_trace u hu
    refine ⟨A ×ˢ t, hA.prod ht, ?_⟩
    intro f x
    change (((f : I → ℝ) ∈ A ∧ x ∈ t) ↔ (f, x) ∈ u ×ˢ t)
    simp only [Set.mem_prod]
    exact Iff.and (htrace f) Iff.rfl
  · exact ⟨∅, MeasurableSet.empty, by simp⟩
  · rintro s hs ⟨A, hA, htrace⟩
    exact ⟨Aᶜ, hA.compl, fun f x => by simpa using not_congr (htrace f x)⟩
  · intro S hS hSS
    choose A hA htrace using hSS
    refine ⟨⋃ n, A n, MeasurableSet.iUnion hA, ?_⟩
    intro f x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, (htrace n f x).mp hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, (htrace n f x).mpr hn⟩

private theorem ereal_iSup_rat_lt (x : EReal) :
    (⨆ q : ℚ, if ((q : ℝ) : EReal) < x then ((q : ℝ) : EReal) else ⊥) = x := by
  apply le_antisymm
  · refine iSup_le fun q => ?_
    split_ifs with h
    · exact h.le
    · exact bot_le
  · refine le_of_forall_lt ?_
    intro y hy
    obtain ⟨q, hyq, hqx⟩ := EReal.exists_rat_btwn_of_lt hy
    have hq : (if ((q : ℝ) : EReal) < x then ((q : ℝ) : EReal) else ⊥) =
        ((q : ℝ) : EReal) := by simp [hqx]
    calc
      y < ((q : ℝ) : EReal) := hyq
      _ = (if ((q : ℝ) : EReal) < x then ((q : ℝ) : EReal) else ⊥) := hq.symm
      _ ≤ ⨆ r : ℚ, if ((r : ℝ) : EReal) < x then ((r : ℝ) : EReal) else ⊥ :=
        le_iSup_of_le q le_rfl

theorem exists_measurable_extension {X : Type*} [MeasurableSpace X]
    {g : C(I, ℝ) × X → EReal} (hg : Measurable g) :
    ∃ G : (I → ℝ) × X → EReal, Measurable G ∧
      ∀ (f : C(I, ℝ)) (x : X), G ((f : I → ℝ), x) = g (f, x) := by
  classical
  have hlevel (q : ℚ) : MeasurableSet {z : C(I, ℝ) × X |
      ((q : ℝ) : EReal) < g z} := by
    exact (measurableSet_Ioi.preimage hg)
  choose A hA htrace using fun q => exists_trace_of_measurableSet (hlevel q)
  let G : (I → ℝ) × X → EReal := fun z =>
    ⨆ q : ℚ, if z ∈ A q then ((q : ℝ) : EReal) else ⊥
  have hG : Measurable G := by
    apply Measurable.iSup
    intro q
    exact Measurable.ite (hA q) measurable_const measurable_const
  refine ⟨G, hG, ?_⟩
  intro f x
  have hterms : ∀ q : ℚ,
      (if ((f : I → ℝ), x) ∈ A q then ((q : ℝ) : EReal) else ⊥) =
        (if ((q : ℝ) : EReal) < g (f, x) then ((q : ℝ) : EReal) else ⊥) := by
    intro q
    by_cases hq : ((q : ℝ) : EReal) < g (f, x)
    · simp [hq, htrace q f x]
    · simp [hq, htrace q f x]
  change (⨆ q : ℚ, if ((f : I → ℝ), x) ∈ A q then ((q : ℝ) : EReal) else ⊥) = _
  rw [funext hterms]
  exact ereal_iSup_rat_lt (g (f, x))

end LISPowerLaw.Proofs.CellMeasurability

end
