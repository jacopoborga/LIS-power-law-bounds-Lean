module

public import LISPowerLaw.Proofs.Branching.FiniteLaw
public import LISPowerLaw.Proofs.Branching.PositionIntegral
public import LISPowerLaw.Proofs.Branching.StateIntegral

/-! Finite induction for one signed path per occupied label and one position per tag. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Branching

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal
open TagBranching Classical

noncomputable section

variable {k : ℕ} {Q : Measure C(I, ℝ)} [IsProbabilityMeasure Q] {h : ℝ}
  {J : Finset (Fin k)} {π : Fin k → Fin k} {B : Set (Past k)}

def rep (J : Finset (Fin k)) (π : Fin k → Fin k) (l : J.image π) : J :=
  ⟨choose (Finset.mem_image.mp l.property), (choose_spec (Finset.mem_image.mp l.property)).1⟩

theorem rep_label (l : J.image π) : π (rep J π l) = l.val :=
  (choose_spec (Finset.mem_image.mp l.property)).2

def states (h : ℝ) (J : Finset (Fin k)) (π : Fin k → Fin k) (x : Sample k)
    (l : J.image π) := Xstate h (rep J π l) x

def positions (h : ℝ) (J : Finset (Fin k)) (x : Sample k) (i : J) := Xpos h i x

theorem meas_states : Measurable (states h J π) :=
  measurable_pi_iff.mpr fun _ => meas_Xstate _ _

theorem meas_positions : Measurable (positions h J) :=
  measurable_pi_iff.mpr fun _ => meas_Xpos _ _

theorem map_states (hQ : IsBrownianExcursion id Q) (p : I) (hh : 0 ≤ h)
    (J : Finset (Fin k)) (π : Fin k → Fin k) (hB : MeasurableSet B) :
    ((sampleLaw Q p k).restrict (stratum h J π B)).map (states h J π) =
      sampleLaw Q p k (stratum h J π B) • Measure.pi (fun _ : J.image π => signedLaw Q p) := by
  refine map_restrict_pi _ _ _ (meas_stratum _ _ _ hB)
    (fun l => Xstate h (rep J π l)) (fun l => meas_Xstate _ _) ?_
  intro l D hD hsub hstable T hT
  let i := rep J π l
  have hclosed {x y : Sample k} (hx : x ∈ D) (d : Move i h x y) : y ∈ D := by
    apply hstable x hx y (d.stratum_mem (hsub hx))
    intro j hj
    apply d.other_state (hsub hx) i.property (rep J π j)
    rw [rep_label j,show π i = l.val from rep_label l]
    exact fun he => hj (Subtype.ext he)
  apply event_factor hD hT (meas_Xstate h i)
  refine state_integral hQ p hh i _ (measurable_const.indicator hD) ?_ ?_
    _ (measurable_const.indicator hT)
  · intro x hx
    exact Set.indicator_of_notMem (fun hd => hx ((hsub hd).2.1 i)) _
  · intro x y d
    have he : x ∈ D ↔ y ∈ D := ⟨fun hx => hclosed hx d,fun hy => hclosed hy d.symm⟩
    simp only [Set.indicator, he]

theorem map_positions (Q : Measure C(I, ℝ)) [IsProbabilityMeasure Q] (p : I)
    (h : ℝ) (J : Finset (Fin k)) (π : Fin k → Fin k) (hB : MeasurableSet B)
    {S : Set (J.image π → SignedPath)} (hS : MeasurableSet S) :
    ((sampleLaw Q p k).restrict (stratum h J π B ∩ states h J π ⁻¹' S)).map (positions h J) =
      sampleLaw Q p k (stratum h J π B ∩ states h J π ⁻¹' S) •
        Measure.pi (fun _ : J => uniformReal) := by
  refine map_restrict_pi _ _ _ ((meas_stratum _ _ _ hB).inter (hS.preimage meas_states))
    (fun j : J => Xpos h j) (fun j => meas_Xpos _ _) ?_
  intro i D hD hsub hstable T hT
  apply event_factor hD hT (meas_Xpos h i)
  refine pos_integral Q p h i _ (measurable_const.indicator hD) ?_ ?_
    _ (measurable_const.indicator hT)
  · intro x hx
    exact Set.indicator_of_notMem (fun hd => hx ((hsub hd).1.2.1 i)) _
  intro f u s t v ht hv
  let x : Sample k := ((f, Function.update u i.val t),s)
  let y : Sample k := ((f, Function.update u i.val v),s)
  have d : Move i h x y := move_tag ht hv
  have he : states h J π x = states h J π y := by
    funext l
    exact state_eq_of_cell (d.cell (rep J π l) le_rfl) s
  have hep (j : J) (hj : j ≠ i) : Xpos h j x = Xpos h j y :=
    congrArg (fun z => pos f z h) (d.tags j (fun e => hj (Subtype.ext e)))
  have hiff : x ∈ D ↔ y ∈ D := by
    constructor
    · intro hx
      apply hstable x hx y _ hep
      exact ⟨d.stratum_mem (hsub hx).1,show states h J π y ∈ S by rw [← he]; exact (hsub hx).2⟩
    · intro hy
      apply hstable y hy x _ (fun j hj => (hep j hj).symm)
      exact ⟨d.symm.stratum_mem (hsub hy).1,show states h J π x ∈ S by rw [he]; exact (hsub hy).2⟩
  change D.indicator (1 : Sample k → ℝ≥0∞) x = D.indicator 1 y
  simp only [Set.indicator,hiff,Pi.one_apply]

theorem joint_map (hQ : IsBrownianExcursion id Q) (p : I) (hh : 0 ≤ h)
    (J : Finset (Fin k)) (π : Fin k → Fin k) (hB : MeasurableSet B) :
    ((sampleLaw Q p k).restrict (stratum h J π B)).map
      (fun x => (states h J π x, positions h J x)) =
    sampleLaw Q p k (stratum h J π B) •
      (Measure.pi (fun _ : J.image π => signedLaw Q p)).prod
        (Measure.pi (fun _ : J => uniformReal)) := by
  have hA := meas_stratum h J π hB
  apply Measure.ext_prod
  intro S T hS hT
  have h1 := congrArg (fun ν : Measure (J.image π → SignedPath) => ν S) (map_states hQ p hh J π hB)
  have h2 := congrArg (fun ν : Measure (J → ℝ) => ν T) (map_positions Q p h J π hB hS)
  rw [Measure.map_apply meas_states hS,Measure.restrict_apply' hA,Set.inter_comm,
    smul_apply,smul_eq_mul] at h1
  rw [Measure.map_apply meas_positions hT,Measure.restrict_apply'
    (hA.inter (hS.preimage meas_states)),smul_apply,smul_eq_mul,h1] at h2
  rw [Measure.map_apply (meas_states.prodMk meas_positions) (hS.prod hT),
    Measure.restrict_apply' hA,smul_apply,smul_eq_mul,Measure.prod_prod,← mul_assoc,← h2]
  congr 1
  ext x
  simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_prod]
  tauto

end

end LISPowerLaw.Proofs.Branching

end
