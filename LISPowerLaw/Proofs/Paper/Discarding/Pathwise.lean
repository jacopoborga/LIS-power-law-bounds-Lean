module

public import LISPowerLaw.Frozen.D106_NotDiscardedUpTo
public import LISPowerLaw.Frozen.D195_NotDiscardedAbove
public import LISPowerLaw.Frozen.S76_taggedFragmentLength_antitone
public import LISPowerLaw.Proofs.BalancedPoisson.T134Geometry

/-! Pathwise reduction from event (5.2) to a finite balanced-height cutoff. -/

@[expose] public section

namespace LISPowerLaw.Proofs.Paper.Discarding

open MeasureTheory LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- If the balanced cell is at least `ε`, then every negative split at or
below its selected height is one of the splits tested by event (5.2). -/
theorem notDiscardedAbove_implies_notDiscardedUpTo
    (e : C(I, ℝ)) (s : ℕ → Sign) (η : I → Set I)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (t : I) (k : ℕ)
    (ε : Set.Ioo (0 : ℝ) 1)
    (hEvent : NotDiscardedAbove e s η t ε)
    (hTop : nthBalancedNegHeight e s r t k ≠ ⊤)
    (hBot : nthBalancedNegHeight e s r t k ≠ ⊥)
    (hlarge : (ε : ℝ) ≤
      taggedFragmentLength e t (nthBalancedNegHeight e s r t k).toReal) :
    NotDiscardedUpTo e s η r t k := by
  intro m hm hsg hmem hheight
  have hheightReal : (e m : ℝ) ≤ (nthBalancedNegHeight e s r t k).toReal := by
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_toReal hTop hBot]
    exact hheight
  have hlengthMono :=
    (taggedFragmentLength_antitone e t) hheightReal
  exact hEvent m hm hsg hmem (le_trans hlarge hlengthMono)

/-- Event (5.2) is contained in the union of survival through the balanced
height and the event that the balanced cell is smaller than `ε`. -/
theorem notDiscardedAbove_subset_survival_or_smallCell
    (e : C(I, ℝ)) (s : ℕ → Sign) (η : I → Set I)
    (r : Set.Ioo (1 / 2 : ℝ) 1) (t : I) (k : ℕ)
    (ε : Set.Ioo (0 : ℝ) 1)
    (hEvent : NotDiscardedAbove e s η t ε) :
    NotDiscardedUpTo e s η r t k ∨
      (volume (balancedCell e s r t k)).toReal < (ε : ℝ) := by
  by_cases hTop : nthBalancedNegHeight e s r t k = ⊤
  · right
    simpa [balancedCell, hTop] using ε.2.1
  · by_cases hBot : nthBalancedNegHeight e s r t k = ⊥
    · right
      simpa [balancedCell, hBot] using ε.2.1
    · by_cases hsmall : (volume (balancedCell e s r t k)).toReal < (ε : ℝ)
      · exact Or.inr hsmall
      · left
        have hvol := LISPowerLaw.Proofs.BalancedPoisson.balancedCell_volume_eq_taggedFragmentLength
          e s r t k hTop hBot
        have hlarge : (ε : ℝ) ≤
            taggedFragmentLength e t (nthBalancedNegHeight e s r t k).toReal := by
          rw [← hvol]
          exact le_of_not_gt hsmall
        exact notDiscardedAbove_implies_notDiscardedUpTo e s η r t k ε
          hEvent hTop hBot hlarge

/-- The pointwise event reduction gives the corresponding probability union
bound, without requiring extra measurability hypotheses on either event. -/
theorem notDiscardedAbove_probability_le_survival_add_smallCell
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e : Ω → C(I, ℝ)) (s : Ω → ℕ → Sign) (U : Ω → I)
    (η : Ω → I → Set I) (r : Set.Ioo (1 / 2 : ℝ) 1) (k : ℕ)
    (ε : Set.Ioo (0 : ℝ) 1) :
    P {ω | NotDiscardedAbove (e ω) (s ω) (η ω) (U ω) ε} ≤
      P {ω | NotDiscardedUpTo (e ω) (s ω) (η ω) r (U ω) k} +
        P {ω | (volume (balancedCell (e ω) (s ω) r (U ω) k)).toReal < (ε : ℝ)} := by
  have hsubset :
      {ω | NotDiscardedAbove (e ω) (s ω) (η ω) (U ω) ε} ⊆
        {ω | NotDiscardedUpTo (e ω) (s ω) (η ω) r (U ω) k} ∪
          {ω | (volume (balancedCell (e ω) (s ω) r (U ω) k)).toReal < (ε : ℝ)} := by
    intro ω hω
    exact notDiscardedAbove_subset_survival_or_smallCell
      (e ω) (s ω) (η ω) r (U ω) k ε hω
  calc
    P {ω | NotDiscardedAbove (e ω) (s ω) (η ω) (U ω) ε} ≤
        P ({ω | NotDiscardedUpTo (e ω) (s ω) (η ω) r (U ω) k} ∪
          {ω | (volume (balancedCell (e ω) (s ω) r (U ω) k)).toReal < (ε : ℝ)}):=
      measure_mono hsubset
    _ ≤ P {ω | NotDiscardedUpTo (e ω) (s ω) (η ω) r (U ω) k} +
        P {ω | (volume (balancedCell (e ω) (s ω) r (U ω) k)).toReal < (ε : ℝ)} :=
      measure_union_le _ _

end LISPowerLaw.Proofs.Paper.Discarding

end
