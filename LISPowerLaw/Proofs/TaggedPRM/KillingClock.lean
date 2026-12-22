module

public import LISPowerLaw.Proofs.Lamperti.ClockProperties
public import LISPowerLaw.Proofs.TaggedLaw.Export

@[expose] public section

namespace LISPowerLaw.Proofs.TaggedPRM

open MeasureTheory ProbabilityTheory Filter Topology LISPowerLaw
open scoped unitInterval ENNReal NNReal

/-- Before the tagged fragment dies, its Lamperti clock is strictly increasing in height. -/
theorem taggedLampertiClock_strictMonoOn (e : C(I, ℝ))
    (hpos : ∀ u : I, u ∈ Set.Ioo (0 : I) 1 → 0 < e u) (t : I)
    (ht : t ∈ Set.Ioo (0 : I) 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b < e t) :
    taggedLampertiClock e t ⟨a, ha⟩ < taggedLampertiClock e t ⟨b, le_trans ha hab.le⟩ := by
  have hF : LISPowerLaw.Proofs.Lamperti.IsLampertiPath
      (taggedFragmentLength e t) (e t) :=
    LISPowerLaw.Proofs.TaggedLaw.isLampertiPath_taggedFragmentLength e hpos t ht
  obtain ⟨hfinite, hstrict, _, _⟩ :=
    LISPowerLaw.Proofs.Lamperti.clockOf_strictMonoOn hF
  have hb0 : 0 ≤ b := le_trans ha hab.le
  have haIco : a ∈ Set.Ico 0 (e t) := ⟨ha, lt_trans hab hb⟩
  have hbIco : b ∈ Set.Ico 0 (e t) := ⟨hb0, hb⟩
  have hreal : (taggedLampertiClock e t ⟨a, ha⟩).toReal <
      (taggedLampertiClock e t ⟨b, hb0⟩).toReal := by
    change (LISPowerLaw.Proofs.Lamperti.clockOf (taggedFragmentLength e t)
      ⟨a, ha⟩).toReal <
      (LISPowerLaw.Proofs.Lamperti.clockOf (taggedFragmentLength e t)
        ⟨b, hb0⟩).toReal
    simpa only [max_eq_left ha, max_eq_left hb0] using hstrict haIco hbIco hab
  exact ENNReal.toReal_lt_toReal (hfinite a ha (lt_trans hab hb)) (hfinite b hb0 hb) |>.mp hreal

end LISPowerLaw.Proofs.TaggedPRM

end
