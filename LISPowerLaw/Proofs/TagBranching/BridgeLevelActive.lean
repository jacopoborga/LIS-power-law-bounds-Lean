module

public import LISPowerLaw.Proofs.TagBranching.VervaatTag

/-! Relate a live Vervaat tag at height `h` to the positive bridge barrier `y`. -/

@[expose] public section

namespace LISPowerLaw.Proofs.TagBranching

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval ENNReal NNReal
open LISPowerLaw.Proofs.BridgeDecomp

/-- For a bridge with zero endpoints, the reflected argmin is above height `h` exactly when
the level `-y` lies strictly above the minimum under the relation `h + min = -y`. -/
theorem vervaat_reflectedArgmin_alive_iff_positiveBridgeLevel {f : C(I, ℝ)}
    (hzero : f 0 = 0) (hend : f 0 = f 1) {h y : ℝ}
    (hlevel : h + f (firstArgmin f) = -y) :
    h < vervaat f (unitInterval.symm (firstArgmin f)) ↔ 0 < y := by
  rw [vervaat_reflectedArgmin_eq_endpoint_drop hend]
  have hlast : f 1 = 0 := hend.symm.trans hzero
  rw [hlast]
  constructor <;> intro hdrop <;> linarith

/-- When a positive barrier corresponds to a live Vervaat tag, its first and last bridge hits
strictly bracket the bridge minimum. This supplies the active level conditions for the two-sided
bridge decomposition. -/
theorem bridgeLevel_hits_strictly_bracket_argmin_of_liveVervaat
    {f : C(I, ℝ)} (hzero : f 0 = 0) (hend : f 0 = f 1)
    {h y : ℝ} (hh : 0 < h) (hy : 0 < y)
    (hlevel : h + f (firstArgmin f) = -y) :
    fwdHit f y < firstArgmin f ∧ firstArgmin f < bwdHit f y := by
  have hmin : f (firstArgmin f) < -y := by linarith
  have hhit : {t : I | f t ≤ -y}.Nonempty :=
    ⟨firstArgmin f, hmin.le⟩
  have hstart : -y < f 0 := by rw [hzero]; linarith
  have hlast : f 1 = 0 := hend.symm.trans hzero
  have hendLevel : -y < f 1 := by rw [hlast]; linarith
  have hleftLe := fwdHit_le_of_mem hmin.le
  have hleftLevel := fwdHit_eq_level hhit hstart
  have hleftNe : fwdHit f y ≠ firstArgmin f := by
    intro heq
    rw [heq] at hleftLevel
    linarith
  have hrightLe := le_bwdHit_of_mem hmin.le
  have hrightLevel := bwdHit_eq_level hhit hendLevel
  have hrightNe : firstArgmin f ≠ bwdHit f y := by
    intro heq
    rw [← heq] at hrightLevel
    linarith
  exact ⟨lt_of_le_of_ne hleftLe hleftNe, lt_of_le_of_ne hrightLe hrightNe⟩

end LISPowerLaw.Proofs.TagBranching

end
